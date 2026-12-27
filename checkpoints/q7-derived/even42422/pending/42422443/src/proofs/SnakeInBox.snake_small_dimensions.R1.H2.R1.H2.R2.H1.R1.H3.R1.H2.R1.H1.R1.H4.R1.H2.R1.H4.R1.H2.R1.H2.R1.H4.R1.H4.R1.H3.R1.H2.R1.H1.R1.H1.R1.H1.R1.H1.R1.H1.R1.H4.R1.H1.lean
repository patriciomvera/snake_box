import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s31417 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 114361155321906) (lf 57349)) (node (lf 88255274414894044026257412) (lf 963849492611383312) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430101703) (lf 9150593961442522431532) (lf 14430101703) (lf 14430101703)) (node (lf 16040911015) (lf 120955675049996) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740061028098481635332) (lf 3441009) (lf 114362363281476) (lf 9740061028098481635332)) (node (lf 1417261) (lf 113254932676632) (lf 1417261) (lf 1417261)) (node (lf 131405666967755) (lf 113257214492724) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946281) (lf 91270471270436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389081661512712200) (lf 94568939159596) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 64324987412501) (lf 123151745187868) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330671253) (lf 136347764326464) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710259417144) (lf 8707908128071660404772) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946378259) (lf 79173158895632) (lf 1946378259) (lf 1946378259)) (node (lf 11584825526706189451290) (lf 9150422822457658785832) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1585337444088905808) (lf 120955406614536) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 17249018081) (lf 134152767569976) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335435) (lf 3260741) (lf 7453367412465659838520) (lf 1335435)) (node (lf 127005875314855) (lf 123151744991256) (lf 127005875314855) (lf 127005875314855)) (node (lf 127557309087940) (lf 9150404811357684154414) (lf 127557309087940) (lf 127557309087940)) (node (lf 16712016101) (lf 101165002326036) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476770955) (lf 3187075) (lf 114362765934666) (lf 11476770955)) (node (lf 130303739125901) (lf 1008926169741606936) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412305) (lf 1117015860944044084) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 108862657576996) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 1008901980485435427) (lf 5570207763) (lf 5570207763)) (node (lf 11437512781245968695318) (lf 119852807749660) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 135804116066455) (lf 1117009263874408532) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615731) (lf 7231952430489609371686) (lf 8389615731) (lf 8389615731))) (node (node (lf 51131384569877) (lf 9150341744470226436112) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 9150539916047970631720) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 107761266884616) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 127556503011396) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 9002956965054864048184) (lf 9463472261)) (node (lf 57728185999397) (lf 819749693805658136) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053955576127045770) (lf 8265096203806836424750) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250187) (lf 6936804515414115024916) (lf 16846250187) (lf 16846250187))) (node (node (lf 95117487743109) (lf 95668450738200) (lf 129757942218856) (lf 95117487743109)) (node (lf 1360147563759845390) (lf 1116985074618007580) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 120410953392339) (lf 1008908577555349562) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 6936804524210208047140) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46731190542357) (lf 954870335600754742) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558581) (lf 136347495825436) (lf 35737953558581) (lf 35737953558581)) (node (lf 1126020867820241098) (lf 9002677715489687502856) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 68726792364093) (lf 107763548586026) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319055) (lf 783705508321542160) (lf 1319055) (lf 1319055)) (node (lf 33538661785629) (lf 783720897457799212) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315726437) (lf 8707601870102859120652) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 1704016) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 111063291478076) (lf 9597689991)) (node (lf 1044936279962468488) (lf 113254932578328) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7315628113) (lf 100063880069172) (lf 7315628113) (lf 7315628113)) (node (lf 130307833233580) (lf 9002893894868871446548) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11745239183) (lf 116561319460892) (lf 11745239183) (lf 11745239183)) (node (lf 133603213631667) (lf 837765192095219740) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158341) (lf 113258019799104) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 8707745998485074772004) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691175955) (lf 116555749425219) (lf 3691175955) (lf 3691175955)) (node (lf 35737953443865) (lf 7822203205952626606120) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321749) (lf 6936723444023752441864) (lf 6510321749) (lf 6510321749)) (node (lf 2105583) (lf 115460666966066) (lf 2105583) (lf 2105583))) (node (node (lf 15100813457) (lf 981863889644290064) (lf 15100813457) (lf 15100813457)) (node (lf 581699) (lf 837764092986343468) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 7453313345080875483148) (lf 15906676901) (lf 15906676901)) (node (lf 3227943) (lf 134156257230956) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 90119) (lf 3506491) (lf 127555295051826) (lf 90119)) (node (lf 1026915284316102818) (lf 1008885489690476560) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 127008023044231) (lf 1116987273910353964) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870068535266164902) (lf 90169885884436) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92918464454789) (lf 3539313) (lf 120959433146436) (lf 92918464454789)) (node (lf 59927477723179) (lf 136347495432216) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532717255) (lf 1008922871206674484) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577312605488510992464) (lf 7453232293481722200100) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88520417976457) (lf 94568939257900) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339638464533) (lf 100059853537308) (lf 31339638464533) (lf 31339638464533)) (node (lf 990909030104334484) (lf 963883577471844430) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775456441) (lf 8707628905994274553894) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3959644179) (lf 79168327090192) (lf 3959644179) (lf 3959644179)) (node (lf 103916399648923) (lf 92366493450280) (lf 103916399648923) (lf 103916399648923)) (node (lf 141302345474257) (lf 97865662087176) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195139) (lf 114361826410556) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 8117450199120411656248) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 774711497837576216) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127557309087880) (lf 927837185984954414) (lf 127557309087880) (lf 127557309087880)) (node (lf 1117020816129425576) (lf 111060607123476) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476885643) (lf 3416479) (lf 134153975529546) (lf 11476885643)) (node (lf 130304812884109) (lf 123153624596504) (lf 130304812884109) (lf 130304812884109)) (node (lf 7583965201) (lf 136347764326452) (lf 7583965201) (lf 7583965201)) (node (lf 16309182643) (lf 120957285662756) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 95668451377198) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669491) (lf 8322023452) (lf 135802102669491) (lf 135802102669491)) (node (lf 135254360244374) (lf 1008926171620704346) (lf 135254360244374) (lf 135254360244374)) (node (lf 16846315739) (lf 7305757421183091310630) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 8264916043329066860560) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311931) (lf 9150548923247225389096) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 8560280116893024223240) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 114362497499206) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 8560280143281303289912) (lf 10000375941)) (node (lf 92919941079177) (lf 1116987273641295896) (lf 92919941079177) (lf 92919941079177)) (node (lf 6241787979) (lf 8265105211006091182126) (lf 6241787979) (lf 6241787979)) (node (lf 1941613) (lf 101165002326036) (lf 1941613) (lf 1941613))) (node (node (lf 94567463469188) (lf 116561319460888) (lf 94567463469188) (lf 94567463469188)) (node (lf 96218677297294) (lf 819749693805658140) (lf 96218677297294) (lf 96218677297294)) (node (lf 120410819158163) (lf 8265096210403906191418) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641320661) (lf 8117396144929766834212) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 83418980840616371454885892) (lf 107214866481210) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953558569) (lf 774711498374479912) (lf 35737953558569) (lf 35737953558569)) (node (lf 1126020317460381850) (lf 6789140484234552836104) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 114852675792889672121417788) (lf 120957688315946) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 87971266216078) (lf 927820693310439440) (lf 87971266216078) (lf 87971266216078)) (node (lf 95509714816837451367415836) (lf 94562295382060) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7852630117) (lf 101164465455116) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 134154378182736) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 8117504244514963456060) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 7516618776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241689613) (lf 102262098051124) (lf 6241689613) (lf 6241689613)) (node (lf 7584211047) (lf 114359142055956) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222791) (lf 92369915904040) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376620322978) (lf 963865983540641820) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51132995510293) (lf 116556554731584) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 8560199067492894195748) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159239) (lf 774698303697911824) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297257) (lf 92363272126504) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321693) (lf 91268592222216) (lf 6510321693) (lf 6510321693)) (node (lf 140754267586798) (lf 129754318340146) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 352291) (lf 79173159223312) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 1008900880973955116) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 7231970430594467725324) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244331) (lf 9002839868166017318962) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 7231970454783723536440) (lf 1138821)) (node (lf 1368103) (lf 94560953008152) (lf 1368103) (lf 1368103)) (node (lf 13356277897) (lf 981880382318608430) (lf 13356277897) (lf 13356277897)) (node (lf 66528037642281) (lf 7305649324896429572116) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 756683911430455428) (lf 3252619) (lf 8707854102468317904964) (lf 756683911430455428)) (node (lf 59926403915789) (lf 1117005965339246616) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071971074416656526) (lf 117655261069364) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7852679251) (lf 8560036937906308562980) (lf 7852679251) (lf 7852679251))) (node (node (lf 720655664502898824) (lf 95668450787374) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325524299813) (lf 954865381221548060) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098999269653250196) (lf 1008919574550937678) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303956185273) (lf 111061815083046) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627467) (lf 1008885487810871312) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 8043708250025619996712) (lf 102816351084699) (lf 102816351084699)) (node (lf 140752589652128) (lf 7674674271766769500168) (lf 140752589652128) (lf 140752589652128)) (node (lf 3285391) (lf 127555966140476) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 7674755362948341383224) (lf 2483101701)) (node (lf 1384489) (lf 837761893560287256) (lf 1384489) (lf 1384489)) (node (lf 58829979639883) (lf 1008901980485582894) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 127553281785876) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3383707) (lf 129756331606096) (lf 1155085)) (node (lf 1062952877763674252) (lf 774711497837576220) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085573265) (lf 1116992771199598646) (lf 123709085573265) (lf 123709085573265)) (node (lf 66528306159669) (lf 6789203550022498926628) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14161207443) (lf 4496818228) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 116555749425180) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696388745191374874) (lf 136347764326512) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846119099) (lf 108862791794726) (lf 16846119099) (lf 16846119099))) (node (node (lf 270363) (lf 6862972500923845558288) (lf 270363) (lf 270363)) (node (lf 68723570860077) (lf 981877086065737768) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892515) (lf 7231790286609372577804) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 129755660517446) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 7674728343549600366652) (lf 13221666949)) (node (lf 128104447402121) (lf 95661806960664) (lf 128104447402121) (lf 128104447402121)) (node (lf 7315480645) (lf 95665834033198) (lf 7315480645) (lf 7315480645)) (node (lf 8389533805) (lf 103364025614356) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140973575) (lf 94560953065500) (lf 1140973575) (lf 1140973575)) (node (lf 1071952929991475342) (lf 954857684640038940) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8043744303020015894674) (lf 8265123232001670463546) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136355885498580) (lf 103365099356196) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 116558232961156) (lf 119859854393408) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279136297) (lf 7822194198753371848744) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057755) (lf 7674584199774221926408) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 8117450191423830261802) (lf 1056887) (lf 1056887))) (node (node (lf 4362346525) (lf 79172353818640) (lf 4362346525) (lf 4362346525)) (node (lf 12685099180) (lf 981879282806980652) (lf 12685099180) (lf 12685099180)) (node (lf 7852564517) (lf 114358605185036) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 1900648) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 129754989428796) (lf 13356032135)) (node (lf 102815948431499) (lf 954863182198259736) (lf 102815948431499) (lf 102815948431499)) (node (lf 12249124504285802479628) (lf 116553870213172) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7449731119) (lf 9002956945263654748180) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 954855490918711336) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 95665833492508) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262509764628) (lf 119854284357696) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577781943) (lf 115459727441956) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 837748699420622864) (lf 13745439023113) (lf 13745439023113)) (node (lf 136351858475176) (lf 1008898681950601256) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718556701) (lf 93467615510536) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067553) (lf 108863999754296) (lf 8658067553) (lf 8658067553))) (node (node (lf 1400995) (lf 927820695592353808) (lf 1400995) (lf 1400995)) (node (lf 11953940565910645915652) (lf 927836089560449068) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 7453367388276404027404) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 8707709977384637136946) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 8117414170323392626744) (lf 1138823)) (node (lf 100617059377319) (lf 102258473926680) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638077637) (lf 95665833541678) (lf 15638077637) (lf 15638077637)) (node (lf 13282196226605860028456) (lf 9002749779680795328532) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 2885902347) (lf 3449251) (lf 9003074065242245660740) (lf 2885902347)) (node (lf 95119232770189) (lf 1117009263874179096) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223439) (lf 119854284357684) (lf 6510223439) (lf 6510223439)) (node (lf 16577896691) (lf 97867541135396) (lf 16577896691) (lf 16577896691))) (node (node (lf 936836693155233928) (lf 107214061174830) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 31339772796967) (lf 102262903357468) (lf 31339772796967) (lf 31339772796967)) (node (lf 1540295949585891350) (lf 9150548947436481200212) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1121531563521933496) (lf 129753513033766) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33537051025429) (lf 756683906530738192) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126003273486450858) (lf 927833890537193512) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 942183) (lf 7674692286165279014920) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 111063828348996) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3408207) (lf 8117504242315940200504) (lf 4630618117)) (node (lf 31338833174537) (lf 92366493253656) (lf 31338833174537) (lf 31338833174537)) (node (lf 129206509461643) (lf 7822347324439237607470) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906726091) (lf 7231925398996240449556) (lf 15906726091) (lf 15906726091))) (node (node (lf 1946296333) (lf 774708755769425936) (lf 9003002015344788996178) (lf 1946296333)) (node (lf 25841409253391) (lf 954855485616750620) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618214931) (lf 9150539923744552026166) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867061) (lf 7674647265562168016932) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7748434236364146507923) (lf 7516618787) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986675685277846) (lf 1008926169741606940) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 121510733439131) (lf 6051198663690790535176) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926889558125) (lf 8707854085975643488294) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 188431) (lf 8043564121643404345360) (lf 188431) (lf 188431)) (node (lf 68723839311925) (lf 1116985074618597416) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990851) (lf 90169349013516) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 127556905664586) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 7453376421863937851452) (lf 1543577607)) (node (lf 128105521160329) (lf 1116988373152940056) (lf 128105521160329) (lf 128105521160329)) (node (lf 7315480589) (lf 981884780365135924) (lf 7315480589) (lf 7315480589)) (node (lf 15906717924) (lf 7748515297854340235284) (lf 15906717924) (lf 15906717924))) (node (node (lf 5301723143) (lf 10939170844) (lf 5301723143) (lf 5301723143)) (node (lf 92484965266054652776169490) (lf 94565516541980) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1744981) (lf 981897974504865856) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 9002857874867945439268) (lf 2023543) (lf 2023543))) (node (node (lf 1677910035) (lf 10939760704) (lf 1677910035) (lf 1677910035)) (node (lf 66524816023605) (lf 9150359772062875484200) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398294557) (lf 8707601867903835865096) (lf 51133398294557) (lf 51133398294557)) (node (lf 974959) (lf 101167015591986) (lf 974959) (lf 974959))) (node (node (lf 6509830169) (lf 9150404794865009737744) (lf 6509830169) (lf 6509830169)) (node (lf 11806492703664571351072) (lf 94566321913900) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 15638241477) (lf 129751768203276) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 129757136912476) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13745036271621) (lf 3211631) (lf 9003002003250161090620) (lf 13745036271621)) (node (lf 129205167055019) (lf 100063880069144) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322785372643846045710) (lf 7516717108) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16040911055) (lf 134150351650836) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907356971112272592904) (lf 1116985074618228776) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 33538661834773) (lf 113254932578332) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704470319301) (lf 1117015860944044096) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528306077753) (lf 134151425392676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330320810210796666888) (lf 981863889643962384) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064422427) (lf 819747495453573160) (lf 33539064422427) (lf 33539064422427)) (node (lf 15034196186) (lf 107761266884616) (lf 15034196186) (lf 15034196186)) (node (lf 8658034753) (lf 1507384) (lf 8658034753) (lf 8658034753))) (node (node (lf 88253503491431971867082756) (lf 8265096187314162008080) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 954857687324721196) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 111060070252556) (lf 16577798375) (lf 16577798375)) (node (lf 3277107) (lf 9002893911361545863218) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 8117504239017405317170) (lf 90117)) (node (lf 95119098552453) (lf 8265123208911926280208) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503843527) (lf 1008900882853265452) (lf 15503843527) (lf 15503843527)) (node (lf 16577781959) (lf 129751768203276) (lf 16577781959) (lf 16577781959))) (node (node (lf 92918464454791) (lf 3457393) (lf 115461874925636) (lf 92918464454791)) (node (lf 33538124898341) (lf 116553870213144) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912858300559) (lf 1117005965339246644) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695761) (lf 6789149506826970382372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79724190736521) (lf 94562496708652) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538930286629) (lf 7516618780) (lf 33538930286629) (lf 33538930286629)) (node (lf 134705007206549) (lf 8265096221399022469198) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872528070710125199416) (lf 9003056033251550101540) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1946378251) (lf 756683904920027152) (lf 1946378251) (lf 1946378251)) (node (lf 11585104750433446281242) (lf 927833887450071080) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1585337444088905760) (lf 127552476479496) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 17249009888) (lf 107764756545596) (lf 17249009888) (lf 17249009888)))) (node (node (node (lf 1597579) (lf 3293509) (lf 7674728341350577111096) (lf 1597579)) (node (lf 100617059360903) (lf 7516422168) (lf 100617059360903) (lf 100617059360903)) (node (lf 114362498449544) (lf 837765192497971246) (lf 114362498449544) (lf 114362498449544)) (node (lf 136904835899561) (lf 103364025614356) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624254603) (lf 3219847) (lf 8117504252211544850506) (lf 13624254603)) (node (lf 103915460010125) (lf 119855089664024) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434513) (lf 123153624596532) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 111061680865316) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570256915) (lf 1008901984982138926) (lf 5570256915) (lf 5570256915)) (node (lf 11437512781245968597014) (lf 123151745286172) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 135254360342726) (lf 116556554960980) (lf 135254360342726) (lf 135254360342726)) (node (lf 8389615723) (lf 7674674288259443916838) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569869) (lf 756683910557270032) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026805) (lf 954855488301465640) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925349) (lf 8560226073697495678984) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 129755526299716) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10000343173) (lf 3277139) (lf 120958627840056) (lf 10000343173)) (node (lf 57727112224777) (lf 94562295316504) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173196812426) (lf 954858786031042606) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250155) (lf 7231952420594004721684) (lf 16846250155) (lf 16846250155))) (node (node (lf 79174300680324) (lf 10939170840) (lf 134156257230956) (lf 79174300680324)) (node (lf 96218744414351) (lf 92367298560028) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092925651) (lf 102262098100282) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434528969722038816768052) (lf 7231952429390097743908) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801155093) (lf 981884785264377910) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813353) (lf 8322416668) (lf 31339772813353) (lf 31339772813353)) (node (lf 990912328639266970) (lf 6125057697579801018376) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 114852675792889672658419804) (lf 111062083518506) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269911) (lf 819734300642934800) (lf 1269911) (lf 1269911)) (node (lf 68723570810925) (lf 7822203208151649861676) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852597349) (lf 91268860657676) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 120960238452816) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 8117477222917199183932) (lf 10134560903)) (node (lf 1044936279962452104) (lf 116553870114840) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6241787917) (lf 102258876825652) (lf 6241787917) (lf 6241787917)) (node (lf 15906668716) (lf 9002902902068126203924) (lf 15906668716) (lf 15906668716))) (node (node (lf 13892722831) (lf 10939662364) (lf 13892722831) (lf 13892722831)) (node (lf 133602945163411) (lf 95661806960668) (lf 133602945163411) (lf 133602945163411)) (node (lf 46734814781461) (lf 1008922871206674496) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 9002893903664964468772) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 116561319788628) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023593) (lf 783718702461075496) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057749) (lf 7231871349203642138632) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 1458226) (lf 2056439) (lf 2056439))) (node (node (lf 15033704592) (lf 1008885487811166224) (lf 15033704592) (lf 15033704592)) (node (lf 614467) (lf 7822257251347178405932) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 7674674273965792755724) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 6936804531906789441586) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3277117) (lf 134152364916786) (lf 155659)) (node (lf 8412490009117514285188) (lf 1116971880479064080) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489704943750) (lf 819750793317351470) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 6567779561946705330196) (lf 1908841) (lf 1908841))) (node (node (lf 9731907717) (lf 3178869) (lf 127556503011396) (lf 9731907717)) (node (lf 59926403964941) (lf 8322023448) (lf 59926403964941) (lf 59926403964941)) (node (lf 113813078204559) (lf 116555749425204) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242064) (lf 7674593222366639472676) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 114908697043081) (lf 981879287706239020) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325255864357) (lf 954863182198259740) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364884) (lf 8265123242996786741326) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303956283625) (lf 101166210285606) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85232590957988797898440714) (lf 79169132396560) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 138001394393267) (lf 1116985074618204200) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890896033) (lf 9002812823478508863496) (lf 123709890896033) (lf 123709890896033)) (node (lf 3219847) (lf 115461338054716) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3260743) (lf 8560172056890246201400) (lf 1089541)) (node (lf 8486285992611741450374) (lf 783718697226534936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127557309071496) (lf 954858784151830574) (lf 127557309071496) (lf 127557309071496)) (node (lf 1925227) (lf 114359142055956) (lf 1925227) (lf 1925227))) (node (node (lf 13624369291) (lf 3506557) (lf 8707854105766852788298) (lf 13624369291)) (node (lf 846771849111306380) (lf 136347495825432) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192721) (lf 954863182198341686) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056519836713138) (lf 127554355527716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 100066497314868) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 1008919572671741980) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108003719927611542) (lf 119855089844314) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846315707) (lf 8560136018197622521894) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 774698308261478416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064504365) (lf 963862687556223016) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925351) (lf 8707908112678497615880) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 115462009143366) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 8707854095871248138296) (lf 11074117765)) (node (lf 128104447402149) (lf 94566321848344) (lf 128104447402149) (lf 128104447402149)) (node (lf 7315529803) (lf 963865986091106350) (lf 7315529803) (lf 7315529803)) (node (lf 7584194667) (lf 9002839851673342902292) (lf 7584194667) (lf 7584194667))) (node (node (lf 94567664820356) (lf 123156241842200) (lf 94567664820356) (lf 94567664820356)) (node (lf 130853629149350) (lf 837764092583575580) (lf 130853629149350) (lf 130853629149350)) (node (lf 133604958691475) (lf 954865383100809274) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905641205973) (lf 8560118002699601379364) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10000416900) (lf 113262784528448) (lf 10000416900) (lf 10000416900)) (node (lf 35737953558553) (lf 6715389554328785485864) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 6936714436824497684488) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 129753781469226) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1318945) (lf 954842291477315600) (lf 1318945) (lf 1318945)) (node (lf 12685099180) (lf 927836086473228332) (lf 12685099180) (lf 12685099180)) (node (lf 7315693637) (lf 103363488743436) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 1720402) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 9002947960054632546364) (lf 13355835527)) (node (lf 102816082665643) (lf 136347495333912) (lf 102816082665643) (lf 102816082665643)) (node (lf 7315431437) (lf 1116994970222805044) (lf 7315431437) (lf 7315431437)) (node (lf 7584211023) (lf 9002947938064399990804) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 819747502097350696) (lf 13892706439) (lf 13892706439)) (node (lf 1089971177395601554) (lf 1008901980485435420) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672045589) (lf 117655261069376) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 114360215797796) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642887) (lf 783705503086870544) (lf 14429642887) (lf 14429642887)) (node (lf 12416630952) (lf 927833887449972776) (lf 12416630952) (lf 12416630952)) (node (lf 68725987057693) (lf 8117315064743311228936) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105473) (lf 134152364916786) (lf 2105473) (lf 2105473))) (node (node (lf 417827) (lf 7822347307946563190800) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 94565516705836) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 7453331359479384997900) (lf 1892455) (lf 1892455)) (node (lf 3260715) (lf 7674692309255023198258) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 7453331383668640809016) (lf 1204357)) (node (lf 30239724216359) (lf 95660598853656) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638077639) (lf 1008901980485484590) (lf 15638077639) (lf 15638077639)) (node (lf 13282160193960349040680) (lf 7674584206371291693076) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1138699) (lf 3375481) (lf 9003002007648207601732) (lf 1138699)) (node (lf 59927477723149) (lf 113258019799064) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071971074416623758) (lf 1117010363385823284) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7852679219) (lf 8707610890496253411364) (lf 7852679219) (lf 7852679219))) (node (node (lf 7674566190327676371080) (lf 819750800632234030) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325524299797) (lf 1008908577555300380) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761367) (lf 1117005965339525198) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284712) (lf 114360350015526) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698111115) (lf 79172353622032) (lf 14698111115) (lf 14698111115)) (node (lf 138001260109979) (lf 8265069178910537269288) (lf 138001260109979) (lf 138001260109979)) (node (lf 140752589553824) (lf 101164197019656) (lf 140752589553824) (lf 140752589553824)) (node (lf 3293443) (lf 129754989428796) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 8117477220718175928376) (lf 4630585349)) (node (lf 31338833174565) (lf 92363272028184) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033081278475) (lf 95665028333614) (lf 50033081278475) (lf 50033081278475)) (node (lf 7181262891) (lf 129752305074196) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140957195) (lf 3408255) (lf 134154378182736) (lf 1140957195)) (node (lf 8707709974640019669132) (lf 92362466721820) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206673) (lf 100063880151094) (lf 15101206673) (lf 15101206673)) (node (lf 68727329415221) (lf 6936777502612443775012) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013756563) (lf 13086752820) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 1117009263874179100) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696388745191309338) (lf 5460866824533992112136) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1130536563082215610) (lf 8707773021182350671910) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 270351) (lf 783705504295010320) (lf 270351) (lf 270351)) (node (lf 68723570860061) (lf 1008898683024703528) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 7453151215494289850380) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 114362765934666) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 107764756545596) (lf 13221798021)) (node (lf 101716168319113) (lf 954858784151683096) (lf 101716168319113) (lf 101716168319113)) (node (lf 5033730061) (lf 1116988373421981742) (lf 5033730061) (lf 5033730061)) (node (lf 68727060930605) (lf 8117414150532183326740) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3154255887) (lf 94568939094044) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 963864884028997660) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 1008908579434659898) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1117027414004498644) (lf 8117414159328276348964) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 116558232961156) (lf 123158389325888) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279136281) (lf 8043555127638289121320) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555816989) (lf 90169080578056) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 8117504234619358806058) (lf 1056879) (lf 1056879))) (node (node (lf 6509830173) (lf 1116971880478572560) (lf 6509830173) (lf 6509830173)) (node (lf 1548460) (lf 1008900880973856812) (lf 1548460) (lf 1548460)) (node (lf 6778560549) (lf 1146892) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 1933420) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3260777) (lf 134153036005436) (lf 7305658333200028598407)) (node (lf 129205167038635) (lf 1008906378532012056) (lf 129205167038635) (lf 129205167038635)) (node (lf 12249124504285802430476) (lf 117653516058676) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 110620845065368920025317422) (lf 120956211920916) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 44531361898505) (lf 954870334661230632) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638579221) (lf 100059182432284) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330785989) (lf 1117012562409111616) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577650871) (lf 120957285662756) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619751945) (lf 79169132363792) (lf 18143619751945) (lf 18143619751945)) (node (lf 16644513960) (lf 92366493351976) (lf 16644513960) (lf 16644513960)) (node (lf 8389369885) (lf 97865662087176) (lf 8389369885) (lf 8389369885)) (node (lf 8658067521) (lf 111063023042616) (lf 8658067521) (lf 8658067521))) (node (node (lf 1466531) (lf 9150512881256066826256) (lf 1466531) (lf 1466531)) (node (lf 15369674949) (lf 8265096202707324796972) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 107761535320076) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 9002857882564526833714) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 8560136028093227171896) (lf 1204359)) (node (lf 96218610196615) (lf 4295196696) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027366537) (lf 819750793988456494) (lf 14027366537) (lf 14027366537)) (node (lf 16712016103) (lf 91269397528596) (lf 16712016103) (lf 16712016103))) (node (node (lf 5033517067) (lf 3473785) (lf 120959567364166) (lf 5033517067)) (node (lf 130303739125925) (lf 116556554731544) (lf 130303739125925) (lf 130303739125925)) (node (lf 7583965263) (lf 1117012562409111604) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 101166076067876) (lf 16846332147) (lf 16846332147))) (node (node (lf 936836693155217544) (lf 954858784151683107) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 30239992635415) (lf 113254932676636) (lf 30239992635415) (lf 30239992635415)) (node (lf 1540295949585793046) (lf 1008922872280514644) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 1153058410315186360) (lf 134151559610406) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 33537051025421) (lf 7600815242275805528080) (lf 33537051025421) (lf 33537051025421)) (node (lf 1126003273486450842) (lf 7896161319033439420456) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 876611) (lf 103363220307976) (lf 876611) (lf 876611)) (node (lf 3293449) (lf 114362363281476) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 8707800052675719594040) (lf 2483200005)) (node (lf 57728185999399) (lf 1116985074618007576) (lf 57728185999399) (lf 57728185999399)) (node (lf 129207314768011) (lf 8265069182209072152622) (lf 129207314768011) (lf 129207314768011)) (node (lf 15906726059) (lf 7305712375291212873748) (lf 15906726059) (lf 15906726059))) (node (node (lf 3020038157) (lf 107212047908880) (lf 127558113624156) (lf 3020038157)) (node (lf 61026049810471) (lf 963862685005709340) (lf 61026049810471) (lf 61026049810471)) (node (lf 63227757748243) (lf 1116992771199991862) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528305913909) (lf 97867541135396) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1220629) (lf 10939760692) (lf 1220629) (lf 1220629)) (node (lf 1107986675685179542) (lf 119855089664028) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 138003542139083) (lf 81372987424776) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 8707908129171172032550) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1288047087359016974) (lf 8264925050528321617936) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 35738221912093) (lf 92367299149864) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990819) (lf 7231862344203410636812) (lf 1990819) (lf 1990819)) (node (lf 3522841) (lf 129755928952906) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 7674737350748855124028) (lf 2617319431)) (node (lf 828755251310133384) (lf 95665833492504) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6241787973) (lf 1008906378532012084) (lf 6241787973) (lf 6241787973)) (node (lf 130307833233580) (lf 107762072190996) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 5301985295) (lf 100066497314844) (lf 5301985295) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 1116987273641295900) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995625029) (lf 1008919572671742016) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 107763145932836) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910023) (lf 13087244352) (lf 1677910023) (lf 1677910023)) (node (lf 31339638497305) (lf 774711503206318120) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369947) (lf 9002749773083725561864) (lf 8389369947) (lf 8389369947)) (node (lf 1720445434587955310) (lf 103366038880306) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 4362346513) (lf 927820693310537744) (lf 4362346513) (lf 4362346513)) (node (lf 1441222253865304096) (lf 819749694476828716) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 15638241445) (lf 134149814779916) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 134155183489116) (lf 3326245) (lf 3326245)))) (node (node (node (lf 22541129293829) (lf 3285391) (lf 111063828348996) (lf 22541129293829)) (node (lf 8633859947400709554314) (lf 102258876825624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322920481182758551566) (lf 136347495432244) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040911023) (lf 8707854076080038838292) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389073414974177288) (lf 92369916493864) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325524299827) (lf 116553870114844) (lf 64325524299827) (lf 64325524299827)) (node (lf 117112149942421) (lf 123153624596544) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955258445950943288) (lf 8560280132286187012132) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10330428900450345598996) (lf 1008885487810838544) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 32439015923739) (lf 7822239234749645635624) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832845012) (lf 111059801817096) (lf 14832845012) (lf 14832845012)) (node (lf 8657969249) (lf 120958627840056) (lf 8657969249) (lf 8657969249))) (node (node (lf 88255274414894044227608610) (lf 954842293356625936) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 56630687948871) (lf 963864885774172204) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257863) (lf 8117477196528920117260) (lf 15638257863) (lf 15638257863)) (node (lf 3359031) (lf 108863597101106) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 115460666966066) (lf 286725)) (node (lf 125905692598437) (lf 981863891926204432) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503909063) (lf 1116987273641852972) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 134149814779916) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731907719) (lf 3482023) (lf 8117513256112264724548) (lf 9731907719)) (node (lf 24741897609229) (lf 123151745286168) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967751) (lf 113258019799092) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991999184976) (lf 6936723459416915230756) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 114908697059469) (lf 819749701120606252) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538930286613) (lf 136347495333916) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704470204565) (lf 954876378217087054) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775554793) (lf 9003074047650059616292) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 774698303697944592) (lf 3959660571) (lf 3959660571)) (node (lf 11585104750433446215706) (lf 954855485616947240) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12987084341976316379168) (lf 129751499767816) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 3162371) (lf 108864268189756) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3342661) (lf 7748515317645549535288) (lf 1335443)) (node (lf 127005875364007) (lf 136347495137304) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476048404616) (lf 837765195719196718) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15638241449) (lf 107762072190996) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476787339) (lf 3375485) (lf 120959835799626) (lf 11476787339)) (node (lf 130304812884133) (lf 123152819290136) (lf 130304812884133) (lf 130304812884133)) (node (lf 7584096337) (lf 136347495825460) (lf 7584096337) (lf 7584096337)) (node (lf 16846315731) (lf 114360215797796) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 1008901980485607470) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957927) (lf 7516717084) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211594469526) (lf 1008923971792142422) (lf 118211594469526) (lf 118211594469526)) (node (lf 8389615707) (lf 101166210285606) (lf 8389615707) (lf 8389615707))) (node (node (lf 85835946946058649289785356) (lf 6420241635954756255760) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738222026797) (lf 8043744278822639026216) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990885) (lf 120955406614536) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 134153572876356) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 129754720993336) (lf 11074084997)) (node (lf 57728185999369) (lf 1008900880973791256) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058124478159274122) (lf 9150539919346505515054) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 7674674278363839266836) (lf 15772246187) (lf 15772246187))) (node (node (lf 774698310208405636) (lf 100066497314840) (lf 9003074085033454960744) (lf 774698310208405636)) (node (lf 131403384971431) (lf 783720896249823260) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211795902611) (lf 1116994970222854202) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434676543674628493180980) (lf 7674674287159932289060) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46732801187861) (lf 100066497888310) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813337) (lf 136347764326428) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126020867820241050) (lf 90169080578056) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 114852675792889672658419772) (lf 114360618450986) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269903) (lf 837748699420852240) (lf 1269903) (lf 1269903)) (node (lf 68723570810909) (lf 819749693805723692) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258181) (lf 93467883945996) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 127557308317776) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 8707773033276978577468) (lf 11208302727)) (node (lf 1400875) (lf 119852807651352) (lf 1400875) (lf 1400875)) (node (lf 7315529741) (lf 954865381221548084) (lf 7315529741) (lf 7315529741)) (node (lf 1957999) (lf 8117477200926966628372) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 10939760668) (lf 11745222795) (lf 11745222795)) (node (lf 133603213598867) (lf 927837185984806940) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158293) (lf 116555749425216) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 9002902910864219226148) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 79166716444688) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 819747494782468136) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555767837) (lf 7453232278088559411208) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056431) (lf 120958225186866) (lf 2056431) (lf 2056431))) (node (node (lf 303139) (lf 79172353916944) (lf 303139) (lf 303139)) (node (lf 680003) (lf 837764097012875308) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 8117396131735627300876) (lf 16443547813) (lf 16443547813)) (node (lf 3162411) (lf 7674674294856513683506) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 9003001997752602951730) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 79173159616528) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027382981) (lf 95661807009838) (lf 14027382981) (lf 14027382981)) (node (lf 66528037642343) (lf 6936714443421567451156) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11342520453) (lf 3277173) (lf 129755526299716) (lf 11342520453)) (node (lf 33538124849165) (lf 1008919572671741976) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071971074416656582) (lf 1117009263874179124) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13577380161132323209296) (lf 91270471270436) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 114909770817677) (lf 94568939651116) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325255864341) (lf 100063880069148) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098995421161226388) (lf 1008919573745631310) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303956283577) (lf 103365233573926) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550627475) (lf 927820693310242832) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393259) (lf 92367298756648) (lf 138001394393259) (lf 138001394393259)) (node (lf 140752589652176) (lf 6936804508817045258248) (lf 140752589652176) (lf 140752589652176)) (node (lf 3227907) (lf 1540156) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3293511) (lf 8707746009480191049784) (lf 872488965)) (node (lf 8486322021408760414342) (lf 92362466721816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 963865983540789294) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 1212436) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624500363) (lf 3539325) (lf 8117513262709334491216) (lf 13624500363)) (node (lf 1062952877763674276) (lf 8322416664) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101206735) (lf 1008906378532094006) (lf 15101206735) (lf 15101206735)) (node (lf 2007157) (lf 129753378816036) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 4295393315) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 113257214492700) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 1117015860944175200) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 8707709970787567370278) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663780156267462668) (lf 774698309066784784) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064504349) (lf 8265123222106065813544) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990887) (lf 6051198665889813790732) (lf 1990887) (lf 1990887)) (node (lf 3195157) (lf 1622086) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 9003074058645175894072) (lf 13221601413)) (node (lf 101716168335497) (lf 95661001654296) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436432397) (lf 9150593962542034059310) (lf 5436432397) (lf 5436432397)) (node (lf 68727060930661) (lf 7453331363877431509012) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1171471) (lf 10939662360) (lf 1171471) (lf 1171471)) (node (lf 130853629149326) (lf 94562295316508) (lf 130853629149326) (lf 130853629149326)) (node (lf 133605361377491) (lf 9150539925943575281722) (lf 133605361377491) (lf 133605361377491)) (node (lf 1117027414004498644) (lf 9002839860469435924516) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 116558232961156) (lf 117660831105088) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524816023607) (lf 774711499179786280) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817045) (lf 7231862342004387381256) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792886373586534460) (lf 134151828045866) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2214830105) (lf 981863889644191760) (lf 2214830105) (lf 2214830105)) (node (lf 12685099180) (lf 954857684640104492) (lf 12685099180) (lf 12685099180)) (node (lf 7315693605) (lf 107761535320076) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 134154512400466) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 120958896275516) (lf 11208417415)) (node (lf 96218878664843) (lf 8321925144) (lf 96218878664843) (lf 96218878664843)) (node (lf 7315628045) (lf 102262903357492) (lf 7315628045) (lf 7315628045)) (node (lf 7584210991) (lf 115458653700116) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 837761900606865448) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376418857106) (lf 95665028186140) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135043605) (lf 117656066375744) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 8560226089090658467876) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905047) (lf 79168327057424) (lf 14429905047) (lf 14429905047)) (node (lf 16644513974) (lf 954855485616848936) (lf 16644513974) (lf 16644513974)) (node (lf 8389369941) (lf 8560036922513145774088) (lf 8389369941) (lf 8389369941)) (node (lf 8658067577) (lf 103366441533496) (lf 8658067577) (lf 8658067577))) (node (node (lf 1351843) (lf 7896134284241535614992) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 1116987273641459756) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 103363488743436) (lf 7449944167) (lf 7449944167)) (node (lf 3391789) (lf 103366038880306) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 7674692312553558081592) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 3489890328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027382921) (lf 95665028235310) (lf 14027382921) (lf 14027382921)) (node (lf 13282196222757368004648) (lf 90169885884436) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 2885787659) (lf 3408249) (lf 8707908145663846449220) (lf 2885787659)) (node (lf 11068532857727317475340) (lf 1008922871206674456) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1071970524325265550) (lf 117656066375732) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7986896947) (lf 93469494558756) (lf 7986896947) (lf 7986896947))) (node (node (lf 936828446616682632) (lf 837765199141748782) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987297813) (lf 102262098051100) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 113258020077646) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812360888) (lf 1359910) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698373275) (lf 79173158928400) (lf 14698373275) (lf 14698373275)) (node (lf 138001260044443) (lf 927833889731887144) (lf 138001260044443) (lf 138001260044443)) (node (lf 843877) (lf 8117396129536604045320) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 134153036005436) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 8707773031077955321912) (lf 1409392645)) (node (lf 22542605918217) (lf 954855485616750616) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979607051) (lf 1116988373153087534) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040960235) (lf 134150351650836) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946263563) (lf 3506559) (lf 120960372670546) (lf 1946263563)) (node (lf 1062952877763625100) (lf 92363272028188) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123159329751184) (lf 8265096208204882935862) (lf 123159329751184) (lf 123159329751184)) (node (lf 68727597867109) (lf 7231925407792333471780) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161240211) (lf 116559171977268) (lf 14161240211) (lf 14161240211)) (node (lf 828762948696850582) (lf 116556554731548) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733439179) (lf 6051162634893771505672) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 8560226090190170095654) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221207) (lf 7822203192758487072784) (lf 221207) (lf 221207)) (node (lf 35738221977645) (lf 9150593959243499175976) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925315) (lf 81373255860236) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 1654858) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7231862348606289805445) (lf 3490139) (lf 8117450201319434911804) (lf 7231862348606289805445)) (node (lf 128105521160357) (lf 1008901980485435416) (lf 128105521160357) (lf 128105521160357)) (node (lf 7315628107) (lf 100059853537332) (lf 7315628107) (lf 7315628107)) (node (lf 7584194605) (lf 9002857866071852417044) (lf 7584194605) (lf 7584194605))) (node (node (lf 5301739535) (lf 94562496643100) (lf 5301739535) (lf 5301739535)) (node (lf 32439284441139) (lf 981879282806915100) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206032956583854226) (lf 1116994970491748410) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 134706416615636) (lf 8560136017098110894116) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14228299908) (lf 13087146048) (lf 14228299908) (lf 14228299908)) (node (lf 35737953542185) (lf 8264916056523206393896) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241869909) (lf 8117306057544056471560) (lf 6241869909) (lf 6241869909)) (node (lf 1007735) (lf 120957688315946) (lf 1007735) (lf 1007735))) (node (node (lf 2214797329) (lf 79173159125008) (lf 2214797329) (lf 2214797329)) (node (lf 1441187618913452064) (lf 94565516607532) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 15906709733) (lf 120955675049996) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 1998964) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3309929) (lf 8560280145480326545468) (lf 1122313)) (node (lf 129204227498123) (lf 100063074762776) (lf 129204227498123) (lf 129204227498123)) (node (lf 1695823) (lf 119852807749684) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 127553281785876) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361882121) (lf 981877088682983464) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864371) (lf 102258474123292) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206611) (lf 119855089664064) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150697582724241866934) (lf 127554355527716) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31337759285257) (lf 927820693310210064) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 1116985074618105896) (lf 1531963) (lf 1531963)) (node (lf 123709890978005) (lf 101164197019656) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658034801) (lf 114361557975096) (lf 8658034801) (lf 8658034801))) (node (node (lf 1351717) (lf 927820696397660176) (lf 1351717) (lf 1351717)) (node (lf 14295801989) (lf 954857686519414828) (lf 14295801989) (lf 14295801989)) (node (lf 6912794663) (lf 8117450174931155845132) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 107764085456946) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 8707709980683172020280) (lf 1335431)) (node (lf 127005338443943) (lf 116553869918232) (lf 127005338443943) (lf 127005338443943)) (node (lf 15637979273) (lf 7822239238048180518958) (lf 15637979273) (lf 15637979273)) (node (lf 136904835915945) (lf 8707610881700160389140) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9597722763) (lf 3506553) (lf 129755660517446) (lf 9597722763)) (node (lf 103915460059277) (lf 1008923970718318616) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465169) (lf 119855089664052) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 103365099356196) (lf 16443662547) (lf 16443662547))) (node (node (lf 1812111379) (lf 954858784151855150) (lf 1812111379) (lf 1812111379)) (node (lf 65424633258023) (lf 116553870213148) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 9150593983432754987092) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410180968632) (lf 6936777503711955402790) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 33537050976269) (lf 8264898028930557345808) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126003273486385306) (lf 8265096200508301541416) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 942115) (lf 8117414143935113560072) (lf 942115) (lf 942115)) (node (lf 3326217) (lf 1605700) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3490127) (lf 9002947957855609290808) (lf 4630683653)) (node (lf 57727112241161) (lf 92367298560024) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173398212802) (lf 927837189072076846) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943819) (lf 97866467393556) (lf 16040943819) (lf 16040943819))) (node (node (lf 3020136461) (lf 94568939094040) (lf 129757136912476) (lf 3020136461)) (node (lf 61026049777679) (lf 1008898681950502940) (lf 61026049777679) (lf 61026049777679)) (node (lf 63228026183699) (lf 927843783054721082) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727329300533) (lf 8117369123332002562084) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 15944596496389) (lf 100066497396790) (lf 15944596496389) (lf 15944596496389)) (node (lf 1107986125593821334) (lf 123152819290140) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510733373595) (lf 6567707497755597504520) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 101166478721066) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319067) (lf 783705507516235792) (lf 1319067) (lf 1319067)) (node (lf 68723839311917) (lf 1116985074887098408) (lf 68723839311917) (lf 68723839311917)) (node (lf 8929278100447367282850) (lf 90169349013516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244315) (lf 134153975529546) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 108864268189756) (lf 4764803079)) (node (lf 1044936279962468516) (lf 100059182432280) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7315529797) (lf 100063074762804) (lf 7315529797) (lf 7315529797)) (node (lf 130307833233580) (lf 8117450179329202356244) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9731956875) (lf 10939269148) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 94566321848348) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045651) (lf 113257214492736) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 8117450188125295378468) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 963886881576763476) (lf 3691192343) (lf 3691192343)) (node (lf 66524279119913) (lf 783718697629237288) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241869853) (lf 91268592222216) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 107764085456946) (lf 2105595) (lf 2105595))) (node (node (lf 6509830161) (lf 954842291477413904) (lf 6509830161) (lf 6509830161)) (node (lf 1441222253865271328) (lf 7822239236948668891180) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 16443613413) (lf 6936804511016068513804) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 129757942218856) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541666230281) (lf 3375473) (lf 8117477227315245695044) (lf 22541666230281)) (node (lf 8633913990596238000266) (lf 102262098051096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12322920481182758518798) (lf 8322023476) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16040714415) (lf 9003001981259928535060) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035389081661512728588) (lf 783720904101576748) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 29140480991253) (lf 117653515960348) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470319253) (lf 136347495825472) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259515448) (lf 8707854084876131860516) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428900450345598984) (lf 79172353589264) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 67623924949035) (lf 9150404808059149271080) (lf 67623924949035) (lf 67623924949035)) (node (lf 15034196180) (lf 114358336749576) (lf 15034196180) (lf 15034196180)) (node (lf 8657969217) (lf 127555697705016) (lf 8657969217) (lf 8657969217))) (node (node (lf 88255274378863047984037892) (lf 9150539902853831098384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736546106338197510) (lf 981879284283686956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257831) (lf 8707773006888699510796) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 9002902918560800620594) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3440955) (lf 120958225186866) (lf 548869)) (node (lf 774711505958748292) (lf 1008885488885170192) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14430036103) (lf 94566322405420) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 8707854071681992327180) (lf 15503777959) (lf 15503777959))) (node (node (lf 11342520455) (lf 3506545) (lf 9002956971651933814852) (lf 11342520455)) (node (lf 59926403964965) (lf 7516717080) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858267791) (lf 981901273039798324) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132323242088) (lf 7231871364596804927524) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 114908697059465) (lf 837764099630121004) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325524332597) (lf 8321925148) (lf 64325524332597) (lf 64325524332597)) (node (lf 1098999269653364932) (lf 954876379022393422) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775554745) (lf 6936741474914936373286) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6107144219) (lf 783705503086903312) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648939) (lf 1008898681950699560) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585337444088807456) (lf 134149546344456) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 3187075) (lf 111063291478076) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3162439) (lf 107764488110136) (lf 1597587)) (node (lf 6715398561535624495238) (lf 8321728536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127556637982856) (lf 837765196524503086) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712016041) (lf 108861583835156) (lf 16712016041) (lf 16712016041))) (node (node (lf 13624270987) (lf 3391869) (lf 129755928952906) (lf 13624270987)) (node (lf 130303739076749) (lf 1117015860944044056) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223377) (lf 8322416692) (lf 6510223377) (lf 6510223377)) (node (lf 16846315699) (lf 1343524) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 95668451278894) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 136347495432220) (lf 101717107957911) (lf 101717107957911)) (node (lf 135254360342678) (lf 1008926170815397978) (lf 135254360342678) (lf 135254360342678)) (node (lf 8389615675) (lf 8560118003799113007142) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127537679366701088780) (lf 774698304234946576) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222026781) (lf 963862686750916648) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 129751499767816) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 111063962566726) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221568645) (lf 3539285) (lf 134152767569976) (lf 13221568645)) (node (lf 101716168335525) (lf 94565516541976) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436432453) (lf 954858786836348974) (lf 5436432453) (lf 5436432453)) (node (lf 9224444023324234301610) (lf 7748461254658811691028) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 94567664820362) (lf 10939269144) (lf 94567664820362) (lf 94567664820362)) (node (lf 131403384938639) (lf 94561490010140) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361361107) (lf 102262903406650) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676557187076642734132) (lf 101166076067876) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 83418980840614172431630340) (lf 102265520652346) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136309) (lf 6420241649148895789096) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020867820175514) (lf 6567779555349635563528) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 114852675792889672658288700) (lf 1392682) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237135) (lf 79169132593168) (lf 1237135) (lf 1237135)) (node (lf 68723570745373) (lf 837764092583641132) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258149) (lf 97865930522636) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 129756331606096) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 114361826410556) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 123151745187864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315628101) (lf 1008908577555300404) (lf 7315628101) (lf 7315628101)) (node (lf 7584211051) (lf 8707773011286746021908) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706443) (lf 774711505823563816) (lf 13892706443) (lf 13892706443)) (node (lf 837769598262853778) (lf 954858784151683100) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045637) (lf 1117009263874179136) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 111061680865316) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642899) (lf 756683904919994384) (lf 14429642899) (lf 14429642899)) (node (lf 66524279021593) (lf 837761893560385576) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389402717) (lf 7674593206973476683784) (lf 8389402717) (lf 8389402717)) (node (lf 2023663) (lf 127555295051826) (lf 2023663) (lf 2023663))) (node (node (lf 319523) (lf 1116971880478670864) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 954857684640202796) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 8707691942095406694412) (lf 15369543845) (lf 15369543845)) (node (lf 3195179) (lf 101167015591986) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 9003056040948131495986) (lf 1106053)) (node (lf 1026915284114751620) (lf 92361661317144) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15637995717) (lf 954858784151732270) (lf 15637995717) (lf 15637995717)) (node (lf 66528037642341) (lf 7231862348601457147924) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11342585993) (lf 3309941) (lf 134153572876356) (lf 11342585993)) (node (lf 59927477723173) (lf 113257214492696) (lf 59927477723173) (lf 59927477723173)) (node (lf 936862535504150670) (lf 116556554731572) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13577380161132188991568) (lf 8117315080136474017828) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 114909770817673) (lf 94568939749420) (lf 114909770817673) (lf 114909770817673)) (node (lf 33538661720085) (lf 102258876825628) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002017000365523092) (lf 9150593980134220103758) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641238713) (lf 107763280150566) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698111123) (lf 954842291477118992) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393243) (lf 7822347321140702724136) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709823778976) (lf 7231952413996934955016) (lf 123709823778976) (lf 123709823778976)) (node (lf 3260675) (lf 120958896275516) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 9002893914660080746552) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 819747494782369816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107553867) (lf 981880382318706734) (lf 6107553867) (lf 6107553867)) (node (lf 7315742795) (lf 120956211920916) (lf 7315742795) (lf 7315742795))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 120960238452816) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 136347764326424) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448465) (lf 100063074844726) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867123) (lf 134151425392676) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013723795) (lf 10939269172) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 1008922871206674460) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694811) (lf 123153624727648) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846250171) (lf 8707745999584586399782) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 6715398548333900709904) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860085) (lf 9150566937645734903848) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892547) (lf 81373255860236) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 127556637229126) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 7453367414664683094076) (lf 11074183301)) (node (lf 128105521160359) (lf 819750793317302296) (lf 128105521160359) (lf 128105521160359)) (node (lf 6241738821) (lf 1008901982364893230) (lf 6241738821) (lf 6241738821)) (node (lf 7584194661) (lf 7674692292762348781588) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973579) (lf 92369915805724) (lf 1140973579) (lf 1140973579)) (node (lf 130853629116558) (lf 927836086473162780) (lf 130853629116558) (lf 130853629116558)) (node (lf 120410953375891) (lf 954865383906115642) (lf 120410953375891) (lf 120410953375891)) (node (lf 136355885498596) (lf 7674692301558441803812) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14228299922) (lf 119857706909760) (lf 14228299922) (lf 14228299922)) (node (lf 31339772715033) (lf 7600833269868454576168) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321755) (lf 7453223270889304653832) (lf 6510321755) (lf 6510321755)) (node (lf 1056891) (lf 97867943788586) (lf 1056891) (lf 1056891))) (node (node (lf 2214830097) (lf 1008885487811067920) (lf 2214830097) (lf 2214830097)) (node (lf 1548474) (lf 963864884029063212) (lf 1548474) (lf 1548474)) (node (lf 7852564549) (lf 111060070252556) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 1802332) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 127555966140476) (lf 13355901063)) (node (lf 129204361732267) (lf 100059853537304) (lf 129204361732267) (lf 129204361732267)) (node (lf 12249052440094292082700) (lf 113254932676660) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7449960527) (lf 8117513229723985657876) (lf 7449960527) (lf 7449960527))) (node (node (lf 7600842263877932630150) (lf 92369916002344) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286643) (lf 1116988373152940060) (lf 33538930286643) (lf 33538930286643)) (node (lf 12544308438262509879316) (lf 1008926169741606976) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781975) (lf 9002947946860493013028) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870385950048390) (lf 819734300642705424) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136351858475176) (lf 963862685005807656) (lf 136351858475176) (lf 136351858475176)) (node (lf 6241820701) (lf 8707610875103090622472) (lf 6241820701) (lf 6241820701)) (node (lf 8658067569) (lf 107764488110136) (lf 8658067569) (lf 8658067569))) (node (node (lf 1368227) (lf 8265069165716397735952) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 94566322012204) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 8707709956493916209164) (lf 7986815079) (lf 7986815079)) (node (lf 3359023) (lf 8117414167024857743410) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 103366441533496) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 100059182235672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15637995657) (lf 1116988373152989230) (lf 15637995657) (lf 15637995657)) (node (lf 13282196226605860044840) (lf 8707601874500905631764) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 2885804043) (lf 3424633) (lf 9003056050843736145988) (lf 2885804043)) (node (lf 103915460059301) (lf 116555749425176) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 1008926169741606964) (lf 1712209) (lf 1712209)) (node (lf 7718199347) (lf 93469494558756) (lf 7718199347) (lf 7718199347))) (node (node (lf 936836693155233932) (lf 95668450885678) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1499191) (lf 1116994970222805020) (lf 1499191) (lf 1499191)) (node (lf 1540278906820018198) (lf 963886876006727764) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1153058410315284664) (lf 127554489745446) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 981886983751221386) (lf 756683905725431824) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 846779546229620890) (lf 9150512894450206359592) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 942181) (lf 8560117987306438590472) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 108864805060676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 114361557975096) (lf 2483134469)) (node (lf 57727112241189) (lf 1008898681950502936) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314800843) (lf 95665833639982) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 6936777493816350752788) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140957189) (lf 3539327) (lf 134154512400466) (lf 1140957189)) (node (lf 1433647) (lf 927833887449874460) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 954863184077553718) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 7305712384087305895972) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161436819) (lf 116561319460916) (lf 14161436819) (lf 14161436819)) (node (lf 1107986675685277862) (lf 117655261069340) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003542139091) (lf 76974940848136) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732019261) (lf 8560280133385698639910) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 221199) (lf 7895990169053459496976) (lf 221199) (lf 221199)) (node (lf 35738221977629) (lf 1008898683830009896) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925283) (lf 8707529812508821061644) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 120959835799626) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 8707746011679214305340) (lf 1006706695)) (node (lf 128104447385737) (lf 95665028186136) (lf 128104447385737) (lf 128104447385737)) (node (lf 6241738765) (lf 954863182198259764) (lf 6241738765) (lf 6241738765)) (node (lf 8389500973) (lf 7453367392674450538516) (lf 8389500973) (lf 8389500973))) (node (node (lf 5301723147) (lf 95668450738204) (lf 5301723147) (lf 5301723147)) (node (lf 30240126951443) (lf 1008900880973791260) (lf 30240126951443) (lf 30240126951443)) (node (lf 8929206034056095482002) (lf 954876376337989696) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136355885383892) (lf 8707709969688055742500) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1237015) (lf 136352529055808) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 774711502401011752) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605909) (lf 8560027915313891016712) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007727) (lf 129753781469226) (lf 1007727) (lf 1007727))) (node (node (lf 4362346521) (lf 819734301314039824) (lf 4362346521) (lf 4362346521)) (node (lf 1441222253865304120) (lf 1116987273641361452) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 16443580645) (lf 127552744914956) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 127558113624156) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13745036271623) (lf 3342697) (lf 8707854098070271393852) (lf 13745036271623)) (node (lf 102816082649227) (lf 1116992771199516696) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523139655) (lf 123151745286196) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 129752305074196) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035172900632860393480) (lf 1116985074618007587) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33538661834789) (lf 4295393308) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510330785941) (lf 123152819290176) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 129753378816036) (lf 2039929) (lf 2039929))) (node (node (lf 84626873552489231146975240) (lf 954842291477086224) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064487979) (lf 92367298658344) (lf 33539064487979) (lf 33539064487979)) (node (lf 123160135155924) (lf 103363220307976) (lf 123160135155924) (lf 123160135155924)) (node (lf 8658034785) (lf 115461069619256) (lf 8658034785) (lf 8658034785))) (node (node (lf 29140078370853) (lf 8043735258429244735504) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276495052932) (lf 9150539918246993887276) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 8707745985290935238668) (lf 16040927463) (lf 16040927463)) (node (lf 3227955) (lf 8117450195821876772914) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 9002857885863061717048) (lf 1204363)) (node (lf 100616656707719) (lf 119852807454744) (lf 100616656707719) (lf 100616656707719)) (node (lf 15638077577) (lf 8264961095818015064110) (lf 15638077577) (lf 15638077577)) (node (lf 15638257833) (lf 93468420816916) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403029131) (lf 3539321) (lf 134153707094086) (lf 10403029131)) (node (lf 130304812884139) (lf 117655261069336) (lf 130304812884139) (lf 130304812884139)) (node (lf 62128917192783) (lf 123152819290164) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 107763145932836) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 981880387217866798) (lf 3422724115) (lf 3422724115)) (node (lf 11437233557518980268054) (lf 117653516058652) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 118211661586583) (lf 1008922873085821012) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 8707664934791293583398) (lf 2056315) (lf 2056315))) (node (node (lf 51129237020685) (lf 756683909751963664) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126002723126591642) (lf 954855487496159272) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 106994141370981130044981282) (lf 8560136001704948105224) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 120959433146436) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630814725) (lf 3539279) (lf 115461069619256) (lf 4630814725)) (node (lf 31338833158153) (lf 94561490010136) (lf 31338833158153) (lf 31338833158153)) (node (lf 981897982089117834) (lf 7896161322331974303790) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943787) (lf 9002812830075578630164) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743115) (lf 107213926793240) (lf 134155183489116) (lf 95117487743115)) (node (lf 1360147563759878158) (lf 92366493253660) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 102158438020455122562727954) (lf 954865381221597242) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329169461) (lf 9002812838871671652388) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29139004497941) (lf 107214598045750) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 123153624596508) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 8707529810309797806088) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329235005) (lf 103365502009386) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319063) (lf 9150368766067990708240) (lf 1319063) (lf 1319063)) (node (lf 68723839311901) (lf 783720896652492844) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 8117306059743079727116) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 115462680232016) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 8117459208518689669180) (lf 4765048839)) (node (lf 1044928033423917192) (lf 4295393304) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436383245) (lf 1116992771199516724) (lf 5436383245) (lf 5436383245)) (node (lf 15906717868) (lf 8707745989688981749780) (lf 15906717868) (lf 15906717868))) (node (node (lf 9731956871) (lf 13086752796) (lf 9731956871) (lf 9731956871)) (node (lf 102816619585683) (lf 95661001654300) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995624981) (lf 1117005965339246656) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798679) (lf 8560172045895129923620) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838675991) (lf 116559172206676) (lf 5838675991) (lf 5838675991)) (node (lf 66524279119897) (lf 783718698434543656) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605853) (lf 6789149491433807593480) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 114361155321906) (lf 2105591) (lf 2105591))) (node (node (lf 6510092321) (lf 963849490866372624) (lf 6510092321) (lf 6510092321)) (node (lf 565315) (lf 819749697698054188) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 7231952416195958210572) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 134155988795496) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740061023700435124228) (lf 3408241) (lf 8707773037675025088580) (lf 9740061023700435124228)) (node (lf 8633913991695749628042) (lf 102262903357464) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858300615) (lf 1008919572671742004) (lf 114912858300615) (lf 114912858300615)) (node (lf 1076488969238724782) (lf 8707908119275567382548) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10035389081661512728584) (lf 94561490010147) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 64324987412517) (lf 119852807651356) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 8322416704) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872496543863466164280) (lf 9003001990056021557284) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 1116971880478343184) (lf 1269787) (lf 1269787)) (node (lf 67623924883483) (lf 837761893963087912) (lf 67623924883483) (lf 67623924883483)) (node (lf 1843297) (lf 1114120) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 129754720993336) (lf 8657838145) (lf 8657838145))) (node (node (lf 88255274414891845003001860) (lf 954842294161932304) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504384708614) (lf 1008900882047959084) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 114358605185036) (lf 16040911047) (lf 16040911047)) (node (lf 3506487) (lf 111062620389426) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p31417 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa8c8c3482390ae208a106c5e700a608328c5c5e50d9d1ec642b87b0a313012c10351878096083a8c2c5dd0d9d1ece412880d0f65460e02980caa1c7181c871518181c612428bfc66d01a60afa8bec8a7115221fa8bdc77307b145e63bd84ab0b0945de6e682a31f0545d63f287d2a2e707848a851718e121c443b4516f8136099a3fac8a10fe9046e32a86511805045608d81c1022945b60f6804f041945ae8b585d10b9a42628b5cee10b923b8a8b4ce9f046a3c3a8b3c13709ad45963cc881ea2c7176c065516187d201ac076840aa2bf00a487482e30671457602580caa2b7028c21f5159901e1fbe45887eea2af382411a8e1aa2ab216c8a9c8a90f8145460708118841718f433f40cb83da082a063c0c70022032a115c1ef0455453e0518440a1c707bc871514d9f8e11447d9514b8c82110421e80210e5216f28a4c5d70e1e18a28a3c1b701f945160c385328f1703b43c551438146110a8a0c729098e151289fc5d50c72197289ec0e1022944ee0ef91352273161489bc81710c3218c430513583be0f72899c049000600a2898c7310ed144be1068053009e1442896c61b0e2544ae354813705d5052618084ed023e0522894c5c703fd16be05485b10b5e16ac13f818d0051449e11a912583fa448e03f911f8faa1e664518798a233042c061511582561c76024814a8d7707943e9881d10de07fc1f886bb0c291c6638e875f0e311ed642488b10f69444e12181fca2231cec27586c4a21b1cf436247918f22223436251098de605b419c51078d4e1cc4176510589ca04840a451018ba20c5410050fd8de605b429347af8fae21ec3d750f78e0a1c2c3b450d982be1b6c0be87011f531ee4431889c9f2f07040df82cf0ece0cea0aac5db0411053e0aa8013029d209e1f588269d4317f4127832b00da08b2414c0030295209e32280ad08811f763978398800704a409381c8800300c4000910d1d4e000c88a82a71fa5000e019802b000607b47d185e1041d1b1e3fa88a1111503ce30a807ba20e1f72001c2a71f45000606980f300f6035407880cd221a000436391090062000a3c5c67d0921000e87e802b018602847528281081a3a8488c88290f161f9c0018e968fbf19f424a46c78d8e000401891008d8f0004884400783e64362000c02f0002001c716911505460a0414c86491f2e447c3ef878b0fce000c7a34007806643f414082991e82000c3f3878b0fbe447c363400588aa3e62000c8270bce07b43248033005e00ac7d4800122264442000c007000a00042fa821507fa3ebe3f1882d90ae20b27d4cfa91f5d209e87e8033000a000414082991f423d0487b80030fce1e2c3ef82150bea44123c3c787104d44860f6820ca23f001400085f30429446e4139107914221ba419c885106543fe1f390fe8fcb22843f24f979fa6179c7cb910707ce00ac06183f7014614042828fdb08aa3ef2883c73d0b82179c1f381ed0056030c1fb80a309b2140488f8787220e446c106511f8fca000c7a184551e91000e00280030c62099a88dc6f91ef2091c78a4f97800e001400180011e7e3e2431882670fce10343c58f851052445a363c033005e00ac00280031f36389478790fd05020a9c15182991f463d0431882670fca1f9c3c3878b111620a488c8f9722361b1c7d280c30056007c05181531f32140c88ec4551f3d1b1e1538fa30b820a8c7c181ed0e7a030c00f820d048e054c7b784d90df20c1c363511b8c0e01c47c18fa303da08142f2822b1f4a0b3439e84851731441e437888b220d210e3c88842a233001c00091178be20ff288ac5e7005643ca438c78b10e1441e30a85990d8144068809106a2233f148888f12a2270f9c20c80c307ee38c47ee80a30a023ee422a8fd6a1ef00cc87b81ed00563e847879111849608323fcc7910ff1443e3c58828a21b00b46e9510b8bce43ca884c03300623a7a883c0311d553ea620c840f1f5144167cd84131f2d3ebe7d78fa0a207228c3ef510188323a9287fc5e30a0a0fda7d7cfaf081a3f1287ec02b019543ee3ef88a30fcd43e63ba86fca1ef176c2f38fa0a1eb22843ee47f78fee1fa644887e8a1e707b410750f18be61852877c1d9094e01f4876c585020243ae42f87a5910a1e92331c16702d600a232fc6630b46197a874c16902ca00a2873c0e301be00a426485450a86190422050e581a603fa871c0710459438640188b11149437e09582ea8107020c04480288daf09b416646d18dae169436850dda1ba437c1af834714dd437e86e8cb1068a2a2286ec35906820d5c53b4dc59b8a0a447a550db8522376a86cc12b0d3e0baa86bd0d7206a11ac81050d788b2114c81650d188d6413a7f2c32506d907f60f281fc9d9b07bc2d682e1045d3ac675890d11d993ae67f290d705de0c0c75c50d79fd60bc476750d1a1a23b641788ff2a1ab1d74138839c9d633ac418382ef06063afa869d0d3060e0c0c75750d185ea0c2c7594fe99d3a0bfc7ad4ecda1a23ac676682fb06223ac2766cecd05ee3fa2869ce9b06223e02868cec11fc60bfc80f50cf9f261a0c7c84fe59fca3b1417b9014a19b01a403681c8a197091c15a4dad809a0fda69ac04902a534ce69a8d33005a00c46d64d339a6a34e401b8d329a6b00bc01a803b1a693a56144828f1d2943268648e0308d242f2864c46b08ce3802863c1df07b1) (ReplayFast.packedGroup 6 0x1d4e20084930d1f1d9c29446898d1e1d4c344523383a248aa3d0cca507421e84650877b094a31ec0ef9231a44648be40b88610b0d48b60ec8a6aa4571df41ed47a1994a32a4328876f16ea0e84582857314d6073490789d3017212a403e81010f421e9c43c888724531d243ab868aa44f1e9c40b522581c20b32911c77f07b548860229120a43f1dfc89c83daa43b035423d521b90f61a3290cc0a30191485e22e8dcca42b06ac8aa858491132064444521383c21642908c04523a9483e259920d83c2164a905d2050b0d1ee63dc8816a41319ac34652078b0a48164308886a40720dc3cf52018cfa0b328e2c67105813f368e28fcca3ff0a8c8c451fd81fe44bc34651fb8e4a14c28fcc74923ef21e442d51f5a2f243ac07f51f3847a3aaa8f8c8790e91478640b88612391477e02791d58bb64482876cf7f1ede11ac6e4406383ba129c05d90ec80c3018403181c8a3731e4c3e6516f8baa18a2434c1bb10d1452e07e868b225f1ea4444512d80320242894c5cf23a9449e2008528a22f1c948a25111808a081a880ce9f0b9e3aba873c56b0b05439607282c8a12321ec3454a77826e1aa417648b790f21d3235dc5cf0d7522d606e90e691670fac8dc48b18bba1962457c1ef23c122a60f791de914f00c489348a383da44ba450c7770b0522662e49110912311648484293851e0a4a1a8c35114ed2236319916e910b0f8488b488380764402431c1e52251215e1f5914a829300f40a448558dca44b216cc1eb05b107e60f281f884d307a4134426783d2099a40dc1db21c90ffe1f083fe842f079c10b421583ce08520ffc1e503fd07ee0f281fa8403079410042dd83d60b721fec3e107f91ef640d87bc9033206c40c4801903620023ddc81b0f751ea640d87a88377218c0dd47c790c61f1a41ac863106920f6431883c901b218c42a47a790c61e9a3dcc8630f710036406800c8fb720343ed479d901a1e723c9c8570f2521ee44288829077221441d47f1910a1fc2425c899109521e645488a690a322a4428484591522112418c8a91061201645488048fdb22a43f648679162219a3cac8b10f29213e458884e909322c44244837916220da401c8b110051fee45887fa90db21ec446480b90f6202a0c5c891031519ce45186728fa322843e8478591421e12420c8a110811d6e45b875a90d722cc3ad4869916a1d6a433c8af0eb519ce43c86728b3f21a42cf47d190ce167a3e7c86d0b3d1f36435859e83771f3c0dd47cb8f9a06ea3dec7d103751e563e581ba83171ef40c5400d8f2a00323c9c79300191e3e3c7800c8f1b1e3400647898f1200323c2c78500191f060e9858510b622a43e081850352229c393874710b222c44018301070547be028850107ed12fe1f284bea3a30f9c8e851c983be4722658c249196146ae0f791aa9b5b0f9c6d651b187ce46c28dac1f1236946be1f691aea30f07b48c3518983da46228bcc1dd22f144d63bf9134a31f18cc8c7515b87d6456a8b3c6a922cd450e1f59142a20f07cc883415583da05528a7c3eb229d081e0f68206841307b4104427b83e209ea1fbc3e707ed11161f58444887f0fac21f443d87d610f286fc1f321bd08b60f7822c845307bc114422f83de08ba13ec1f104f90b9e0f982e685d707cc17544d787da135a268c3ed09a1089e0f7822685d307cc17442ed83e60bb213fc1f104fd102e1f4840a88830fac220444387d6110a26ac3ed09a947361f491cca36717848d9519d83e246728f6c5e522d908360f6820ca25707cc8954ea183de3a8287fc05121fd47ae2eb86cea3d30464034822aa3cf05ec8f2c85d0f6f22643db51e3836e06928f0c227045a180416651dfa1c608b42fe8426a3bb04b40a951db807a0fc28ecc5ad0d9d2136431884c8ffb22643fe51d784d60e5a8eac6c307e2208c44751d3823e2df28e8c5df07ed473e0328071084d0b1e3b482c70391473603886070815472e07480e500510fc61ef83f0a3931dfc2c151c79c5e3e3c0ce8dd4a1ab064486a51c5a38a13942708e5aa38b39b4276908289a70fb426951c383a20e9c0c281a8a383139484251bf83a621940d487c990361f228dbc1df236d46f642e88979132225a1a8c351237a28cc1a68a2ea37b0d941a98b7886a30d9c1a8836314dd46ee2fe8628a307179c8c150b98fea2072849ce7d2126138c85c4b7d87be00f40a387b307e1134e35484d294ef2df453b4fcd9f4a38d42718fcc89a704dc26951b9884e10ac23f840aa36f1dfc2c1913707b546d61f586450b7946ce02582a7019532c6022806501212df6658836106962df2658cb8b069e32c28d8c05307ed29de53b8a3b06922a228d7c12d09a946b600d8090a357019411651a98c0a18043b451a784d60e6216dc1eb05b50a4e1498db8a34b0fb426951a390ea1e6e42b879aa34307bc2fe8228a33f034c160519d8c8a02b413e519b8eda1ae43a3420f83da17941074e078b8a18526fec2cb1bf719ec33b85bc9bef07a404a82689beb10ac2138485081537c66f88df71bea11447034df79be237ec2278df69bf711546f8cdfd1bf6119c6f851999aea03d46e44c5fa1ba46648cd8c5506ca317a8cdc34b06a631ea8ccd0dd14d629741a68a5ea32f013c0a551958ec61d7438d51938d361a7c1cf509188ae114c84851918d361a7c1cc518f83d2026c134518d83da)) (q (ReplayFast.packedGroup 6 0x7bc165529b8d4e4a6a99fc7270e911b5e01491cb0dad4cf601d81f8a67702e40e781aaa6730b34167826f043a16f299bc75f0a514cd62c981c109214cce31d8658a53f036c94f533188d6396a997c4b508554cb636d815f0a354b4e0ee80d525a6161a995c1950e621512994c7810e2d4c9e06e80df0051489e91383dc816b02d40c181aa870706143938382a64b1bc419e532382be1b6c28c5321839a4c7e2b988ac8f9f1f6c3e7531d847e3aaa8fbd1f70e9922b61d988aca63735d47be82431d3520062c393171002219298cc6630a5144ce05081f122654c4605080c882374c4408d8bfea60f0d4c983531786a6057498ac6dd06454c4e6e482911d354c4608d86571a5d48263089208a61f3a9c7e982911ba54c36329874c8a5705b4295530b8aa2289a984c6db0df94c1e0ae92faa15737c4448907d08d642aa098c13502620722982c4c90af14a9685392a51c05302632a865118112cee2b385690a9e2cea981ca4b0ca2291a980c6570caa2ab297fc4c10a454bf62b385690ac22cd297dc77723cb07648f252f981e2031a97bc1d707721dcc1ab83d8865f3b3419749d384f619d44e952eda5da34b297ac67d01da124a979c411081e097a963c163258d4bc6208840f04c54b3e9678eb0a5df2014408522383be488a976c4991a254bae34f86d2a2ff076c8bf877d0fde203c1ee4ca98ae619443b781d3094a4a246549244a5d3073c3b780b92561451e0e787a70f8e451a973c0b9039e129c94490eba1d603f2972c0e904460b3a6eacdd501f949d60ee927501fd4b8e2608526a5af4b5c0c782e6a5c3016c10b52c98cfa4b2296bd12b25ae0ba213ec64304f94b7e3298fd2a5bb04fc0e681a8a5b7074c2529288a5b31c943a45249a49206ba883c2ed220e1aa42a252d78d4e151296ac16506694b4e23d92d19076217a967c12b05cd4b360b68528a48b1dc492252cba3960b3a964c0ed059d4b1e3708320a33b1e2c8ce8c82a58b006c0a5483f8f7a20fa961c18f039149ee3af8761194148063e481aa915b061439388ad0355424632984ab0ee245e493d8ca990be1d5c84847c18ad61f02652c8710b3d326e10c82cb05921d9c64d4ca184320b3c64dc1c7067532361358c8381da480263dc0750422182c1304c6b809a47425bac72f04e60e72582d0731ca213b4829406180c202423b5d1f70b05056e3b58b0518f6056c65483bf258529ae0e2811882b7056c65249d38c8a12420adcb0518f60744654928d10261edc3b983bf0a96274c0ad8497094a126c3288ca119064a040f080e30e4e1c946358c9b032a15d40e48c8d02ae04640e88075011e2dd45358361028205da4e9c9d302b612a465252c38ae63e3a90fc1df243d4b060958150a29b45347cd415b82b63f0295fc5a30b661b4a104c5e504112f5e1388bd6a57b212c42e4da39b46354411b8d66a57701f407f52b987b606ac95bc7c7102d4ad606a80fca56720941f852b18ca24992957c1c10b254ab63b29232a557212442c8586a45b088c5ebc2df00511e3e430858482b72f5c259922c82b3056c0ac82db0ff21e3a954c265250b0614942528b80ea05f2916cca1245a32845828c7b0ad24a2c90f528587664a12197c32f05d537563d287ca9073214441c4dcf9baa37342278dcea54f10bc7b952a588a63e8a951c6eb0ed14a86217929f8ce211ea94ec72b07364a6e3518768a53319c415f5297809e43ca94ac615252721c43ea5291a52211a422b8f98a5233e7c2298fb6a51f1cbc1ce526581a619b48a54bd797ae2c144e9926519494a361df877307b54996932928b18f5480e90180fca4cb499463d528b877e32a292cc3b324b1305e06980fc97af2c14650856913a602e40e78ca5096a45e442f87a518f6496c07e83bb074e03340698bd718d6305c33e9232a51315ac3b88584a50f1d941ce52858e4e0e12941c77325030f6c93fc74924fb21e4408520ba4161a2a8f2c58723ca05f293dc77b23f245e293cc33b18bd492e3be924aa4ef06dc92a48258fb6209293ad0eb0b0d49ce3f7879ea4e309bc32340898112030408a526f87b249b63dc817ca4d743a419d5269811e0452933c0db08f949963be81d10172495406a84ad1905498e39885488ed71dac65252618552045292fc0c1017e00a292ec5490a8e13042be5259830a15ac0e9885b22a602e40d5476b960a32a43b592591941496e255921ea4b315ac3b881d307421294328858510b6217c43c887b24514876335921ca4af0124061525587b6489c07e52518e564942929c0df023149460c682e5073d493e336924aa49b0384919c26b05991dae3b58ca4a3e344ac1cf476b995219443b78b050ae61dac1d08c7b2466492c408875723e1492e919923d91121a2a299c6510ede15cc0c38725085e1d2491e8532a4931f0c3db817a915b1d243e4c7c911591dae3b58ca5092e12a424d89d31906023c0f080e30231491e032822aa48b47e42c25147a28e06aa921c5fd045549060af817ca47f19ac23d4c93830e157c3d0c7250a651dae3d087830f421d843b58c93194948f640688aa992731ec654865107422c141e785732466204c4088815109621e443d87490eaa1d5c392868b1936125c254849b032a274c64181e101c6124c0e483f90802055c28d8c92a4771fbc15f5239837205da91bc1950e62151a91ac401091d) (ReplayFast.packedGroup 6 0x2f969d78be197c20ee41d18be497c32f841d78bee9bd72fb40ad8357149137a66f584511bd151f62298deea8f702840625479837a071408854778cfe43942205475873a064406453af97b24ebc5e354738d2644a2a38c15f23c951be349811f05b9081e0278206a87b047ca1e46bb87be1aea45ac1c51169165e17c85968daf4d0436b53399bf64ce2916c1f32459457e2dc915ea73b170c9ce46c18b921b029dac2ff27691ec62e487b0828f09140a352d389424b4a197c06d065d4c363b7930ca5d312a4974524f8efa493a3e0c3af0f8151762fb945ca88f0774a23539b806e4e6a950c0db2541305e0ed8c16a4b7077492d545b82d2516a889c03122254f1e11e93c687070ecc1c1528d83a24a32944c1d3251122360f4888c9107079444150c78efe431a8b1c04522c551b60269218a8d7179c8c654698c62099aa33c53508854b3637992cca8cb17dc2fc8768a8c71b74190546184d64a42a2fc0a1013a0b3223ec58525a211f296dc77b0ca247dc96d516384ae458aa2ec6350baa16f2035c06b0391516e10f833aa63b091498e54599f82515e6bf80f51ba53ff67fe8e3d05ee38527fec30f05f23aea731c5f3042938ee71d82ff05fa398a71dce3b062a3ff2908c2572421515694d82eca8a7075c0bd545183a2076c0eb8964a09f413c233944f88a2418a827d05508aa413aa26d44d289e31c409f8a82a89f05140a08a5ea89b286c57b81431639512e1d183a71601512633a85bca88f034c25590eb22f144ee3bf913aa88b194c3b7868aa8870354251866b08f951060e981aaa87f1ddc984543d8d260b6a955c77703b24aac991543b8d3a135aa1cc69f278150de34f86ce91274c244248892a86b17941239120a867341468d84a113f550c60f2888322ea2232a17c49b172520b641687d8a85b178c6d651198082028488c542b84924d32a14c2470419509e01e83f1103a1fd408f82db262e2df23ebc7d703fd50962d985a50cc14e1e01f9386a847028413d479d8f3a20baa10c32505d14dee0f485c126f5507e175839ea83b0d5ca0dc17b0f720f62360c73b0d81506600f814a914f016c45354178256052a8d8c5e7236111de23b9404a227171c88954158b8e07f28f0c1df0efe47841ee44bd8f0a12f43e8483f907e11eaa09c5c504861852a08c05123a1503e902868aa81b04ac176540b84a648829dec5d3277950262f2804521e5501e0ce8afaa80b017c2fa83fca80746f438050d986ce4362410c2a327ed1e463c88820a803177c8f753ff8b66135a9fec375079d4fee34f82ec81b3129454740d781ae03643c253f9a4fa1d129fbc5e5230d2a8e1c383ca95430cf41b64a1f943e4fdc550856b15454fde2a9855f15514a6606d9298a7eb013c10753f382421a448dc53f18efa19ac0ed84a32437486c1ee53efa40a1a329f6c77d07ad486e90d8814a68b077c3bf87250aa20ee49a293eba4fa1d1a9f4c86d10e54f9e192836aa7cb04ac8cb516787da459a9f1c5e124414f8615293df8bc24a5a9eec63908794ae63b8874ca4ef15cc25480b9039e1dbc1df927725714a463988195073929ee1df83b314f54a063b987252501373e9488dcea7b736bc71484531c494f5e2b393d6a7b307bc0f6825ca7af2284985d1bd0df9287e50f930b14413b361928ecd05d5351e02f82149a7b17f49e44d399a7a0bfc1808d389a7b34f418a8d46a7ab0a0432f53d38c7619729e8c63908814f3e2d5822aa79b191422153cb86520baa886d0fd05d5223e2f8805d07f91ec6189910d033a223c3d891049bef18c41458df6a7930c9411653c78be64b829e2c5f10c294f0e8818788a7830c94175452b8de614aa9dfc40b00ce10aa9dec03f04011fe61388191072d165e01d8377023e09a43f587e50ff21f4c16e859704014eee02481532773007c06451af8a6a46ba9dbc77907b24ea437e53b58ba21a4c0ff82db0fea1f4a9d9c1d125714ec62ee86d48017002c16e53af87522f229d6c5dd15e94eae3bc86fd07ba4ea640c889ea74f1de41ee53a58c920ab29d1c01901894e86009801f01854436272869122194e7e328914aa73b1be4361539b852207f29ccc07f2346184a9cbc5f10c254e5634e91a4a2cb00cc1f8916500fd1f3641687cca72716ac32c53918b6619629c7c15f26124e367d4817aa69f18e48a74b65a69e2d928e9c4ed23a54e2e2d986cea713003c00d8150a70f4acc0ff53858c961f429c1c2e905ce16b49c0c01b045d4dfe050827ea6fb1914056827e994b329430a537b8c621f429bcc00f07ed4a56421882a90c7171c94a8862a23f447c0fe5353a6a618529bbc0db03754dd64b7834d12e54dce3e9878711094dc63c987d8a6df181c038822e828f00ec1848175028d4db600c80c2a6d717648f7536988fe209a9b3c5e326cd1b3634e86cca6cf13fc6d653658c7219629b1c5d91b594d8634f82e8a6bf17841539186a6bb0e9c636535b8a06053a9acc01f02a14d5e34e93558bae1b4a57ac69d0da91ebe57b8af507522c1a0a3c1470f5e218a9a9c6f706d90ffe2f8805d07fd1f5e43687d6a6a3011c1fb534fa69e0d241a78a5ea69f28b41a58b68a69b01149a5c5e522414d260328226a68f19b43455345877245ea9a1c72710cd058e1d481630dc20b541a0832122f61fee3fd880ea4ab1df40ed9254904b20940fe534183e2))) (q (q (ReplayFast.packedGroup 6 0x2c92a91c63f04fd528e0df94a2a897037c0b48072803b007400c800f043e43a40394cc399fe2c941d98cc2a633407c72083011fc5334ea91931896330e8c1db83b91631319e0df95489627512c6698b13078a319a510c1d703a2077c5105591950a0734591558f82be506aab3c69f2acd563610285e8ab1707c40f682aeab130a9c08a5587a142420422790ae9beb37d42ff8426835f0edcaaa92b7035d5616158839b04fd5316a6284a50936336aac1cca7077e2c0aac0c1d1076e555495b81a489971d943b385b90d56132c014557f95be0efc60c4b15962a2c0c1d38c68962b0edc1d18b14aafb0edc1dc8af096870edc1dc8b42aaf70e7c1e755798c7a1102abbc69f231555d604f809d039155ce007801101dd55c616a92c6aadf46a4117556da1860c2c77b556b944205145334a6b837a29aaab4c5090a221a743675567a91e1432ab2c9530932252aab1c35f16d1393672684491ca555861b285692391557e1b294d0a1c3438499f555d82ae0cf2605c353181548562b49214909b213440b538d8db6057c9c68700aab705045b655398da2430a400c3531001540e2b29538a807540c36d9402aab34efc2105557868a2f6aaaac1d1076e0f62aa9c1ef03da096aa85c5632a1555462d685b30cfd53460a081d7077e15c48bd8813102e1edc3e394d0aa0b057436e9504aa9f06fc2935377830a4ddaaa6c6cf1d61552e19c833702d208aaaa4c1c702315506aa0833c90030764a8191bd1001551e03a817690031ddc40044c38986149aaa2c14f1c91550e0a78e50aa83070c1cf553f83de07cc19b553d8c7e508aa9dd1bd0dfd54e60e6858310ba216c3db915329a353440bd5537a6861c9c1d988a50e8d54d60189123222554ce31a865ca89319e4a2455318ec21d9c3138712aa5f2b641df8c06a8fb4194a3e9056aa5b0d5ca0d552b878a2b32a94c4b3011e45caa0dc1d72835549e10c836929b1506e09f83b7283554968e68428aa470fb41f48522a91f07cc1f686a90b791a3e0df868e9f2f08647cb53078ec21d9c63dc6270e352006400930718f6523a45fc8bd117e16f2a90c34d291d547e1898ef8aa3b1844a8c551b8816109a998c1f103de5222381d3311b691bfe38187510dfd546636d8700aa2f130c2915511aa2230daa8ac7712a291bf635c87770df944e60ef83b7227154562b385808dfb160442e885b112e21e437e919b8eaa466aa89c35702b51f260a18ab883531c940c387470f9206a2a88cc350d6e30aa23ec49908f9543e2ee87128ed71dac99f54f9912e21e4a7c550d8ada1afc3a654a186ca5282a7cc6b929f1542e1dc91c8a92b52541b28359147d47a692391e8a513159c0ec9288aa1329dc2865507828206b2a82d38d0df9455609f9154aa071ddc2c35501803e006c07754ff83aa04fc05c9154a57305b419e5155878a4552944c76b257147de2b59289078a47daa7ed4ff29fa2c0aa7fc13f0282322aa7ec1431661524ea7e9493158d53f609f8141179953ee03a825ea37f46fc2c24d3980ba0ffc3cec79d00fd281e69c8a06a9f31d143aa86fca9ef06f42a2546383860cf23ccc15d28c51e2603f87990f1153d61da94a4a27315a489c54f38efe44e689c90c6a9e31ee4a2954ef90f22252400c1d9100153b63bd85869c771dec2c04e119c763842a75c4a5294953a602e949f272d539e1c881c8a9cb1b741a98700a9c7100433f54e18efe479286bc133039122de45b88109f533ea40be4bc586ae0d2c5e24de1a1ae379c6ef84511bc1537e10c836ca9bb06540c684d4911b22340fe54db8062444c02e9122a9b305b419d488d911a1f4a6a3c5f51a8d535e0df85929ceb39d417e9008a9ab07441df917a90a321444085201893e2d526a0c18724024b6269cc1f51a72350417e8d8a8363194483841ad835a06c40d754d3807607f2a68c1b5035145562b5928922aa06ba3e0c7710f81533e8e691610591533664089d10942327a9bacc5f1ef13ade3bc8eb693b327649ba835306be270a4ecc9d902b60d144bf54cb86be265a65dccbb02b631741a98a68997732ec1af834714e932ee65d8345155553261ab8b72a98f2e5424c8bb2a4df0d9c5434ee580da08b275bc1d724dd38467728e1106023ada888c2532221531667b849919b9530e0ca839ea96301c41154dbb80da52c26adc4671b7501ee03d8612940f34e46ad47fb8ef2075c3fd49f193e2126450353a983ae4c2e1ec93a90e011e3635c930b0b0d062e0c5878c87a306541e854c18a662732a5fc79700fd52f63b087670e3552ee3b686b90df952e636e815d10d152de3bb94b583b2161aa54c35f295152ce1ab8b4ca9630cac11654af88b211eaa56c7610ece1c4c1b6531780ba45923fdd3170ff60f62a55c4b322e552860eb94a0a9530d6452154a78ca22f628f3d1e70b0d51de240882728ed52960ef94a0911b1f9444654a3838e04428e4d1c9226e431aa50c77f245e431aa4fd1a300fd527637c90c2a9374aac5e75249839a4922a4cc13109ad525e3b087670e2552565e4835f1485524e0a18ad0a9231204413548f8dba1c02773c4511dcd52368de8586a9172fac3288bee9103225c440548981c20b22a43c85f10f61a12a41d483290e0d641ab8aaaa90f056ca42c36514d1520e67e8c7906be2a1aa40cb8917720d9451c547f8772301a9d7c2c50cfd) (ReplayFast.packedGroup 6 0x67e0cf81a31c4533062ef8658997b2c6c65e83b319c12dfe55a8b8d07662dfa589cb131981582e3bd877119fd581e2768e469baf3e846eb84531f711ec601a87b0865f04bc19746018c7e1802b02c5d32c0d57363249604ab3f0754ae644c38dd6130aa93c7752b3d1e66374952686a70d4c3cc55178dd6545a933c67124cd4e6e2e6939aabd31e0490754d98de65362a58c607296112f61f284bca7af1db49eb52b189524ac20acc15d02b137d6af48df4a7df4fbca764f179e2e08cc7555609846e3c2a6f1d6091bc611742328dde9bc7378c2359022ac1340ec816845f1bcd57de22590208893116c2248f98a98f18f421e5487a10251ce2348dfea85f37fc85084532101503e2fb867ea75f3a947238f9aa5673a9c7e882371e29481e2ea865c850b3a9c7a38fd51c5a374c1428fb4a403070c2a2453f815614fc0cb4e3b894a38ea5a7cb4f16ad00e601c94729eaf375c11b8dc29b2f365c7c84f3ba98e1294a174f379e6e38d42738e249e6f13ac2748fa4850b0a14a184d979d3a08dc786428b8516365a793c4b3022938ee3bd940f1c75392e07081109ad735ac7258243046a3cda444c8892bf53ba63bd92070d153a5e27991b09d133a24afd4dc58ef6521c2c246018c024eba6dec5c700ba07fa5accb4d14520d945ac4dab9fba36141218eac8517371474b828b1b792d3e9008b4e9b2f3d5c70182851ded35be232844b1bf1343e24d8d0e9ab3356479d8f01046a36aa6accd971ab208dc6b74d978486365a748c5ff090a19fa444c8892be13a3e9158e89911257da568cbe715a20e9c5f14d6b9ad6355411b8da880bf017c8dc4e4b9df608f47474e47a77a174c01f92b29c873ba411e8e889b2f3a4c11e8f009adb390c72584e11c8d357e09084e316f9355e2e88fe09a873a446af8d571a8608ec6a44d5f9abe09041198d6c9abf357c6cb4e919e4e091411c823f1d213c9e7938e83047a3b2a793c243046a3c9ab03c5cb0b8a3c029dcc5c70b9a174c84a51f38c0208aa880cfe109da38ca6afc2371abd410611b8862a05f44042e885d31f49409681284ed09c64102812d02f09ca4092143cf47050e3f4a6c1cfd509da38b26aed1f31b0635746a251f3a77247cc74053b9848608d478b51239b0609046a24e8780264ee26aec243046e35726a6cedf1d0e08f46a64f2b8d221b126b0cf2b1b3e352c11b8d609e573cac76a823d1d093cae11a82431e553cd66bf8f15046a3a9a791cd7f1fa208f478a4e8b888e3a8a6c8cd7f1d4e090c7e84d679b263b1c11a8f249aa336447458d671aa13a2e11c823f1d1536467918ec5046a3642776c675228656826d1ceed1b45359e1198d669ddb3bb411e82431d153bb677682351e6937161438dc483ff00c489181fe841712241055129807a13b489455c38d52570ab02c5cb22d556467e98fc108963ed2141c2832c093a56225845d1f310a0e74a8f4b05063ab2510ca212b21581679f8f93050e3a729f7c77b27dd580e24d92a0aa0b0d4ca82520b8ef6482ab00c1d706ca57eaac8d5952b2157fe00a95fd80420322905c4a50caa482a737ce6f09c23972afdc77d07b957e66e98f9d08a63ed29dac11f276957de3be868aa40b4814344522fa45e44d2afacf792be73f4437c8fd491031dec905468791021a1a918c1df0efe48c2af8c77d0d0d57be444922aabdb1d541c255eba0e61be48374113837e071c08955e987d20f9c21355e7826e1432af2c725030e157c298559b831a56dc1cf5555a5c615e266ac18f2b352d1625292ec962f2d141d483bf162d2d165a283a719a954962bc8510aa47131c2be54e3a1fa549245bc3b9116e5552a46c5ff29c51e363bb878ca87f1ddca46943ea42b392476382fd1fcd42ae31e8481087941fe31f827f2a4602940e4438185a60e026f8c1dd242922466f890ab112211b4234907ea42b02e490a55e3a89a3922af0c3b71ca122de2b988b6abbf07c40f682aaabbb27a41e289c6abb7017c10b4fa982be3ea498450e78eda439a954c80325514a16328933ea1c3438494255d9837e1642aebc3ad075e2ca2aead011203a114480955d38082030a0d7c13f035d5746131832b04bd343624e8d0ca337466ca5d4e6b861e39aaae7c36d1c9157360eb81cd1315572e31a86589c8339047f182fd1d81572643c8742a2731dfc89c54038eee500aae3d3a10e39571620092ccab8704dc26a55c1ab82570c4f3835f12e5570e1ab835912fd57060ad89c706ca25b2adfc65120894c2e36e834d261526564ca83b9077e26224cac995076e2752ac0c7790eea2792a0dc651186d447e09f941b036a5602040d11f010156f60968506ab77005401080c2ab7318c48dc536d801e4db20fdd29303f51dae2b5876aab6f04bc86b55b584e202baad9c77d07b156c61298249067554269fd9508ab5f0ce4126833caa4702a4a914e5b807e00ec72d55ada1fa0db2660cb2319820ecc67d4ded9bda41842299052ab57057418f55a9827e3942ad3c5ff081556962298e5eab37566c2a452458ca24912ad1c69f05d55686071848eab3f1ddc3bc8cf6ab3b126c595530b8ef24c2aacdc547099215f2accc0df00e5565e3b2829d0736548a892c03122494ea63bc93a89e63017402d8f3099872c54661559583be074c0ec8a1a9deb0f3c1564e759cea3bd2ac9d08f05fe3fd2aa4ccff078a)) (q (ReplayFast.packedGroup 6 0x3d3c02e81e92b714a56b7896f309fe402a315d6f108da5be4b7b90052dda4a5431596f1006a119422c846d07ca04847fd805d2dde401c7ff85c10be213fc322900b1e9e1a440f4809523714a5694a96f12de613cc802529588da401c23292952002106c6c4529588ca4004b7884ff0242136423284591ff601748058fff2dde110c22085f10a5a11d41fe92952d3d3fee2068ffaadf313cc80356f1ade2004c1fb85d90b46007cb7691b108b25bdcb33d66720115bde2329000adeb178c36a56f388da401ab78d6f108b211b4b7996ed236200d42328ebb200240140f2829107ca0484b77840d22263fec02e94db0fa602cc3c256f39ffe5ba480356f1adda46c42d985a507ee004423284592dde4004b33c5c1081a3fec75d8fff04861104b338475111d5bbe800841920115bb66c4846508364002b75c69d2dd314d426a56e785fe0c4418a8e369c7f38fc17e830f1fe538fe72a82f71c7d4aa610c82cea4cb073c05c9264915b0f1435c874c8f7f15cc45696e30c921efc95482acadcb0d2c74456e3830a0ecc0d54d418abe3502b49c5a32d25536e12194daadc313fc3684b0f833a1ebe3d78b192bae2c3ab6fc5d50cb15b7616a8fe2adb713640a78f36a73f1dbc9cf56378b4a1962546c4a31d1d132628894670a19063e0c784c90a8506ce27f81018bc60fda07dc0fb0366040235ac7751026205444b887b2c6e1c02326c15d0f79036606c8aa509362a3206cc49901b1160e35a864d0e8513c62c184f1108a216ab6cc773030e157c9d9561b81aa586a88ec451223937c62538df0adaf0c0475752858ede4a12b6ac05b2da717148b256d18b4216b436a5205895648148bc523b836648ec43e478f8ef61e3a812c6e90e3535b68128d6cad9f16ac2d982ed2a950b6e09282daad9b18e422156cb8c3a188c2de56c98b6e16a433056c7ad66562a7fcc1f50f863fe417e8e60a057174c2e3902aa18b172c2e285cf21895b1623590b0ad871754b5d8658a07f409c81f84e31c915b0622e8f9ca4df0d8c93756bf95560d8467e4d6fad7e35bc85084591bfd5afe8588e03089a429ab5ec6550cae348a604cc09180a195c69856bb8b56168c31456b98b6216a431456b786e25ad61a88f78ad6716dc2d48658ad63114c6ff56af9be6113483d56ad9c0a423c22f90b2ad5716d42d38658ad5343f487156a7a59a52c4a6c50d782ca435cb52c6e9067108569e18214ad4717cc30941a183ae076c4bd419f833e36bc0d08dca80bf079c02f47d78ba21f5c7955647894a5982a7cc7730ca6591c91e517b8ee60d648bd881329f22042b50c12109ca5a7e34884bead3b177c9b2569b809a030ab4cc7e504cd4a4e2e3824322264a4c9e25697ac6a44dcafd56958dce148ab43c6cb0d9216f20c9c1932d0d59b6020966cad2716cc36a5691acfe59bc2a3568f83c2163ab46c13f19115a2eb3f85bd086e151ab44c1950e620e6a0d7c357035d449e3739126a6a310849a88428933b26742548bb2acdf0fac2ee966eac7b1d843af963cad0f063c01452ff8022506221dc4c12a2e4bfc29287630dde070c33185bd08761522b42c5250a46071c3b38492aa9f5834373954ea4ff49fc1ec5683a56e0f62b19d6330b795a0620186790925498e0ca9262acff1ca439685bcacfb038c249567b8156110a0a6c015004a05329acc01126b159e62fc86eb0b7959de02680a3018559d60259120ace71e042c656718c6e18e42a0566f8c7216f29cec30d273958fe3c0963eacdb028c014566b813a028c24856698f0e0ffa0c4c7e5013209a40c4878485b71a5c16d56658fa65992b33c82f0f0e1f6cb32c86f222619549cb510b80a6442a95ed4ed257a146ab31c56b077e496ab30c77b0b09583e06d960eacbf12ac2518c7ea9e7077ca7953918bba4e448c253cd8dd21da286cc1d500fa436271cc0ad2799383e866822e8f87383c18a82ff1c7105de0ea813f017206b43e187c50f6e1e940bb81b901f102f6b2f89a7017a2622b2fc0b901762b1a8bad17504013ad6377852884fb0e3413e4e0f9c1e0c0475a565da5360ba272fce7b1cbe113c73340e981d208b2b2dc29d018d59662b9855b15fd595e35286a10ed1595612a8154aca717f411656518d361a643b4564f8e1e1b42b26c5e50da9592e8a1872f0c8a0e728e2c0db23891ed60a0817b0f6a1462b24c6e50dc616f2b23c7570e895916336919e8d1719ac251868aac87086464d829b04b90c860ed8320ac83076c06a877d0cd6128c8fe563f8dce1c4ab1ec401224e071c249522783b601f4190d22701fd0b5e16b8320ac77100421447b98f7257eab1ac77b2c6958e620092f4ac6f1d64346563583ba12ac2c3513586ca44d2b19c021088558c67f3904705fe3b1ab17c6e70a5158b63c09609895a163278bd6091e2e090411d8e80ac5719ac91e56299faa0bec7b156278f021642b12d3410052472c03282ceac47076c747543b8a2250ec2845621875e0ee465f561f83b60f6ab07c671253e583c160561da44e03f26c1cd831f393cde79b8f9f1fb613b4717561b89464952b04cf7d2c123a6ab0cc6410879585e31b865aac2b360422a8d7aac273dbc7bd84671efd4dfe9bf82acac231d743b18712a45f077c917560f907a1fcab06c7810b2548f63be923d07ad4dc62ea85ab0c6e45c431441f9a6e207e20d1c1b708f5) (q (ReplayFast.packedGroup 6 0x35fa83dc77d243525d6254849b12e9419600b86c90d964ce23dcc1d70f72514a827c5cf07e1411691981c523ad37e63bf922e84fb0a7413e4df38532098a63dc62704c12a3640d9273233d258e3c08c7a92b71ba419d459f8e461c842cf45818eee16024aacfd9223a3eda4a9c1d52a092546827906520ae113c83b44b983ae57ea1fdc3fb097246e24a4c1d923cd25061dc8359218d24de1ad836702b523ce07092a8834720f4406849b085e068c3d048e186ca5352464d5c910b522963358a8c8f1f1e3c44347f79ede3dcc2288f7e8f9f111c7b940238d2e008a3a3c52d0af118be3be868c8b6b074c24f866b1b89169e1df92dd256e4bda146c28d1c8d0fae254926487d302e4a2343e7885e445a1bbc7250ee61d1a143d2ef070504961438ea6818b1ba419b401787ce3e7400b85b4804f094c8b64023824a0ddc16e87f7231d005e22980270b4e005c89083e71f3a0fa4047802700460fac7da8dd3054e11447e940238046005c0628dd28b6b0fac7da43ed83ca173431787cf0401054e4a4908e804f009c1f3801707da16d44a881528a574284b57942e82a716d475383e9004e008c00b8153114a24dc47085b90a5602c4061808f119223cc4a0813f06b6258c2b992488b730c441878e788a570f9c1f58dcf07da14ac1db8df3079e498c2bd45b592aa0fa401183e7002e0fb44a9850912b616d4061810b0b7237e270cd045204d16e62dc85a707d60fb4367970f0af214ac9318b189bf30f9c1f5962520a516d62d385b507ce0fac32c894a9be70f9c1f58dec9633386458c495b87da0f9c4a9850907d6256cb55894ba54a252c83d84591be5256e2dc85a70d9e0fa4011801707d60fb4061810b2e1e255e2bc9263079d25562dc85a70da9254e0138017029525460a5850c929711442358df89267092c11643e987d20f9c49984269293381422990a8926716d449996df1fa524ce1f383eb12333e742288fb491bf1d8c3ae8716917717d4aed48a587ce0fb47e6483b8cda482a295c95b11be14ac452883b12a922964a981d30ee215cc499891907d60fb44a595650b0a216442d883722a621e4950929f12a2498c4a496e308b24cfa41dc93312320fa41f592e9117612bcad0452b926624641f483eb07da14ac1d9894924c620ec4a5895525d2229445d483b92a215cc4998919085e445c429883b2542126c4aa452b92aa24cc48c83e907d64ba445d852b1296229625895a08a5724cc48c92e9117619b43b7857307d60fb4299895124c6252494288a5268614acaf48956926724cc1f683eb2e2a498c4a888df12b60f14b02894b0a662552b8ac8df12b60f141e7895b2d5606c44aa56e7adce38fa95dc1d5257547f63ba80d5094619ac30891fca47f0cb4116514583ba220286cc7750c2243624a6c66b110120e691f8839228924fe05c96e28a570fa41f686dd0db624fc295894cae2709ac15557118f4e03ea99fc3b3267d581633e83e907d603b424a44e1a16a422427090be92bb06f42c8494187d20fb40ae815f12811f7e07687de92832504295895c9d770c4475d535d894a19447744ebfa1c64b2270cc3bf0f5d2c663d78b1926b90c0e81e8eef060641aa705ce0b062238fa705cebf1c320bec7054ebf85f20c4c75f55b584d65812aaad5550af943861d990e0aae711fc9e851bf890e55ca771c1912b69154e0e98553237d2d7e5af8ee317054b463c0871a8e6714dc3994ee3a5a2499a3e1c7c31dc55c3e0f0960c88fb1dc40ec847c96f30d5c1a28b78ae1b18d431b8768a90f152c2c75473a8e6521c2318df288fb036c338847ca72716849c948258ba620924cdc4a90936266a70ace791c2a0bfc71e570b9bf616f431d82ccae1353f4511814514d15c1e31a863b24495c163c58ffeadef4b24abc96f6a717168c9c55703a33a3ffab80cff92dff04dc87e503188a240c2b7bc827059529d653a96f706960d1463c4ef19db63bc42718e14adfb1314b7dc167235d58161e782b4ab731a7426a53b981ce56e276fd3b92c0a3b842e08ede904b00fc41256f9993e129c4e84825904a0fc2a4ed49d21815bde5348341150d30861a28c20ade74b244134caf878a331a62ec4c50a1929d662e8a7506ae32bab78c6030dce102ab77c25326995bb6374833cadd715f42bc96b18a6a1432982d3050af9335666a8578897716cc25d5045a06e117482256a981c60374220569fa8be0322b12d067088e4182850d625214151ce22d9472accf0ad405082acaccb0a64a115625888e5ac2850d0a108be37e2005c377001609a2adcc43909214f3ea2f9624a70f174c9c353478f024ae6373871aa52b038416751af8dce149a804c4a9268d0a4e1498ead051a37627fcc6f325713dae7b582fd1c693b8e7fc8ee2a00b09cc800c72f073d12ee1378dfc87ff01741f287870f0a12ec1ff4fffad5247327fdc4f52dd5032e2f280ca9feb110c7a793ce8a77190429d84429e9f38e4641843e814f029c241843e9b1314ecb0c462b845a468403482cc8b7f11ac7fa8465200211647ff862b1c7a11b480390ff083247bc28085bf0b4616942f391af2012106c20c8ffb07c211642f8900520163aec6c496670d22090c056966526f63d3a315c62b1ff73fecb7b462b8c565bc401a846508b25bcc27992952dde3d842f885c907c2024c090869120023ffc20d80ad1b12) (ReplayFast.packedGroup 6 0x5352783c4ab03ba47d2776c25522d93ade27e93568dd7148c96686eb05d51f363e683fc897f048425f438f871e0f3a0d1c55b0cd6068a749c76f0ca24b62746c7670ec21c520fcc1e503f13a162ba8591037e4b8a71fc14306ae057ca7883d49c3b159c9ae4d4780a204b427d81508c3317f40f785d70c2f1c2c87b96510c8616f22cac6190b2a185a44acfaf1a8d211637f84ef108a225200bc0172e15382e00b92ca8977005c25d4dfd802e5b2a6fdc0172d0d36f600b96909b2f005cb364bd7802e5a2a4acc0172cfd10ee00b843a929f005cb3c4193802e064a4a3c0172c91251600b926a9287005c5eb401d802e007249ec017289124ee00b945c8daf005c36b492f802e4c9a495c017267124a600b9132924f005c6fd4923802e48b248fc01724bd245e00b8dfc922b005c87448b5802e22d2331c0170cc5020e00b80828053005c01445bd802e16f23a1c3bf29aa49f43a541178ab619ac328876f0e4a068c45587428117005c04593cf022d244e0af94e092235b5c74c469583da07bc95941598d2a0562462d1810815230e46188c506b624aa461c34f0686230a487c1f303de5bb23b5c1d30ed523962d288e4921b1dbc958490b83b60f721f3c55b07cd18be336862e92130e847054907877e5b6216bc1df2d2d05860b082d691b31de446c48cf8142233a482c3d300291fee2dd87fa9203063492441a183be068247ec1db2bf523ee3bf960a84fb028413e48f58cea4ee2476c017056e06948e548b78ee622da3b5c7710ed5132e2dd84ca91cb16b4ab341a98abe06a246ec77125111aee0ec93d682b307ac0ac403f807e1aea46dceed2cf923661b2958e835f075c0d748cfab2e54f2463c365275123061219534917f07348aa48bd8ee247da444c4a729fd21a61b28eb68ff71bb48af47bf848636f239bc1cd21cd1c7e1d195d68b2f0d2c3fd445b8ef254821d7cc83299d0e0e2dd85a90e1e1b3a1bdc7ef233d0c7625480bb0caa452a15cd22322b20b0200ac015050207b40f882b88577116c82b42b9ad920a0a109c81707a900de1d18036813712b4b1d403786825b7200ac0150136243c01b83bf11a500de01b80150136243c18e82b90b7616a448086cf04263e5215cc33f03da07bc1b48905120222f40ae83b904264bdc0eb82b905763e5440982fd0e1e1edcaa3825e863b005404d890f0ee600dc0d281f303de4f6430588bd03ae0dec0628905121a0d2c33695fb1eda22247858f59101e1cdc18e886686f7026c48085bb03e607b42d4954c857707b474e421383e607b47f44015842623740128015125e231c0a595a8857307cc7ad421392b223741e2892e806f00dc10989591212251c15c83af125d0ae60f681f1055a23bc2db81ef2dbe365a109c1ed03e24a8415d80370b7607b42d485b703de16c4487890705721dcc7868e9d04660f5c40b880f0426075c45f42bb806e23ec47388ed2bbe02c43b981ed119e07443df42b991822422109c1a503e607bc0f88f0d1e7e3d6c10982bb05720dec482934303761b64aae42b3894e43ac2c2409b83da07c49504037806e23ec434894511ca0694109895903de3c341db893a806f00dc04d88dd0772236204dc1a5006e0acc43483830426445c1df83c5129e157c46d96b3222e0dd40f981ed0b5207bc0f88e931e3e3c2479c871f1e6618cc04d918f0b2e1f9470e87d323de4ef479748db877e24240f881ed27491c7e00b85bb0b5216dc2d89632870724f41df88da856723bc1df88ce806f0694159803704260e0c47342b383e607c41cc871f10d2445c0f6893d120a250c46d81d10abe0aca1c1d11711de23d4467877303a20e0a159d6d905664a0a01bc1ef0b5216dc01b86591e5900de0f781ed06ea445c0f981f107321c7c7838f1d1d0a4e9448488e71216234c1a4855f03a25b648e39281006e0bfc2e891751bed21a60f981ef03e20e641cb876328c50ace32480b105650df611a8d76847308e4746431b86f60df418d831d10d1235e06a832091830ea448348a583b6229245cc361244d06960f881ef034a0b249a080cd0cca4cc40f695bb2d665b1c145890d11a622e448780b9039e20e6254939e8b4f10bc41c41a59182069447e85b70b5219742d348c1834a57fa2d3c1ed03e20a2a1c1c1ed03e20ab41558649016235021bbd0791da60bfc7f741a586ee245c49488d7077e244496d8817101e1f1c40185a7123e445c48a83cf0706069409d83011c7d169e48b81870abe169c46041a5922e0efc0e88185034a02c4aef4377924e24a435689170b7607cc2d481ef12221b3c36a83b9256e248c3c088d725b6203c408880310f20ddc48f91170aea24542c8838305aa06fcb76891286ef157c1bb52b78d5a4adc46b52db922e4bdc46052b7922e24a448883b9255315ac96d52a5894a15a490f52a1ad660ab271fc1f303da38fc76c5117832a445a3a6c6e906d51d2e3a6874f0e954a7e0e990e6a4cb5bcca44524985be0e7a91cc67d2af103de0ea923901ed48be27f91d0a43717cc2e382370c29482e2e985c51d55479e64484ab1395475e3728608a38f1dcc9f583d68893561c2248fb7088e3e7a8dcc56b227515967f48f9480bf17d402f45598ab215c42b28d28833f067c8e3511d876631f288bc1f303e21cc41cf50c78afa150a854d0a907720edc59a50a9991e0efc57d50a182ea))))) (q (q (q (ReplayFast.packedGroup 6 0x5cd674e8f91048635dab99cea71afe3f44b98c7bf1f591bd62fc86f4944f28645135449a892388ab97cfd3051e3a9ab96c3b507820f0c594572babea056a149c2931d3a372c1488f9282df1b9c0b74f69807a38226abc5cd1aad16fe6e385bf1ed15c76376833898435c7464f4c0b8dda0cf2527cc0b149e0d7c6104a4f949e2962ae6d72b04b5548ea918578ab931cbc3958f32a4a70214929515d8bb64572380c7750e01174e2e785d32b9a3c1298bc39f0e56572294bc5d72ca21b3a708c0a30929281e2ed92968f8738443e19317140d5cae2fe8e0eacaf5944b2b850ca14f113c85357298bb64632b93c2c504b51c5e3b387610e2d37f6395872f1bf95bfeb7f9108929f191c4a7572598ce149a44cc72b073d1b1e3638898ae3f1d8cb8f5723928e1c4ab90c5dd0cc1293e1a38a4eae3f191c376571d954a04fc59e571b825e50f2a61c73129855c662f287188cb717749c5865aae2f55d40645715a39e08bab85d65723495b9eb73943cade759448c556eda18e097ab73c33106520982b71c76307160cf2b6ed3a511215b668d4938105d55b5e87e840aad97043408281c8ad9312ccb4753d792024f5ab57c6ed0ed10f361e682e1226901a616582cd00d208b2b55c75d073d5a5e743871cad232b0c5c68a3d177a55845db422da35208b2375d12b0dd513a62748e58ad1739642769092995b31dc6568a84aa1f1d8ca8796878c6e1cac2de52a3a5461bbc2de4e15922238524e1c9c712da0d2c4e15683880a18221c6c38d079927de6388c8f1dda32222a8c9f70a9a15444ff567f83b225cab3cd251073e572639785bcab4b27ac24f89f8a8f757246d34e67809651ea6dbc131234936cead28e669b6336c46db84511b651bb637886ed0b7959b60c98546ac671294b195649856e069433d86771bf6525ab1ac6410ed158ce25389f0ac5706cc38c5101a2024232b12c7070e1a1da2b05c63b0b79581e25289ceac0b04c428755ebab1e366a052c0a501dd577eaf590168cc35c3433055db84a60954215505987c20f8c82c55d7904e252a9e9c5e127a548fe302923eab9305d473b55bba5360cc4b8685bcab2f473421350c7a6de109a2bbd0c70aed563e0ba8e50ab0f072448a8e0eaacf1dfc0d747158ec61d7438a5565849e46ea8f3d1e71915557664184b4aa9b175438891ba85cb0b942de545da8ba41aaaa3c495096954f6b2885bcaa6b004ca1e5521864a4dba9ccc05b0be64e627b5c12b005124467b5891095eb178c27c8af4828b5484a9a896d028a2592a9ac14102862622a90c977139604fc4c7550586123a92605c15b1816293286dceaf21b63f82a81c1930a8953fe1398646a9f725642a054f186120c3477c54e1825e05baa67c5ab04fd1ec67c68dd31faa3f4c3d88fca9ed70c547b554bb82720e741745313a6263dfaa4cd32b26f9518e33185249f570f841f28faaa73b37ec9ce473b8e763f52a2ec3151c9d512618a9072a87b4a6c175542f92b2151a9f6c39504fd4fae75393e99c5a0bf47b153d994ee48dc8b353d7832200a27f3c2fd06123f9a9e7c191277b063401453b98baa4d9299bc58f0b1a06fc99b514da29a3a547dd84471f4544de0b28138a26b0f4c1cc4eb3a96e44dc89a4e0dadce3acc706526d80fa07541b0926d11f9476e0a183570efe0edca81427784ee064494382cca1e3177c00b4e7d8ebe1642354c1370d524f02738c5c321e139be140910a9cc3173c8ed47b3860250f20a4c4ed02921ecc8274043808620a272cce6f1cc239c42738e589cc3136c26e8e609cdf39bc73e53ad862a581a9d4ceaf1fbe090c6c353a5888210fc320854492530434494531d89fa4eb2891d31d2245470e0e883a72d06470a9cfd65729314e764a387168d87170c36193e90c29343e032825124852d165a28d0ea6bb1f5443893968aa7061c2a95357884617ec31453538b4a18a28e9c5cf23a52df62e78b7ca67f1a4c18c943d0d8e4e7299cc2992846168c8c3529f8532462292cd259253d34f61278d3ca64f1c3c1b9530b84aa0dca977c26104194b1600792c492df25bc1a08972a5b7010ca0b52d98fca37da8e9c30123a51f5e018823f0fad4b2e2ed824b22d924ce2fe8932a56f17ec20552b384e60f3a656c34519594106021814a940b00ec82049f793ee158c50252b18946340a950c15f12914a260ef8e8ea4fb159c89d526b83ae165c985815d0422182ca7d886894f7153cb234a1994f628641d48a1aa4bf126cb15512d802244b2030c04100c12d162bf8b44a4930d6435c88b78ca222da916c7730ae602e40d74eed8ace53ca362c5db1dd9002e34985c90e7a18c4362888b0fca1fd400552278bce4a5a911c86f278947ee27d94108dd71bac0b38524a3ef175c3879436a3eb159c2ad8c96a39711b47d151c7894e45d62b3921ea2bf1dbc3289008a2b343d443893c7062e4d4a8aacdb91b8e0bfc6ed514b8efa0c828a3c1dd01f944ce27f842aa1d719447444f098abe3c22874c0152b765b1c1e950e78f024cd249fc1cf0ae624fa1f4c56907d1415e40b88612c693ce636d835f297507e608f81f880df175c36a406b80de01aa799c6210c3616f2797c0b9228d1d163b786b906b21d1493e93ec9e5b159cb23427b815a191413d4f1f85da3ac276cc66b0caa3a3a759ced906023aca78ec0eb00513c260c391fb10a2) (ReplayFast.packedGroup 6 0x5bdc9be485790ae1da2bd2c4ad087d5e8eabc8441087e1cb4b12514b81a6452a75fcebf25e946968d28fccad7f1dd41f554818af6459c2864bdbaaf214ec3b44b4b97b62d2a937d48124de5afabd0c0d9298a0d8479d574da5ea209a5edd74d17b60d3c521537d9c725a249be53538b5a4d4aa9ac4db216d131e26394fa96f72deca9a8cab069e2a0a3efc7df096900e66e48f811ede00e47ac579f96222cd41d48b1ca56312ac9585797af2e3e824c9cb2d1326128459e579d89ae141abcdc93d09250b3e49382cea5cb4b9436b5799990652c2bcbcf0f046e3a7a7cccf991c4a3a7c7a094311f491f3e7ba87cf1edd5e56032934901c222babc9c6ed12895e46458863b055558de2d99636a35b004c8d6578f8a2214342ba84d6af1b52c430383aeaf173e34b96cfd5062638b2b72c7072e1a37eaaa6cf731b92114c7b746338c661f32878d33121e124a60828928a67f0c3499f47d786161f5a76cc49b1db1002e17d800aa0cb4cc48324017a662005aa53c1d72dc91ed60e687b4a6831954a534ed5ae5a3b520a4c03d02913a4e31b96de9c17156c749492ba682382a25dc5a3097523962d988e4922f4cc449546a7a662245a1c5c6a70715399e14c8e66a7a7093caa6427785364f4a072c0e504ed4876251921ca6634cc487444d58a6a13cc2d18443003e169426a459d811a021c04790e9005108560f3821487ff16741ff56e58cda5b92a7cc3bd29f106260f48188a83b075ca0e47b582be1ed2904c77524115c2626c97088b071dd42c148ad8eda22b29b8c63526e1250e0f98942af1338847b78e9b275a3e02502c5f3140911366e98fc1089a3ed268fcd1f0ada2cfab97d2fd1a3e2cba9d1c36713cd0a367b68e9b1b923dbc710830f051940eeb978f8c9ad301049d1809096b335a45ac5031a0761174818503ba06a111c81d42e5831a0b92bc3cf8d1fa63d8c7ea800b1e8d5e169489166af07389474f82fd1eb95e067ce8e2d1d4e4eb47ea577f9f4a3a7c18a8e24aee73f4c7ce846b1ba54146835905109da393abacc69f2eb14b760c292dcaee35dc4bb983b9077e2c0275ec31105f63af2bbed779150a31dc1ad8b86aef70d541ad8a8aaef35de41ab8355146d5de6533836116e15c7619c953f12295b16b8e81ef0669485e2a4854709e615f2843c785103a0fc2274c4df09d2421a6ecd6c51bb2485c6e856c5aef25b147cd577988ca117c7d157778a160fdabbac2af070e0ad2bb9cc77078a2c8abb8cb3f19f60edc651576f99d20f1458e531ba63615f2bb6cfad1d4e3f44a6d8d7eaed70bdc8054945aa7e2512bb4cfcf1ba6115c7da57678a9213cca17576586be339abb1c35906ae2a62813c2972af532b67638825204d316e138839e94e732b462d8a67068229ca62dc34b06ae316a819c45120650b9600a82e507395d860d78b7096f72dec51a553586c20d245385473831a5b2aa0fc69f2c9923bea9a912091d723a4475834111dd49fe00f8191283d08ee786823b1f2142267ba8f6f08be372268fc56f0ae6347a830c18d123d41760e8877324fd3ff6830907108a2414a7f6cffd1ca23b4417e8fec9b3741bc7688d9b0f7e4172664cd1f19920ea46714e01a8e63804857845f21111bee3b686b90df544765b88bb7078a2af2172c27305ca0e6a657d11d18c527de4fb90a918e11c7e38f8caeaebb5d746ce50bb9632472284dc6f50ed13bce33185269b4b42ec779909b29b63692b45c29923225932b02c193005215e4b0251f98ace47e28e0c1c9015209fa849d0932d16470472c575f96322dfabaed0751da64a4c82f55158ace15a459451f98ee247e4a8a48c98ee223242c24deba92a37aaa89c3652a25041e087810703914a8e9518768ae8f019453590ccaa572f64ba38bc8922304ec4884ed59daa54ac5f7476b87661daabadc1d722f70ee48bd42e7ab6e0b9a1bece9d06fa3c32bacc69d02710e2e1c582e8aeaf02ac21f549b97a6056ca4d8a3eaeab5bac28857538ace2fbaa2ac38b28a95d468698f6d29e2388aba7c3d31ed95d361b0834914815d2e1b88f78ae93100c5eb5747877e2b1aba2c3611bf14fe61fc932ca037159c5254ed587720edc56e4d9fa7f20f6a6a5d01b1a963b5411f8d9e9a9709041228d4aa037406c76082431b19253e3b1894e9ad335a45f68361149135a61b1836714852d2e5a68a2906962d2a119c23f046635a29d9d1a904510fb63b993b287c70f8c1f64e3f83ae38fa721c5c31c855d0e170836aae833b4c6ce824320e95cfe0e180af12295cf6b968af7077a2c1a49bc567126d59ee1ce818d287a0e62824c91500520724099833c9d930c9c0e44d95832659ea478c69511e12e166ca904904863b223a6c74d0e252dee5c2834b16f55a0e288931b8a1a14e42bc5123a2464c6a49bc57315790d7649b968306aa0d745445683ae7a056a377c6ef2d055cf61b3836314bd21a60af8868ab273dbc7b9844f1ef53d5e7ab8db8a733564c74f41ff83fe3a7a85cd1691af101ee2f9807b278d0ae600181310a19036e06d82b89c8708f49cc4d4f9c86353a16dd0b905b5434633189150de93ca602e805b1e51017e1f0805e9bd337a422c90d0872b05b437981c9072a1da2b9dca2d14660d6451d54a182b62da45b894a114595ce66d390c11dee1efc84e57379f2235dc11e8f0c9e7b3cf47bf82891ed9)) (q (ReplayFast.packedGroup 6 0x41240f98ff9004a16ec2d486d511e1009600a80252fa6445c1e74ef59b6600e40858ef49ebf197c8a64ef58cbe5b0275fc6831fb123c62dd88f11b6e3f322d7c2812f010cae7c48fc91ebe3d140058fc6811700e402080650122042408181ef0116247c16d810b0656435c9a4979521c64bd415088271d7d0cae1b580650072010404881ef0116247c16d8109020604c4adb8003017e042c1959137258606347fa8f7321e210841068065248e16bc9c98ef4a1e343c416682a12b2143c62109649292e178c9a84f73ae0a52c275fc03902165642045c2db00ca00e402080910216022c210865f28da5642045c1030212042c032804121c652c475f832b02ca52f40454ebfa96207bcaba81c90052063409a970287c756dc96a42db807236cc08182db08361044020837307c63afcb5a80bf128a1d7c3b3920d09265ec41068f169d7f197c0648697814656421f1c373007236cc0818109010a0b6c20d81ef23b20a0448f8003026256dc878835126925e548d58e211eee3d6475f82990542209c2f586971d3648547bf8f7300760f8a878c0391b66042408181ef010a247cadb80bf05b6106c02087fb122a5c7496186f11fea491c8789590a3b300e46d982db083651b4ac885df2e0e1972849c7672e3d111e2d091d885b70d74ba58447062e00e46d9810b010a0424081804306e60d747be8f6f1c42171401e9093002a3db448f81312b6e40fc7bb8f5907e20be416d509385523862250ca0d1a5e128468a50259c463e5472cc3011eb5375ea8f8e089b6700e40208db1a6da0242223c3731a3200e4085835d1eea010422392191ee5111e2238f6e9b2b1a0c7bf4d1d83b6243268ccd6900712eb638c97ce89d3424c72c84eb09d12e863c086d096f31e048124a6f86e60dac3c08a318dd21c4a21dc43b146d28be517834114651f065b397c716e106a65b88a3717662edc55e8bad0ede07340d4443b8876283a22fd7c11bf510ee5168a310f8228f21b7c35b16f10a366d88db308b211ac72b410f844a475a055d5b5055d00e6537801f208202ac537912d08be12cc20a841f0836125c03a80390876043c6c1871906de1bac146443b807202ac537912d08be12cc20a841f0836125c03a92cd021e0a366c195f50e32347468c8d211532056c5d0877b02be5ef48f240398156117c537912d095e107c20d84d92fca00e4bf0934d0876252c413828c8877117c537912d0836107c05580392fc25f949a68d950d964d94bf18dd72f5100e622f8a6f225a12bc20a841b0042004401c8d950d965a5421d84f51b9e4f748644039afca29bc00f845f082a545c17584d90156107c20d95f50e320d7401c57e58156117c537912d082a107c20d80dd003e4b34bf08d950d961b2437497731162197c9c99365002e3b8cb6757e3ae0e22c2bf0c01f2bea1c64286851102b653c49f192210b4a135c29a894a815729bc055801f20813b269ee95f89b2b4e44bb940ab88be106c05583730e1a0dac374977312275c34458410fae765dca083d635087902ae22f841b01564f8cbb940ab88be29bc20f836b0032106c6c18415259a0cfc89684b3021e03740108011092e01d405581070a2227dc8648dcf1c2a18e46ca8ec8820f0dac19f931b2dd607241938e15122502ae195810701564c6c6e757df86223a9abeed3651b9d5f6e5b48df916e129be53796e98836117aa33d4670b665ba201cd7bf00715f665e48a3f06c22d22489cdd712254ffe2868511099214d49ff57a9af5255349ed830916c929bebb9845f14de12bc9e895f8afaf56dcad154f1a9e23a6c71083151f015f5629c84d6afa715e4a1d4443ac6a110a1b7c36f2bea056c5d097bd2f7f38847c083011eb1472eb1b978ea19343246e691cb1f3d0a3615783d305162d2c1465797af7e3a9a8d6c35b06aa290a788c28b070e0a4a537cf1108be106cbb9434386b60d541a18a6e9e23117c20d93e31e2218e48d688b10cbe0a0482097809eaf3a744128f829e23117c20d95f89baf3d5cbcb8dd72f52114c78846418c7a19048b896ba88bf117c7e057d1894a29d2b8cc69f0da93fee0229718888b3fec29a84f5003e5a4c2225719a3aa5c6491057cf86ba3de222fc44d08be5a74bd956b1ad62144222fcdd308be3e72be6c535235d5f2eaa89650ac6b18f4b1a498f9662263c2558b2eaaf3265c5b984ab16e1215eabc8856af93011c0d957c796ee1dac559565facbe12a424d89c8acbf274424e8c80933b267425384a5133d53c6a788e09299b0c2c71a54b3a99a597cb034b6fa96628a2489cb6f16e228b44898b68af8b327c24c8c80aa0b541471557bbaf763aaab9dd6931161558e7cd8ea51f924eb4715435d86ba5ceca89956317155f0e19d96b4845b4f34116521b84d60f3a88dcfc11f6a3c547e88ea71f5a11dc88d921a9e2308dc78845b595662dac5b985b516e15e86bd087cea893512474e43c7878e0eec63e55e78256579aa91d5230a195f06321863f2c495b067e096c11fa55efe7f38e2caf7b0d541ad8a8293d712ac4f541a9827e06a2bddce31062a3f7abdcc63b11615ede374970cadcb1c34b7257b59fa63ed422c8dd2af673f047e984651ba55d36ba6827aaf633cec7e057078b565c1c9234dd19ba23ecc22b8fc2af5f1d5c94157adae1a1962bd5cf9d1ba611a47e757a99b723a7c2298ea2af4f) (q (ReplayFast.packedGroup 6 0x35da838d75f20d1419eb8592629d8f4a747634f53a8a24a0a54cca9915060d64531496f92de270a1b1c3631ea541762ed9186a06b0bac00d80ef2b6d40ce508834b1591300e5f78df91805367e3b98d9ea05b0d0c7bc4e11813a38426b3c2312366359a056c0ad2f4d225644a9404932b2654aee898a9bc7071cb9f4cf9a05a33e46f18a8499f30d7c1ab8cf89b2b3654819846908d6412a819cde708ce3792818d4e129cd40b60ad8c7706ca299a6f1c359154d113e2278de308ce40ca227d02d2096113c81a4eb58a1a147c75a5021ad62459a6f1d02908aa40826efd57501853656816902908da377a1d3cde322b60e9a1b1c36306c24e8a1b1c97306c625fa02fc6910242017a13ac27501852d9644c829d073529fe13985bc923324647e94275814609d43234a278096475250cd4c30af10d0e1a18b64874f40c481695f720450d2650c8a2715160e9c53f41978036065a065cd950cbe032a145cffb1459032e14583492f9e1c643c0871b0196448c5bc905d16ca4c4a065d183019610ac213800f1adf12b4b784b6586de2d92145c15520ce0d241458d6f095a1064aeb4d6fa0ce0a2c6ec840f2e9a35ba833d7cf06924176af480c6a09317641fb4ba78a1a5e3ca80939e974b56dc1754abb904a40422a9cba71576154c5d2461783e2185a823c4132a8d154e3bd85529b67434c6b48db31f293fee7bc90a11c593fd67528d7d047e3dd27e2d1991ee908ce1198d669ee717648dd4f5f8dda0cea16cc11f05b13d4e4b394cb13413b1e94785bc9d6b1434288851d2aa93a1e9c38d448c5717f431541978032065c8664e0d8dda0cda6c9d54b23412d5e7998b558c7e190c87b4b53a59a3ad25a8cf7308512d3ea588422969301f40ea91fc94bb10b42384a2f86224052514c30b1d4d23761fa80288f1f19547bf434986925f3a330d44301aa480a1a7c4af2c710d266ca834f0e321ab41a4866116e228b45b98b6916ee194c1de88dc8cc33de41a787190692198451486ad06ae2e245c6865307862372330d779170d0d3e1a4834f0cc22dc45b98b6916ee0ef425292308cc33de41a7862106920dbc374878f0e16198452e835717124b7c5c6478f86923de41a781550f1d0dbe1b78a2e8f1f1e3c52eca37145328cc51e85671d0d1e3e1ab8b89171a194c3c748e785e20c2c805478f8cbe55b21e8c78f0d110d3e5b7834916aa28a45ab861b0c4205546c98ec7069e2d343568b551692239c5ad950b07724d145a89017239252945a986c90a962d3c1e88bd6869f2d248238b4d062a1744188877b05ae507402c9124869338340aa823984723de21a1c343069e297c1a48a5c869f0d841a78c54847335fc11f8ea6846708cc11c4f17927a3c4e25791809c1b383438c4ef5a19a490a772d24300365b3a75ad0e31dca58ba743c3b5236d39ae87e90e30a4614943028ee49c1b08248914227ad4e089ca58822902d63ad26a9c2f51d3108e611c8d52826704cc1ce4db386163a726d8d5b705d936567bc8b6fafb246b45b74d69a1a63db268cc2eb22565bea662c4a92c0d06a688e81a8962f24f424644c9aebe330c58b8611099233141d98d009a2342a4bb78c7093d727acbcf8ce9076632fa686c3bf20b92c5ebaf8cc30c222c5a664d07120de1a0c8334b4b862239aa502d45d1d9d27d62548d0c93d75e7c1df83a7199d2536b8696de894312844a68a09094634424a6c49f095627d234accc90d2a50ca49ac49b1a0524260c99756920b129424d8c7e91e3127c4a648eb8cda19ac57248e9a15a3d4c8518023200516c62d485b091875504193838903911a5624f89ea8b6331c46328c8f19122bec58c87270ad641722d4c9091c19132658b8b2685b719f4ad340859162010e3c1970c807336547be40258a225f542864021807202148748043010a009401c841f0042005415482db083a5ae40f981ef0b6213248a480c51c32230c47544c983da16dc2d484c9229902160128039082e008416d8db30206021420f841d0d2a1c2c38288e911625b02474d70d2c6a453234ac5d72d764d4c9c8979b08824532085ccd50a11042645882ac8117129458940858072010404281091b61021601c802105b60104045810b000602149b68028821700e4012804123aa042a16dc0bf22590ae60c985488217009420e85af00410216042891e8043009401c841d0082457408582b905b607c40f78021029a16a4385870f0e0a2514b908f79024a2d2a2d4c1f31b06385449a42db80720b6c01c8d19010a009420f810b057210747438d972c1a15f422442b980720b6c4828039004a107c20e810b05721c1438586210c3637ecb1a84170d92022cbcd870f2c1a5e847e042b980720104afe80391a32040c0428025083e107415c8d971ebd0b6e0848d68821700e4012841f2d76481c20e80410192028c8a6408b838a040c030402585b636ccaf480390216022c37b8025082216a4a5e967d041a3c5c79d8fc51e263dd40218ea51c56541450245a9807236cc021802508220b6c6d9803902060424042810b01160104106836b0dd216a405f904903e61a549f588e88b53083437b946d223500966d98039004a010e08181090085009601282db01161bdc7fd8e2d1e2a3f447538f7906122812012c0391b66040c084804305b60dac3748db32bd200e40818109010a022c0208ef5017e) (ReplayFast.packedGroup 6 0x9dc15280850136097c537409b810a29bc92c8277053e0aa404284270f5e548404d83cf29863b2213bced1072a09dc153825f258509de961839504be09dc2f0808508563e3432c863726ca58dc9c9871f1b9e1f7417293cb2545414e2888507025a465a1caced1010a0e545374e9189b2053c5824395872a091c21582ab050246acbc04395810a414c150863b0856109c3d791cf09664da4256936f1d2202946e7816d0b12162c1ca91c0a0a74a74768d6b31631391e7688e4720a54b7e0f08e4aa53b4a74961ca6f01094a8e2c497aca53b5acc58c9259810a08641b687810e261b9c3d7c7af08551a3e3478592a1cb209c87244db9f96136c7ce42f78aca0bdc74c82fb1d5d0216042842aa433097c1b4936e810b021490c9369084d491e74f8fa1048635e290cc085054257e2901cf9d23e3209475348c3864a4e0a042c085054e0aa44618015050210ac58c91ab23e21c7c94885790a2213a28f8cd5d195d46fe082810d2c0a5b2a657cf831c463e542768f569187230c0424b19ac6e4e4c58c973a91874e4c15480150856109c8e791ab237e4e8425a8c8308023e34a58822f0e3e0da49488caf2fa6230a8dfc4af021a041448f91cd02625becad651ab8e3a4666ae3812702525b2a7c2ce9d1f2235dc7c2915da22601749b9512d865a0db282cc48f091a03ac8f943afaf1a0eba794c04f258127beb1989ee875f1a9c2d683ae89d3344438f912d09d1054e9ed831302a518ce82c8f951f2235dc79f8f5b1e1a3e147c385c31e5207a434985f30c6537366dc88251b991bb63768a9296bf086412f4a93a7ca465c093833c943f08bc1b4822a92271c7c6f648c39b0634447c64085810a1784452d3652bf122669c5855398160db2243c25f06d2383a1c4ca9313022a2c4528aac821f10ac2438426810b02140a7973b021d06a612f8372821f15f46c1972f1f9d02160d4810f05565acc0428369079e4e4cb72968323e102160d4810f04be0aac1b68325065a0f3ca6180852a4906a608781a905565acc1e792c506d2097c1c4838fa72608ba1c4c36904be592410e82cd2dca0714b08839f2c6e437a0d4c10f04be0db47f295d1065a086415583cf298606a4a3c8115113246142bc8507025a052c8d58011259a55cc2bc8dce83531e0c0f1842b22ba0e3c0e483892331043e15581a9021e0dcc1b586e924320a041e7855329465b8c8ae870d2f01154e087837303c610ac2138553090e12d22a9c2ab0dd2230c3ae89132c21043e1b9836b064a0aacb59810e83530aacb59837306d6480c6ae81a9022a1ba4a51833d258a505c0088427095e4e4cab9840b2aaa373a0d4c37324325acc1b586e90276078c0d481c7067a505c1c4c42b237e109a0d4c36b0dd20f3c1c48a2107420cfc0e488c302da1d74b0887312a1e1ab42158427080606a424b83f911f6154c5af92a1143d0e260e1838906794866b2482ca821f0f3c08794b1084d480e9f392c5079e043c9c9822a821f5924166810f038a47628f8c50d2c2247c28aed15d08554766b08839ea35b592447682cc9d533aa47eb82431b0146aeb1b80850af25e720a8d35902a22454095833ca33312d421384872323078c414515da2ba109a65ece4b2ab932be8c8918487270c9c19483930ed12c66b72918491d719ac3368cbd11d60efc61e47af895a565a38fccaf0f5e2c6438f5183aa9231e2087d6e506d6181c0874b5f8b0a44ec5af4caf963232bc3d749f59ff245242d44007800e44ac28449f181ce12524f7c9f513de126c4f8408b8116330a78eca09095234ba073c0e71e394576b868e910ed14526962840aa10320948405145af0a29da695cdf91a553ebe9e38faf111d34ae64f8d2b18253af63b08608931b127c4c647338cda48f2380cebd21f91a9635287328d0f1dd43438700a11f4d941a6508595122abc1df8a24a01f14dc163439383920e4c6d84d8b922a0cf235ac6b509710bde17b83111b16090c807495d87320e5c3ae895ca0fb006c9e4484d909a4cb27a8d741199f3b4c41290548adf3fdc7a89085004641f2273c56f0ada2b0a270c4e709c1321e2a78c868747588467483a3199d3bbe644856915f5139e84784e71ddd423ea9a908ea15b1d7c856512da522570c89645618ac215bc580512d87320e5c35294dc9a5719b47444d278c221a22685c4ab1a5533462ab8cd11406342c4528d2699a30ea42ab8cd0a23b12946fc45558ac2155464b4ebd9d7a570a88dcc9f13a22c0c653925918d13af69488a7686ef3af41bb453faaf22dcc5b8899716ba19b48a24135826a14fa878c0b901f5434e3358838a15342a417495512cb942a61ce967b038a55445d2500dac6e42a42bd48bb9f5e22ea77fd3712dbd244e38389129d7b3af477f82f720193be62b28ef91d770bec75d4ef9a0160bdc77c4b2b932626442518b2aa15b1d8c3b392a2a1534a441764eef89ba420a5a5cc0f15f6322c64483e9139528165a58a0487672c0c65383b318d1384ea4b943d0b51331666296f896972d2c77783131c25428e0ad8a6106ca31ba850cc0d186a0d7c5284efb847e091477d434d92b215221a3c347069a0d641a08cb8868f0d34655834719cd3fce55a80b9133110de21b86ec9cab4e8469a434d82b631c41a68c569c6f395418682f51c6d395672a82f31fe529fe94e8a7f1d8d03d66e58f8901ea)))) (q (q (ReplayFast.packedGroup 6 0x103424b8281067e12d499a819708ea320c0e281c1038e0b947c28139090e2c4ca10913b1aba2dfa5cac01d0bbe011c32c863b0c6e572cb4e90e905020aac10694291d2e32f41b484bb0f02162c25690a900cd29f653e8f8893373f044ce960d038212444cd8b95093a267a65ec05319aa065a074c659272658dc25d80e9002d2cd67168fd509d63f3a587c41b054e106412f4a7d9c563f247e1873f09d62cd2500c78b296241624f9c0e7127a124239fcfc90e7e3f0a0fcc3e100ba07e2416c4b71e11011e1b9804704aa093c118801d004e0a0420784192d3a27cc1548fc11c5a3eb478a8ea72f163ed499e8477905a11da4f9c01d008e1064b4e844c93db27b4254849d1a2527b6505849b13e51c9e39384a9093a3422393ca01093627b21c4c38912ea29f45118573150e1c9c7a943958aba15cc67a404786e600740138cbd06da011c153829b054a094cb4e8395062e1034bc58e2d1f6a374c7c68faf033a2c3c217929115fd494686a802891271b6c0af88930a351236bc58f60808f0db465e8027003a177c12f804708361044043969d2b961964b1b848d0c6e18ec92883292e1a4e8c154844c9d03386c18a8e80a7470aac06193a121aa0bb2928d0e91c2a49449b9c3cf0e3e597c7c44f61998a3f02361c6c30d221a4c7b05337a68a13cc99b53458a4614943af94d6a4b33f547168ea7276a3d8a928d3d720093a4e2ad8b20997b091c1268231004e0db418b83251afe3f547168ea71ec62d4601793b48087010c32c49f19e2a3f449e38d7e858f39cc85f84e52169065e874840d13e212d2013c01d004e0144a009259032e106438887092ce6078c1b5814b282e049c094833d1d260b1a0cbd259004e008400e925109f60144a0096112d3a1504537836b0296505c0f186e9024e0cf4028814b0252505cb4e85df0cb24e4cae38b510c76401465e8196a4b3009c1b95251a8220072501d251079d009e00e8051004e1b14501829f2dbe47c6a0b925894075b7c31d91ca872b51644ca8f8c80cf0e5403349f98436280a36bc21b0dad15462a889f8804f009c154801d28025a74bb44027803a177c32c863b23e2009c8e551f1803a177c32c863b23e25004b4e825f054e5da222bcf8f08ae3e1a011c2fb00453ebe6bf8fd11e2a3ebc7d65335881a551a961c9ef1f814a7636b822ea4b3052c1e78129200147c612391cbab8e0aaa033cf471f1a3ed47b180231f95007600e8067237f09640104f1da1d258dc9b28b1713dd34a600993c10b5a4f2216dd2c905b5019e00e802100ce0074694963727262b7c87482531e3a16ba8c8c7f91f371c7c7c64f1dadca4ec2506cf1d094a129c5064e9181ce124a694c01d1d2258dc8c280670b5d2e9e28884ad0b12162c2ba8ba689c7136490144839f4220947554067803a2b7cae3801d00420234033842115be57e4241941927a1120e04684ad09064642245cfbf09c63e6a033c01d15be019a0c9c1930699019e00e8021049a122c31a88b1292e019ca468d290b3b02342ce90e584da3b2216dd0e52471019e24586351162007401082530bfe019c14082db253a57e4ae397808917122c56f801ca2374d648ee8ef29d231784a05448b8916273e8748b1889170074010825305025e04b1b848b003a00841b48e9100ce0a0486f814f139e59cc3c0857520821c4c00f96f12d9a439a4e7c4d90042094c11889cf23e24e62245d391091542068408eea8917007401082530b5e3a4488d836d003a0084046824d272646fcae3939306da3a44700852b09ee43f49df848b232146fe96d90411ff2007c0b29259277e56bc2ba875f2d9a4cd288dc01d0042094c0a785ae9d23105400e44d789ae2c0a745cd111bd9391e0738d97091d34ae87493a11b2d2b7e04780208ed7093401044d795be2bdc50a94a715e5065e0cb822a810b141c92c84d6803b00743b5808505523c9a042c76b003a00540f080850baa483caf484b327264d94ae593d32d8602248c0811924a6108c497840b1a535c041b649f589ea1b323b5c085269202149a292c305520a843b595c70a2213a47c6476b810a0074b6196df0c6e4b0c9d085d52b964d9415482a104aa08c414095c71b0627d4ab1876b1f3927d66c184130b123e34688871f23964b34b3d476b8502209474545b19d5e3c6c11a8d86803b021477f80850baa4b0c3b593652c6e0aa400a8f172dbe4e4c06080bf05420a9c1408649067e093c313878306da4e2cb8683290fba1c7c00e84231d2227d4723401d8e3e005448a8105082646ac00e8e91237e16c24e7ccc5275d1dae9618085268a0dcc127836d0f062884154801505420a9c3058649067e5b7c4a695c7163212ec19485a90fba09dc0ad8cc50ed634ac88d9515240927162ae8d288ed7273c4ea89890ed627129b4c14f1b054d46ae4839aa6931c3c9c853458e221c244a652c3810a1754452529d891219fa92cd5bd0a2147f62e888a6a383490c00791d4858f3a841638ef49697360c5a549c9931227544e894c1139141ce4ce89ef2f323572777c07d23f9396672c90731cf20be480545618ac23bba764c8ed0591280e16286d693f3280c4fc4a0983a6161a501ca090aae280a609c66d1825396676483131cb13b2671e82fb1ca10e56b148f8c84ef056c6098b01193e5afc4e74085ad662c64042409b9f5a3f449498d7e810b) (ReplayFast.packedGroup 6 0xc0c5178ec481df3164077835c84ef4d5c21540f595763b02077c3eb002e115c3808203054e081407a81e321d2005c13b8453258a505c8cb882925aa007c09380ef1962092cb62810f0c7247bcbb4470187d6005c6d946c3ad0e0e721f5d0e9002e09dc22986491ef20facae044539822326cb21927b0ec61d9c31d86252d5d09de07a80170c92114c153829b04061b0c13b84570c9209dc62f9417197909de62f8cc504ee135c6e48569017244ec4e346c3990612d44f78c5f1ee9114e62f80f508a6136400b82811ad208c40ad8cc51d363dd44128f6f083257d222bcb951391114e07a801718be053c229829b2362115c64189c91695115e25a89ef1ee9114e0a78c5f002e0a04229808d23a25e22229c14f18be03d400b826304b6189430f84530542115c1fb840f0832003c7e2822f028a4bd44f78e4488af053c140978888a70a04155936d18d608bc64184b513de1b0a168c0b915c503d600b963708a603d4b61835d08ae23742f082a7053608349f195cb0856271416896a7174d0b4621584ad084e4e4cae582d10e02101c771956888af03d422988dd27c6115a46ec0f508a65b0c00b8cf488af5b0c00b83512bea3db47fd908481eb114c00b9637272643a422b8205054e0a6c10186592b964d9431b8e351bc63a4c46e80f5196256c4a6c875f1a8a360c72990531d15351620d8593037a4a3c38f95df2f16056a07ac01708a6115c14d82050cb258dc15395cb26ca4e4c31b8e35040643a46f18e9311ba098410f80f51c2646c428581371a8923763ee871f2bbe056c71b931881eb4e4c22b82052c6e005c229829b0cb218dc71a82a72b964d9410190e91bc63a4c130821f1dc60cc4add92a311ba03d2771c42b1aba1bcc9514e939936095c12594d906761d7c7498419174e360c7454e938b2606f494780f58e3e03d4ae08f6c9ca752046c185751d1538d61028c5f1bba1f7468a4d4594ee35140144e139aba14443804dd78ebe576222bc01708a6115c67a48dd85be435446e900c99eb5d44b95445788ae005c22986492dbe18ec64d8f792b825d441f54457802e114c62f8dd7010e384c00b9637272609741178e3508ae33d4ae94e3585d60ba49d097129c270a0420e97889baf005c13180172c6e4e4c87496df127618ec6eb4ddd85d60b941744dd784b60aac9d0936d05d608bc8228d1488a7114c1ae8c589abb109c21584ad0815351686a92910b2216340e084ad27ba3b8a229c4532b8e4b6c8208129002e4e4c8748457040a0a6c658931725aa1c7c689cc5f1ed9115e00b8eb10556056c31d96df2be9114e2298d13002e571c131820505364f949b2895d0e3e115c6e54d1388a6571c00b90e90c4a5b7c9b2863b1a26005cb1b90df18be257468a4453a58a053cb1b9393280213dc2298427085612b420590fd21be317c00b90e904c6081414d9197025259e468ac71f1ed9114eb6f863b277243a4ae3801708a6344e155820327ca092c684cde30669114eb6f863b0c6e4ee4a00963721be317c1cc871f202640442298ddc99eb3ac43fc871f2bbe056a65ecf6d1f020bec7ac4c59802e3de2608cc9b043209b414d825b0676023448a47018e0244225cacb951c6a0c147ca4b95860e0c3471143eb82b629943ba8b7f07d62936850836514992dfe57b836514292996a428c78938b053c4e289c99eda3e041898e20938b3db47c08dc91c423dbc27694068d87391481e8ec5275a408a2dcd4490b72375a343c6110d0d14ce2b989c4889b4f6428543ed8eae48f21cac4a9093a3452168d161239a0b42142c3951d262ca2075ce531da60c5483c40678a9e15a457f4047862a3512013cc9918ea316453294a71821005e033829f054a011c00e85df01d61e0401396730b22106c20c8cc1037a07041e793932c6e584453797b72002005cb6c825e804f011c00e969d01d6177cae58b0f050a1e0466097b700ce0a7c15482a50742009c19f83cf089a58dc660863724fe152c32484970b1640d480294c31c2a05fc26b89c90d8614cc05c83ec961f12b48734285803a5a74033829f05520a9401382b7050914ce57b8c6f18ea14cc63c46c3994e31f492f8c84832f189c208921881d700740238067054a0a7c07581972d3a177c4f78f1d0f161044207921920e5065e00e804700ce0a9414f8fc101d75a742ef841b096a106420695cb272611d46418495038a0704075848704560dac18b8fae80cf011c0cb878100ce007401385df0c9259cc2c88497083233040de81c12b964e4c53796110c765edc1ce82cd2cba1c7c361804d26da4e8494e8b0e8d87067c81284d6891b1584a599068832f00742ef86590c7618dcae5969d00ce011c01390e9091a31ac153804d0a16065c5bf912b27b229dc09b93cd259a101c9284633a8be030a0cbc04d2742065a246c2ab041a50a412991b104aa0da4285912b0fba1c7c24680f5033e40944c4448d896a103423a863280cf011c013801d0bbe019cb4e95cb0cb258dc31b863b091a1e04bdb836b0d860a9c02686272742030c8738e1324fe4dca361c36b04621e0437b82ab285246c474b825509b259ec38f965d1f223e5478690250be61b0a5bfc5a91ec1123603380270919019e00e854b008e009c2ef828108365a74ae58659272658dc31b863b172a31ac153804d083213cc5bf8781279a59ecb2e806696ff)) (q (ReplayFast.packedGroup 6 0x2c4c17985510aaa3ae42a683a285e713c458942258e3e155c112848c814b419405282f2867301a411d8af501d222a434a90e9004e114c14d82032e760bce31390650d9246b428281c5038e4654a5d423b81d222a431386950476098c0468027174e01a42ee9637122e0fec0e081c71bbe0aaa11dc0e911521a54874802700d20a6c1018c830c4e1774b1b973b0d4e23b412496fd190d009e01380e90d2a01a411d88a90c4e097417982210bba58dc1fd91ca85e7189c1318087071e097211dc0692e7601a40138503054e17749b29768821714cc49b402780d25cec34a80e90216009c59d90e900d22bd4b4e85dd09fe0fd4b1b93930cb24e44b3983fb29f6189c131825d010e10441178f1d2f6e3e2411d8d2b0fb908ee5898fc31d4a3dd471583090a9d009e1538069021603a4101922f053643a434a8af52d3a17743249637272619649c894fb0c6e189c01386e92f6e516c5bc83390a6634ac49b40279bba1f7438f8026821701a4b9d80e904620a0427180e904060a9c03493910c4e177432c86372c6e4e4c1fd93650d2a43a411d81330dd25edca2d8d2b16f24fec53b810a804f41b42999673092e009c7b68e2305e63d6a11dd3930bba4d94b1b83fb0cb21f74489422596ce26342ac8c5881d301a4b9d823b044a01a42ee80e907ea58dc9c995cb07f618cc15540e9804222a487480690bba08ec36489272726196407483fb0c6e5edc64190f70f024cba11dca2b2b8e08ea515c2250d2a01a42ee96372726572c32c939107f618dc15580b121ee28aa454d39100d108ee112979100d10896034973b00d21a5414d934d0bba083411d93912242003c11290e91bf618d431b90f716f610aa112c5ad0d4e0894454423b80d217748908013001e08348b6934d05361a549c9822b0bba572c32c93912e7618dc11d87812f6e40b25dbc3432a9908ee87b8ffb0856109c24b84b508025f4c948871f087608ec7b64ba78c3e087412e4b7f98d646c415540f983aa03e2515c021224628aa5bdd63727260fec87480e919062de425a4a2b80423fec51e8a2b1466259c68e8a389677106420d82629673097420f825a939f1d7c75e4695939e01a2278c8fb215e13c434a49f38c0e109a245ce69091642024cdc76d1f5124de38f906c8a9f47d42a78c9c8faf0ee462743eb87d631da0cfc937033e2b0a04dc09b1d4d14ce2998b3b167e156c59c473faa4615f2304c3970ff24ef21d7d72f25fa347a1c4c5670ae62c02181c7690c122562145d5f508ae056a0cfc569176d03be5bf815a80d303bc6aa861b0c4e175432496372dbe572c9b283fb00d2005c0cf93292ce6583458786e9004206f4315928f051646cc29594011ff60e22145c0210466266a0cfcd550c4e0a2c1068d550c4e0a2c9f18d550c4e0a2c03485d50c3658dc1fd96df033e108c1818511002e46cc8908013075e0d0c84443af8dd23ad42bc83af25225b3a181c62723bd0a2e6aa80690baa186cb1b83fb26ca067c4f9841d081e3c740cf8627002e0c0c39f8ff505151cfe26c84fb0a023dd47c48fc91afa3a947df873f0fad27ce1558281003a2dec26c8049274243a44f98db313de4eba034cd552dbe18dc2ea861b2c6e0fecae58627033e106420f801d17c24ca43c086e70dd201a45d3862b23be0aac7c6823324ae5d7c04f928e97c3107c2ea861b2c6e0fec9b296df0c4e19245ca8561038a07040e38ef5251e256c5f091df1ff60d24709c3431ed92f865f082330a7d355600b8718833f005c0cf4b7baea23314ab1419f96f635542b187190baa38dcb398e1318d6067a709c2811c6a48847094e35aea238d271bc419083e384a71ad5631e6e479a709c4571b06359e7fd8a62814b0b0c0524b7b8c9243a4b1b93930afa4ca43c085630e321c5c46f86e90baa4ee458780e927660fec6aa8b7b004215ec7fd929107130d241c48f8896f7106420f8d831ff62dec51a8d672a9935562b18d550e3136a695b84229aab1754b1b939307f6477c72a82aa99df3bec6d482411aa933464a3871b0c364e725b3ced31fde0bc480c47df88065e6a2b0c4130fbd0ea65b38b7707522da22abd0691c9e3b3c7f582fd0ac1135e2ab854d19a233ba013c4d70aba009a695c2df24a107ee2e381fb0c29342e6f1895a8ac7189c38c454d8a9a158c6854cf599ea4fda5f0d2cf2ea12d969b68d2a8a6715a4299472b8e562d92167d331059d29f63ae8a7c80170a2400542eb85d62f82352c6370d49372628186d089774cc425d4dbd83e63daa1fdc1f12c150f961f283fa9ad31d7cb7347cd87c21f324a7c767129d35164ac976699eb0a8cb454cb183de561a644c1bd10511d161dc8744966b17746de4a7d8eca51524c7c6670cd21f420cfcb35033e263c53e4c87ab2e098262cd43325625692608c41300e52caeba894171d612c46ba890df1d61264e1d28b10931b264c59584ab1326263459547bf8f7e36721d5cbd9158e15ac5e942eb876a0eac1e18cc682670bac09982e88673378c19c4b95a1d224ec82345218a4207225a5c24f049a10aa55dce811e35293662f836d1ef115562aa8c87191103be077865e935326a425284a7135526a64d484a917fd28be51f8bd31d662f224e4c21929b123b6476892705992716526815a87d707744e3430387d60c0c183830b1d9d23761ae97da8e03448c8dd823287d7) (q (ReplayFast.packedGroup 6 0xa64226871f1a1e3e22226d2912c960e5c1ce875d0eca483c76385790dde1132677c71f11512e565508303048e08c45ca910b09b203c464bc3c711512e5601a810d020a2a84181824703da081414c8b95096610347cd92910af2142c098891f289656641b6912b0386525c8eb9316972b00d414c8aa109b20c0c123823101e222a438f84b325225492550c303006a091c1188aa119de325c078829923622e52677caa1060600d4123823119de325e8858c969a3b5aa48a64d0fa19e3e447118f0d1aee3e540178e42992f08c41e38c9699df02c407882990af646c4948871f22ee388c45484ed1f29325e6779051219e5c247114aa1860600d4123823123622a8464b83c72db633be07888a8992f46c4123823101e20a645cac4e91e6e22a2550c4b30af90c0e01a805f85460f4a01ac24703da0454a3c8b95006a178402f84b3081a4d949c983031a8a10262998fce80bf2e9c01acb95006a51e408a805f15420454a519479095e142c7c68247081131667e78dd308da3f4a204c5e700a6442c38f82b1104e1022550c5e7048e07b425984af081a0c0c41382b122151026139837522564f644a1948f08124b322a7c53320d90c0e2bc84f31a8a485c4e7876306050dd61cd87632c222a8202fc0f104622e5426c8247006a22a41e382b112965ac471c4035806a0a9432f40358a9e442c5ca947906ea0da462c8dd3172a153c885829709e604542068247006a3d1c7ea8e2d1fa63c547e58fad0c6202542e4805e98b3142cb08912b204d1e261f0805d0f1100d601680351a7527c62e485c11fbd0dd61b68317048e153c88582970502014c08a94a303da1034acc83cf06ea5b8c480802901263f4c7a389f10c6243ec134454f822a12cc2a74bf3a04e0f4a5f0c4af2a35153e5ca854f0a212e568d88ba717292ede8ec836c974f007432f4437886e424a5cad1b12ee52e16a4f861496f7322c3288c8e96cf341424c8d1a969f1b5438c4b458bc61c34be0953c96333fe4992840a961f0054b4494cf069928aea938bb90ef62ed2353c5cd0d4d2866801903905de23a2500cb4525d9174602e85d08adf40a482a8ff705de15ba4fbc24705320b22054c0a90ed2190c9f649e3ab9a098a2e9c5d322d5265e0f7807100511efe82f90750f7e3b4a06dc66d01b50aee23082ba931b34fc1218e168d87005436143038a921d94181496799de2e12489d59d167924168628905212e172484a49058b82170c84c48a99aee3c3402d8f831aee5b4c7c8439187220b9a1e3ced5078d0df674e8f8306fa4e1a319c3890c6522967738ef68f5b119c85343c7878e54aa29ec53d2ead1e466f4947c8b9f173c3c8473d838a5f5a375d32b079d17462e891248d4f1a5478085c91e051a562e385c30b823c12319cb070ad2328a2b0c9052f89150e9c9969d0a85019e03385608c572f641d590bd217e1cf483645af923e528a2b0cb010aba325a19cc91f022106860d0833903aa278a2accfa3270e3ab22abc99f0ca2268a005cf8f1fb63f647b2800b1e910cae7e38f891e8a0a24195455584e60ab22a8cd0f169d153eb75894a8673068419c8a848a9b443c3d64543a9f614ca29fc4511a9d14ae23384511cc913c6a1293b089af482c74f85c71f41131600f84c51de5128696686ea891b189c215445384324b22023cd3b008e361a1e3c3c72e790fee127959687df3cc48b243a39b5e376c1808dc686df406c522433983ba59fa075c0eb13ed0bce7ea8f6305fe3a9a161cf9d270e3a9a0e5ce871af102369d28542802f005c7d240698006197a013cbe7294a2fca00bce251eba4ed474f400380060a9403481cb002e4bc416180270c4e5a7438c8263011a48bcb3985df05523c746e842c38006072c15280691676005e8748b19002d072e00182a90396177445242b9a8a2286a0e5c069004e00742b14027a722000c1528069004e072c15c92f11f820a7c2ef90e90cb208ecb2f94f100a247c215cc1cb004e01a400182a9054a422429596ad2772098cafa808d02b653c418582f5282e3a6211dd63726ca2c5a112c5f103f5009e9c88003044a08ec1528069004e2cec118828126d2480a11dc4d9000601a41528225004e2cec11882812405009e013801c844b000c152806903962cec9c88003054a16ba0e5c01d19824e2c00b40e994320f3a034c02100d2000c11d80e903960a7c11287812ce60ae415282330baa4d9415495cb161e14aca008fc11ff625d451c42b98baa5b7cae597b70c5508ee00182a900d2089411d80e9039617544ce96df2b9618dc15290f728b242cc77590370616265a11dc0e9044a17540348003054a08cc7fa9365140227ba112c0e90baa01a400182a90832072c11287812dbe4d94bdb8bb6844b072c07484190baa01a400182a9054a1924b1b93650ac22e540e281c1038e3bd44ad82330a7e0dbcaa640e98042072c0348003054a448c15490e92c6e4e4c38c973b2cde03a487f85031b9d072e03497ce81d33fec5198a3d12ce283c93b8a38814b464c1e74069803a177cae586590c6e0dccb128016804f43fc00b400381d21a5403485dd0d5a1924874802708a622a4313823b07de5a7457a833916762e9c131825d232a52f43c58087011a0ae494e922f05ca59cc05293b118d61a7c15582c3044a04ec00181cb05e641b42a885551d72316426b84a085e7) (ReplayFast.packedGroup 6 0x401c0118f54831f51e415282e704bd010e005803500860ad486582b1009e08140c791b1258202b4afc418fa32e4f9425992c52946063c1b693251ff22f820c7c2b1015a528ca3c91ef031e036e299906d06ea1c7a021c035029e00d4005958b00860a5c102824701b5054e6ed846b1f49036e027836d23e21bb2021c00b055e097c25980350f06010c27b857906da0f3c4ab832d292244c2021c4b3006a002c157958b0086563412f800b28f20db495982210b7a45041e540439a8e1bac1e5400b806a036c00581530086197c2ea86c5002a012400e941726d647ec20795cb2d1e59f42a183771a7d010e01a96970016054c127803501b6189430f80490e3a04b400a92c5282e1b1415680ad0326319c535836d067a353c3af87630e3e483466a854e8017002c32f800b26be054c01a85ff003a0a8412f92c523f607cc21495cb0c0e4894021822e801700d4b4b815301b600d4024871d258a505c096842903fe091c10282990396053c21484d90092505c9628c67002a0db45498b19086e15e4299800a83ff29ac12f82ad0c0e0db45af90fd119e4df446241f38136538c1b641cba41a0db43af8a9282a746ac01a40db806a46acb4b871d024e04a496280db049e07ca06dd115029e1c740949697053a054c151812d0856140437582f301b5054e906875d2af504de1e38f8c806b00d431383ef006a093c12a823101e204dc08a81ff051e44fc20984191f1a40bc6c1815303950a3e01a81ff026e0fbc12a823b85560c0c00e41ff806a04dc08a849707de095414982b503fe16e451741ff9e4e04de1f78035049e0954312837d03fe04dc6aa8015227e509478b8fc12f16158209bc0150182007420c840f14d6319cacc891f08320054b6f9365047618dc90b8cd50a665ddc8578137160907fe699837d07de00d41278255046235540ff828f195e0a0c6be8561298a5dfc1da845d1f2535f607192c913a532be11883c7195d07fe207903b03fd355601a825504621064635428f9d4a3f1c7c4828f2ac534ce6998034960b16a42b0437d87de00d40f084b318ce34cc12782552e2e01341e38b051c463a747ca831506f934ce127825501e20a046994d4f855a00542aa89430e5616f2699cfd51d4e35fc8fe8f1498d7360c7538e2d1faa0c5416143ef87a600d41f78115095e095420c801d2bae0aba1f7c3d3006a0fbc14082552f012d460e881cd14bd24063b7932087df00d41548281081e00d412a823103ff03c47d68ea71afe01746ab912483e70a741b683cf2dc60e7c48081f3123d072e0e58f3107de07fa29bc4cf0af512c6288850d2cae15e429b84c12135026e0f080e30962046201ac09b006a04524e9c0a113a5036e0338fce806b31ac6998b51013600d412f832501b63f92635cb51006a097c04d8c6b006a097c5a88fe501365c3ca4b8d33067e4934912871f054233242dc863318f242ec64f4d3387a62d4404d803504be3f941e79497249a31aea90842896a331ac01a8d4f01360f1c12f8b5106da036eb879611292e10ac32f946d009a4604064969f0142036a635c0351a9e16a400a809b0462022405f825f14d6319c6998b5f043e247c89b8c6b0c664c147e74c6b8b5229acb47920d0eba0e6c38f8c6b160a0b0a635c4f3072231ac2d1937e9a6716a41b6970f2c2218cc1cd871f20da10ac2be84f31a6610a26a7c3d3006a026c535829d079e4014a61839f22861d743b2920d230203a42998e151a7f15848574bb7976e0f3a5a8c31704623d6c6bb8e231f2a2d4474e4d338272265a695c765242d17fe2ef801c841717fc1054d1f8caa33fa5caccb71a4249ac54b466388963eda1c8c4f307ed026e04d865f0cc6026c01a825f003a3304b1b863b05560414086840d07221f7438f8b949a1f07640ef8a5e940703c46d246638136197c259809b006a0aa400e829f04be51e42ef844d071e0da4021c32d00850e3e00e85df053e0e3c00d86592c6e0f3c9e09000889b2d7ca56922487230c945d243038c763302173c1ef003a177c14f836d1fca0884075d317079d026e259809a81530a74501409b806a0cfc04d80a904be125c25782e7081a47341e38eb5160a15f41d780ea81b70844141947527062f942d480da85cf0f1c5ca40a981360c0c0868105006a097c06080bf01520da417380710c0e265c09896fb095e102a173c2ad04be0b9c14085a90c6603c45ca871f2d121132173c39105ce12848669030815300d404d82ad0606043412f81ef06da57445af821f065a5b2c48f818d20fe1e0c054427d8eca09f4912409b87a612bc181810d020a00d412f81ef018202fc04d80710c0e102c4cb8663026246bcad6409b806a026c01a825f1fca03c470a9732954354bc5f54303896600d4181849704be432c1498aa1095e525c1e38d0f244a209c5ca840d0f212e560788b949a1f2a841e380f124322e562dc8d9a9543097c7f285a9145f28bc0ad43cb8af21022181c03504be0c0c7f28b9515420f2c1c3949724492a8601a825f06063f9446192191e222a825cad775079d0c0e18183d28ddf2f246fc8bd281b72f245df8bd517a6036c5e54303860600d4377921901371bdc140809a95431bdc04d46efa4360aba226c5791b490c0e01a836d062e34cc1189258806b00d49af8b950606442c2154303972a29ac5508303006a091c0f680f1040a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f4444784bf0862035c23d462b806a1d341b94609832a530c19781c88ab337ac7bc439387262e92297c5a50b4241f49e0449384c6032a243d12b26564b5a226c44d09250f6640b83d882df4f340b742d585aa2f32217c79f106e4872005c00b14210fbe217921c8313182c38c411d837249d2005c00b07dd00de1b083dc80172b34243818915a6002c35684cb15b657a44c2865d03122b4c00586ad159a132c56d811d090e00dc56295e9130a034c0eb815f1026205c40a87b710961e9c41e887b2482146c03a807d07f22ac43138429092e12b460b8acf15b219ac23d877d08b2402208ec487006e2b140c48ad300161ab42658adb2bd2261406981d702be235446887510eb21b7c370890b1026205c40787b703761fbc8cf82bf0132075c0af94532482047403b807d00f24f0c97044cb83ae1b6c1b293aa86ff01f40c5c0211afd023e2b183fa801700dc562818915a6002c558808f130a57a456c8adb16b219b456e86db0ca21a1a047c62b0017002c4c2837f0c4e062c56d400babd2023c56c8adb159a002c56e865f06ca56fa1bfc037158a2b640c58adb0f0228c45648acd0952529c3288adc831700dc56c8ac503122b4c46a88d1159a0d943ba86db0cda034c0ea815f2c0245fc4098817101e1edc42581bb10ce05f499180990a5e048c1bf807700f2062a01bc18915a6057c56681d70d1e00dc3bc8ad90972204c3db884b112e05f4996951900ea0fe43058429095a156201bc18915a62b6c3048037158e1a3c1b48ac9159a2b6425c88130ffa55c456592c705a6204443c8add078e0f4cb448e0b15a904ce2a5962c806f182456d86270f021a3c0c48ad312c6158c5bc91950dc61b945648acd03ae234c56386a507a637ec56e803702c609e45654037958e2b2426581332cf600dc56546a5a9265512347c609159a0cfc1b2903315b61a2e37489628cbb23f456c46098c122614315cab1159a0624569815f24da2b62304cacd03122b4c56c877d2a522ac41b084b91026225caf4951d15b516463b786510d15062656c859115b6132c0c48add0ede57a44c28493159e128c06a81d5159a22e455887992066153a0c4cad90b222b6caf489850996124c56784a30cd603540ea86e711aa2b14566877d11722ac44b1833f06d2242c8bf88d727e23a24564881700ee01e42e0863102ba20f40dd94430312488a2c8cad9159a132c24985598ab22b3a249c4ad080258f495784928ab30d940eb8add0a9f19ac24d90ea8a0f0d9435a44cb95b2141c50883ef09962b3c3b08665241e261424e81d501aa2b341b296010a873a2440b87a7107a52bc07e450795b62b642838ad915b628441f795e9130a132c56784a303aa1d9c968833f0cca2b743288e891599141e50883ef0a0e132c56745079422189c55883ef2bd2261403e860b2c822b321f7c3ef15ad132e2568fc10ec22b64254920f13091136256840108990fbe1f78acd1bf2121e1ab8ac6889b1d8434744378ac6032a1fdc02101950fbe2528ad8879749a41c7c02102290df6010811886ef36a42154375820a3224b65432d8c6209a2143c28725190c0eaf7862e815302a41e942e7855e599c13883ce8543317c6f0429f84b23de2147c57509823a142c8876329ed08ee1e7857b24c6209ca614081806202020ffc30128dd07ce7b38d7304863a620e5c5110d4a14320cbc1cf0172069a0c7c6571a3d010e8808558806b063c08a80350016010c0c7935f00924bfc06482a1003a189c2149531244a065a0c7c0350086063c00a91ab25fe4b140e5804f27be0a6c2f0919727ca51e400e860923de04b425984af011a042a0e5c0350086063c8d5823b0cbd063e0058043031e188c384871108325c3400e865c831f00d402191ab0cbe00d49f0800b06d20a7ca3c825f089a0e3a021c00b0c4e010c2158043022a002c0218035029e5c3c28096111a8e01440a581290a8a14cca0b92ff06d203240c7839b126d063e14e8bb681b701fc8d193c48087002c01a814f258a010caf480db002a12bcb0883c7031e109cb7881cb009e465c87984c50b422f820e5c0350016010caf480db2356053cb0883c7031e12bc0e584f72946097c8d783fa839700d400580432bd2036c8d5814f2c220f1c0c784af0a0e1364118829304be333c1fd84c10a65063e00a92c5029e03c49138d4700a2140420694172a0614cc1bb87be81b70f4c021c0350016053c8d592c525fe51e4a5181cb031e432c15882b5009e08148cb93e5025a02b40218b0f03e6140406d41f3a32e053cb088cd520a5063e0058035235651e4a989611031e109c1e7924d24324f94813418f829e12bca3c92ff1a8e14040c741cb801600d48d59479029e13649628369046203c40f092df0f021c4c90996110dca1b8c280956f090e437cac69197204e0b94677404381c24a5426582ce8047343c53381d718ed002e0058023022a1064021801d227e57e2021c0230016045420c97728047002c08a80230cbe00d4021814e831f4e94bb44043808613640118035046203c40c784b30086008c00580350526097c7f281cb0bd20db4110832d006a4bfc25980430046002c2578783078e215c3c841cb8a023be4315418f848e489c64b404387a6008e00580350502010c2ff801d280247ec02884b3095e063c97f941727a208ec14d80150a8641b485290b5217e) (ReplayFast.packedGroup 6 0xab42aa826b0cfd04aeb3395d30569037606e82f50096019c375812b00961794081810506560fdc215432b83da012c08181052266038c08281c1116a163c8ad856101b2531424c83b7027e393206ec2f50096019c0f6892f038e0714bac80e3020a037419591b11fa64d9c27c93a51f8611547d9432ba3165e8c8a642f58096040c0828035224208342d18d1c8257040c410812b006a47fa095c821054607b4025892f01c207040e2972928d6463444f85a109da383a033c42503da012c497812b038a038499c839711d2032417a806701c6041406e814f06565c3c906875f0e3e5c74689432b82564ce42b084d90655019e0f6804b125e04b409580e3020a03740e081c527ea208414c814f0a06163c9d2808d00ce158425f48e985ea07b4025892f025a04ac06480e301c2041406e81c1038a4ce44ab882126b6163c9d2808d00ce15844748f8e92af07b4025892f0256040c08280dd0382263a17ac1ed009624bc0958103020a03740e082f512ae263e01a820722421684549836b10ce1ba41d8495785ea04148f690ff2bb51096151969685eb07b4025892f025610944ab82f5113d255e0f6804b125e04b4071810501ba07140a785050a064e948a6442581c207b4025892f0256037c08180e3020a07040e292cb084a053c282842a884b109417ac2a305df0bbc17a4425a596442c8c385a11c1e4424205842489db040c082842501c65bfc8e6420f89da00f43168f7e81930a04064820f020604148c4910b049610aa107c2810192012c107889f820646248c385db10d71a941304807850241723c2c7851d4920162258d7a84f717342e38fdc81930a0409280e104f604148a6804d0502037406447859d5a112c7514739820210aa39ad6ff132d1b362f38dac8573255cacf82b8827313e409c45c580b600cc2e285f3170919ce2fe8d928c9b1be412293c48c5b05d44c7448f89424512073c0e7091d173e34f88d089d713e436642bdacea0ac20ffc70f261507ae735978c82930f7c02e9086807b1724349802f0b9e1e5c89487390e6a207401e881e81af012c14c931080af012c8ad80a30136030a01ec14923a607343fa81ff030a1ecc349811f03d613b401e83df01ae0e1431887d100ae13ac2f694b880af015c04b878481af1b740ae811f03d600f41ef8807101220143fe8897037621aca1394e501ae17b4340862d057a19ca10ac5f3042913ae326889f29c9137e16384eb09be42da048cadf012122a6b9b88a88b9f173c82740db80ba036a569ce230512387a504c86114112b3e1329290959b465c9f281272d492b2e33682c09593092401044d589aa13cc1fb80110026519a563d1991a692b16b7d910c956316242be4a99a6024c0a549c37d23d100de0eb8036898b004c26244c78b5a131a3d5c7670f5529fe0c88c5a8e7b06f439e4899a86e2262274c3a109d109d613a80c694633b948d04a2f8ece35a2380c2310e0118f631e9476829b053488d4a198082391a0a8c14d02a1284600a8ec6938b005453f48eda66223b22d2c01526a1131e2d284c68c2f175c30b498f861a2df24c2c65f0966000a45dc8bb28091c6e15a829b05551b96372871a926b06dc6f8491396ce129449a44999226129424c8b2c92af07340e781d112e518ee01a836a85375ee431d865f05361964b6f85ff15be23145d6468f8d1e2e345bb83b71585254e2ff8658929324f48c046358c6a19fa49bc0e1122d242e97f8dbc8fb31b2c31087188f3713648d2421784860174018808103fa4494949875103aa1f4c3ba938f2cd101fe11e85f300b600c4a0a87d321ea085c3ea88710fb21e6c2e3941300fe5a8c218877512a5240e8e6833685eb3d6c7ca82f51ed923fe26287630ece191c85648d7903a456440f430794be075448642ef997a0bbc183900a81e708f407993c691ab09b416287672e4e080c4a243b19b160cf406094a286fb03841be43a59e32370c2358f0e85d70bac1d88c7d17b20e9463643b197ca0ec41de8c6291a73d7471283011f49234627f96f4919f233c6a48ecb1d865b5474148cfa05620946c788a71e411486290876886e300d41b848c5806a098a445cadf10cf00d41b94843ab12098a417cadf006920ae56f862a87270054adb82ed07264f3c9434393a5360e4a3e6c527081500360ad8bd3001a2f3a3e4c7cd0f922aca3e6c13f2ab51efe0e693768f571d7c194943c8f434ab48d3422da32a52f411647999bc6424c19d479789da398232dc5dd2c2e54ccb12865a8ea3171c121935d22251d362e3824300ba0202376c24b23811bae12a91d48dc314d471c46b584a60082352c25300691a3e34783c5077e2da2347cab307722ad2343c7eb10160f2232ec24706e511fe213847f085514ae4e290a106b20d5c52c45139532144cbb197648a27056c1b28c7089cb54eca5b41a181fa451c0d044bf943241a221aca27055910ce00182b48863016c11a808087cb397c2958e5d08aa395a0c1c2310042448a006ca3f03b21ddc2bf86f7120623fc28986db02be2f54a4a84a5296e526c95e943f28e2500c4a488590be2170c272869100ba18440178121106e213c23d87970f56222c03f91051e5615ac1f2888f0f9a20bc415800d1086060c25f84350f410f9625b88ff0cd64b4c9a1842d178e498c5e8843308620f9223dc121005e17c43c38841131e)) (q (ReplayFast.packedGroup 6 0x3d647c08e211aea5efc7b7811f041d0d1e15a8f74864700d407082c901ae1ce2162c02715be45ca054c0a914e20d0453140278436125c56f9529095e00d45108027056a086463d8512804f009ca528d1b1db2340a15ac563068d086e10d83b5077a323a10dcbf907722f32084cad10776264a052c17d014a0e8415a89ea81530d5c1a58c56814b2b7c0be83b10436086419180e1034a0f8c499824f014a02a438d83cf0e2e48ca054c0a501c2188c48b824f04360864499891f0162053c05482b52ea2322c4808a62814b038431189170b66086c10c8933058a029448f80a902110296a3c80a50e350f8e1d8832302fa06941f188c50a0e51e438d83cf04d6464c9d882ae8a0f2314131821b043a0384060891f02022d2c0868be102625bea1f1c32302fa0ec412395e907c63a342be972f244a0a5c7c743e3864657a40be80e1040a245c2d983b1048e080c8d8814f04360a040d288b10d361a7c34e857d2e5e540c1f180d7231a450c2b7944f20ed0f8e0708205122e1a7c34d85b30406528ca3c975917e627e41f143b1864605f41d895290af90ec607082c905362b7c3138c7b04be49948d889f711210c8e0be832304320db42898f78864706940be929511aa1d9c191836d0a0e2b7c5af83b1006a1894975432382fa0384164851306461ce6070929510060b22283c20504061a949758d8a86470a5c7b6415d94420d1c5ca95b302ba53ac54a415d82ba32e45859561196905760ae926b199a0c8c599417d82fa0f0423dcc0f0772311a0bec3c114a6075c621922b102e21840be8c411e5a311a0bed5e90a0e294c1e08c4506ca310c3be81d7046203c448d8c4108f6126c1ee879d1026057c3db884b28a605f4996802f09bd11ee48d8c410966294c1e08c4506ca11ec621877d03ae08c439c8bc30caa0f7474488130cca19ac4258c390f3a4fe4b3e473989663dd456f84b301121ce248dca53078231141b2911d1885141e52983c1188a310c48d8c41094a141a48dcc450462246a39cc7390069246e52983c106ca310c3be81d707ba204c40a889710f654643ce866b09361a3223dc47b0782294c60783571ef111ee1e08a53181e0d5c56f891b123a310c11880f1034a093c01a870f257e175c9758c4506da302c7fc8c67187e125c259847b1881240657d8c8f18ca2dec48048bd8ede4c7a447d14f285a0f921e0cc2b0782053ca268ce718e21b4467486b91cf10f06638888f17ce2c740a7944d07820f4c728488fabd2223c24b8ce519c61dec54181d901c231c42578cd7163a053ca2685690cd6598442d885f22a621ec1d68cbf246619dc67484250afa22f43428e7b0d5a182c660801d1d190eb61d692dc911f33946718c7115062c7456f913d0162129445f8ce88c1f194c774447b83b2057c36d877529da4af48f2885d10b2017444b883702be1b6c0ec92bd25561dd4984940325424794348860f005e11eca5f479d8f3a11345c7952918711e765cd9529187d137e447805d0f39137612d80ca858f137c1638e7909ba39b256bc32507151866255923089834b8c2609200858b0b1430c4ad583e22d5a566ce091c4e38c469d827b042d150e0ed866b01aa150c47e492b924e489217dc2f905f639e246ac0111255200e56f972687c70ac415582050cb10c8e0c28813101e1ff440195ed06450ad607093310569020e0709331193608641f1826d252a020c46a4a9387ea01524c7cbf3056124ae00f90e48daf1b5c49549578dce4b8a262c4c50a6f14dc2934923829e39a2474c15f0efe54b245ac01305be5c7244fd4652352098232dc01d0cb52086abf8c0c8fff1c7c0e283c685df0bbc0ad47a184620084791427183e200a413890f28cff091c29791208c6b175c45895cb0bef18dc87b93908b4f4dbc87e91cc89db49cc07e44bf849646ea18fd35f2ea10afe18f82bf06c21a3c1b2815b069610d419f8adf0c4e098c5668ffa863f29b41df8a14857f560c1e3871f07420afc1df8a15063e55fc070946104d61e8407282cd05922bfc64182d30eca084457c839d034612fc3ff95ab086912fe070826b0592248c10c80c1004251e218fc3bf142a075cac1866d0a9e387457c85f72ee10afeac183c70e3e0e84583831f03a257ec4098817101e1edc430883d0fde12fc2d3957f0cda18d4948826525320afc64281b909d918d664e9603190a17de56f809a8b4f0384a30826b0f4203941648c9d1e9e320c19292a719090ad613582cd0592086c3b282b520c20e7218fc43514da057458381d12b060f1c38f83a12bf6204c40b87fd10c212fc2d380e104d61e8416482d304220c7a2d3cb0703a2560cafd880f0fde205c41e88130f6e29b421a815d0e3e0e84abf84ed190a4a64b01826525223272276ca6d2516026a25fd7710c66591a21ac435097e31541df8c60897f0f141db8cb2886b2c2457983b916191096674865119c90e5e2ae85a6838b09ac1cb81c50f4103ce2f980f287ef01346ef42b5802a09ac072839d055606341018425005106460c8871f07420f1c17a87610ece253415841918ec21d9c38f83c7074206444a683f683230bd43b087670322012c4a682ac83231d9417a839d032206340de83990bee1d843b380150052109431a90a9056a516a212c21b1d910fde38f83a1078e0bd421a432b883e304217ac26b04e6503a15ac5f704aa) (ReplayFast.packedGroup 6 0x1b41c89625006a083406f89270a8e14cc50140df803a000c56f85ff2b96254c31b9625006a083437b865b081a10649b293932d660a6c140806d072218ec06f8325143e0e640b292c50b5218ca0b2c71f2eb9037e001829b15be0a041c8944b16fe0fd4b3685331ad61a3cbae40af82ca16ba039cadf1e6e53c46b3406d8cbe01a40398adf00da0e442be84f7280215e49c984d90a065acc05780df0baa4ee41a691ab28f1037e14084af15be03c438c842704c63ffc6a188cf258a5b5c1a840af854e1784a3c908e80db01cc32f8069095e0a6c56f8391015e005403685dd26ca15e49c9857d2522136427f863509ea0d3406f82a728f1037e56f8427050203c41c882631ffe350c467975f2bd6246a036c0af002a0e440348adf0cbe01cc24b8579272615f403685df08325a746a2871928f20a9c18f8b3b22462372036c3910af215f406f8069053602bc948801515be12bc32f80730502152c24b931b2dd6335492e81cb2d960a9c48f806d0c461c7c0c941cbac6e00541c88a2105362b7c32482ab0bc2572c49581cb1bda2c4c66188eb1b8a182c38c84c883970aac00a8563190e080c3c182ed096212fc68440af8cbe0e4415496c72c6e4e4c057966f2d3a5baa057c3910af215f406f806915be197c15282a915265b1c49383a100e60a0414d854b092e335490b8549125e13d40578029079e0e7c89581930652516a0c9d4f12f123fecbbe921f14bd037e31b8731116233040e540738cbe01a414d8adf072219242ff801d08321034a00857d09fe0fd427985792d664e4c9b295cb006a064c931834d041a037c0e18073124e0b5419285a91b221f02493c2a928f10e46034892715be483c25981e10ebe1d84214842b2d1e177cb4e8cc1230216ac2db865f15be0454929804d017e102c1c88ef29087210c32f49278baa4e4c32f80692666261456f811514d60aa43618f9a8a3b473428e85a6923b022c83b844b20c5246e51c8a3d141e32a451b4903809a031c06180032ccd240615680c691af25d4547849d12f90e160c281bb10120e1246aca690ca229b2457ca3d0ca228e2401cd890c7a45c2301d1090816180c48147b186be337a3d6c34114810fce8a083f30c42186c5eb43f3885610a41f997488f3b37f48ca4739a88a0f0c8be930c89a7134ca6c912a8cb70a6c912462d915e1e82311c03504b5180601a8f788aef252c31e8dd88a7f14fc6a644bb89765e4a221c76912b2110a2b7d143069d14ee18494cc823b12ac3bb807d06ce047497d41a99fca06a2283c13f2bc10ca6194833104b513c65128a1b06b22852260c62726a9124608080132729069615b81a5124d11ee12e826300ca55ba22dc26304be589489643e39cb63da474f43d59c4a38a42288e32878336f4b8e43b18f6238b21c7c5f311ad040e70a832529e10376081825f01ba09821a7c00512a90a3e147875f069d0e362918dd70a490e1eb1a8440869f1d7426043478522444a191c3cb00050b5691288c504510b3e2578002800b1eb4002908c859305040bc42c586865a941ae42b5a6822f5432b8ca684f34c4c13c8fc51efe35d474d90ed0b9a103c892805d1ee109e620c90ec843b1d9429d84908437076cb0e420f93e635720bed03f1de20bc47f38e3c8193294c0648c2b06ae303a064c0c91855042625b95e4819303241078027136a294c0ea847b07aa205c084821b0a9658b461c817d1885086e57380271e5e26d2107cc41004e26d423d8619188505f601385431369042601389b50952310a064cc45188630ac01389b5188e076c328917b181d009e06483c1188604245298361004e30740be95e9223a31020bec3c1019204245298361188612e44098897188a184422d4027819205f462280270192083ca5883c10212294c1b08c430972204c44b877d0c2254649668c3e841f0f0401380c90212294c1b08c430972204c44b877d02fa31141b986112a32536461f417d878203240848a5306c2310c25c881710c21df40eb95e91882161c06495e91882129462140c9804e0084a5583c1004e053c084857d2e5e03240be8e2f035f2a54b468b2e81932a5c5988d231a36322c1b091b90ee606bc24b80c882fb5cbc1e0817d153628741df92a482fb04241e0836123c1042601383c116c22e7c51a877d00422ae40848b9d25be02c45d18573035e2db2084c10915720edc5b64109946a075c5cf877d2456205c43084a50b0d0326058838e814b032408c4027878206940be80a50212009a0aed10b04c5042615a820f0212057433e8601048e08c410d865b07a60a0c7ab415d848e08c4912829b29be589410d838d1f265af47ab4109841e0ad41238219043a0844a9485e3058a24ac49385bd04ca2d1413c810902b90b1610782b5043208741629225168a0db2162c69f0d36083c15a8247043219f4300821b09e20f4c89a8f5b05062f8c16a8bdc856b083c56f82b52c9e097a15ac0e105920a6c96495290bca0b3c9fb90f322161a74a3c801124ca15dcb6e420f9ef22b7c15a820f1c950ad619f80a904324fdc39c420f867e3e5c0544027814a05f41e0802707960f040be80a515be4eec10d8027058a00d41918219068e083c4898035069e320c3c5919d09a651b41c38e511eda3e547c18f8b1aee0484316420f8436009c1628035064608641a3891319061e2c14d946d056a))) (q (q (ReplayFast.packedGroup 6 0x5ae56f80e30ea6059c0b582d4814b029408a4729834a47ca38dd513155e0d6453647158ca222f214fc29f08ef2b7c5b2429f80420a7c7e88adf08ee031c001891888ef3ed423b841b08963f0223bc41115be3ed47bc80c700060a042e3802104620934ae3841b1c663f1c78c8fb108ee534a352c2b72485042ea00810a8cf319b425480d3121a03f43d388870c5e1a343ba8d008ceb264459e915f15d5190e5128357164d0b3e6c8920280db18fc321917080a30124167806d00a25dca036c06d06450b3e0288049002238048648dcf059e4f422f0c6c915a916beb1888e71aa63aba2a4c62704c510ce38d84328a8312bc2d384268a530d5c5f744438902110a293c2730731039ead090e901cd14962be88908a47525c33a86791bf514862d085ad169d147e87192e5296113f6374894489ef1b2449e90f68993536439a8cd281bb10ac25f81150722319c53581e103920374215968f26ce483c3af95e914de319cbe144bf822a1e8406c8f3b09324bcc102886b0ac2463487f813f1ca20edca6244b18b9643d443786552d4500f6180803c889f1944a3d43f5a3124fdc35243e588ce3612154d4bd23ad042e034829b15be0f2cb1b93932d662e9c32f90ff0bbe4d7cb4e91fb12a60aa401a8f1729f624acb47863726e229ac299839d0852042cbaf8f3b20d10f6605c80bb00150eee344912f21e10e9e0a795e2873f0f1cba7438d98263a3a1c0c8671ef10d3615b933880e701cc19142ed8e2a1cb43948f3285ab247c08942a18bb612fa07acea11ef1037e0d282cc80c306ec226839100c2101407a82a101be57a4b1387810d961b24373960d21d213d41cf85bd0a4e104c56281c3268e117c80083cf0e3e24043c840df80c203d41c880df05da0b5427e84f507c90b5606f90fd069a140c16a434da1fa0db403080f505da43f462f959285db06ec22682ec81bf0e3403081bb089a04ec06f96192eae531c05385210392162428f838081bf01841c68413082a0d3415080f507220e9c1dd84d9069e448c27a80c7050232b406f88251149037e76d90831b42037c84543bb80c203d41c8836d21fa13d41a743a780c203d41c8894a873f3624bab94c7014e14820c6c18d0e3d0e362c784f521fa0db42c784f521fa018407a81bb089a0e4462f83a685430a841a6c4b3241e2b7c2c7875f09ea5c92150c1ed00c21014150838d2c4e1b246fd83d309ea0f3c8d78ac506990e36abb918b09861a6c0e18bf2854307b403080f5080a06ec22683910542589c3c086c90dce58346fd84f5020e104c562934708be1f741c2c71f1ff90a860dd844d05420bb69c5843c854355dc2f281ed00c203d4202840707220a84733804b11fe00a404f9575262e05b41b68c5f0e3e5752150c06101ea0bb427a90fd06da13d487e839105410bb603080f50722224207ac4ff081a163a030c2ed0a461d8c1c6934509fe5a541dd81c3073e4b34a8b81bb089a13641c2918b271610f462f839106da3784063911900c2574c140927f04621c7c1e780f485db4b340dd844d072213e427a962705d90eee292852909ea39f21cfc4b315be4cdc21143818702163a1c2c4f509fe545cb4a91eb084d0e061c6840d0a110d360e1900485db317c1b68d9522b6113a16acc5f2b9d0a3e56f842a837715d4147407b98f22724648821914d2075c0af8b0305da274403d8bd525920b5464d8c8104ca09ac06a8c69162a06141c281bb0e9e0f6203dcb0314d227246488c7904320c5c11883bb069a056c53286db099621a446385c300f63c921a6c6e9260e328218fd4fd2a850bb65818c79043223cc64d80830ece2f5419b83bb15463e3216ac9d108a6320406a8c7903b6326c1358c6913923244132821916062c540c28a6914ca057c0ad81bb018a20241c040839f2e020a155c7790ee634c209bc3d3026d0a9675f8fd6839759dc2a041938062036a0b2c325226d051ea2a8768821708c4a588d6a81bf04840a340858cbe01ce00193932d660a6c56f806d072201cc15385e1054a51e49b286c3021501ce0018adf0326249c0b280df27265accb1b829b00da0f3c0e585d50832104c49d95c926ca50bc98b84a121ee01cc042814e8397064c1e7800315be0aa4a51892702ca037c9c996b32c6e0a6c167828100da0e44a5e8719232a098c32d93b1166a0e7c29981cb235e280c206840b258a14220e5d1672d4e44aa0c9c16501be000c9c996b32c6e0a6c56f828100da0e440e5871904c6177445893b12cde13640c985330c6659c4948942f263a1c7c53b81c3058a39020c9c9670d1e064a0e5c06d000658dc06f81652d660a6c20c96df127618dc87b81ca82cb037c0018adf05da0e44036816505aa098c9c8829b092e448c15580c11656237216ac78327265acc14d82a70bc251e4ae5936505a90bb6001939102ca0e443c180df27265accb1b829b15be01b42ea841912764d940e582a728f20b56508810ba85e042a0e5c2ab235601ce28880728327246c7a890191b3a43fcac74165ac6e46140018adf124e0e4406f806d092e05940c985d52dbe4d9431b85470a65064e15283a1224623141ae95f5177a2ed47768b8a82cb0a9406f800315be01b40b288c506ba410a0b2c2a900da175420c97dc81bf00741c880df0f064e4420c882b0005037e00185ff2b96254c31b801d081a10649b28adf0502) (ReplayFast.packedGroup 6 0x202c88183c9278e06640bc431b83b619b43be80d3063a12a43cf880f10fa305cb0f900922be02e43438df6843712a4069877d117219b40ed88fd1d1245fc10d832120f6204c407864f0ffa1fbc56585f301e61854963886f06364b621c8c4ad1f810b861a7914f2191000e00e800284db44ac53b94d92f09094619f927881432b7c20e841f082e09b4128802104b20e4412b86270c4a031cae98b650f9e028404f93a10b3a04ac15c80b121d2182c170847d0976293c4ec8679197512eea6c8337222a50dc3cd978f0a2511f64a790930de90b861e78c5f05c21caa128c04100ca0944048441787221074bb94391872209b623e8adf083e27bc20b826d097610746ec426da1d2000c13692068977107c56f89ef082e43a401080872742286223ec41f1f810f2e33b87170cf637ea191cabf17762dcc191899f171248b451c432397120f2c191815687972eec51c836516e60ee497b88131022225c43c84e723350c8e19194c914710c8eaf48bb309ce478214dc1d7109a4e9a147c6e30d55088e007801904462512136c5a30b6618e458b4227a906129467c415d89525702085c01d00d1037664d826d097501ceaf59016803b021406e865f010a01cc2ee801d044e2b7c14d9261002a2dfc1918a6b085213fc15396c902ba098c0c193932c6e438c27386c3021612fc838407395be0214535801d0cbe2b7c147808524c2089c42185df27260a6c3618073054e060cbaf83ca80e701cc32f43cb8e32352caef8156851f021406e410b8bbe5a7478b40dd844e0a3a00ec65f15be089c0428429003a02140858adf1da200d42ff95cb0cb652c400e969d1e2602141c883f924c2083411380dd140a368c5b88a2d16ba2ddc273847d16d5037656f80dd044f089c9a4822715be00d477f42278cbe02142ea8adf053603c41409261079615ac32d82270ebe17e42da916f252e08c4044862314d619649b2928f1e262cac38f851d0ba2483c2b045d1a0b641ac6cc85d11d9d16d62b582270ec61d7c32d808507962b7c93080150baa0a6c31383910e0a251c37186e90c720d0c58891a12cf63c4c2b08d51075240522b5c5d52b95089e31a85d5044e4d94789865b010a0f2c56f92610536192432c9637129a18dc1c887830c4e182c56f857919aa4a445188f1f0ad5089e32d96df0c725c3478985f7010a2b7c93083cb0baa182c32483910f06189c11385510b690f2e9af83ca8aa3490c9bc8550844f189c45186270c162b7c2da8227248619cc9ec92c50a1516d66d9856b8c6615846a885b487b32a1c592813f18f10dd63368e8e86e31bcc1b8937481eb317c07a41098cfe003c694400b82122fec523800b17d62f543a58e3e80172fd42af800b13560f640638dd28017301c00596c917d615d45fe890701620dd22afc86917fd0c7e2b98f2e8213291c00581cd180e2fac550810917be0d2c18f94d117e90c7e2af8bff063e22922afc56b10110c7e9468817101a241c2af928108b2324a084cc0700162fac9468817101a05b439b8c05063e255c084431f95420f4c18f4737980e002c5f5928d102e218439b83652abe2ffc5fa81bb21fa20b45fe48a583762ff2084d0fd02122ff2434ca4717aa2fac1ab88090ace301a404cbd528fe47220bbc07d02ed1c561e287dc8d7b073c05c87148d671acc35e8ca48a5b076c25487450eae3a22273c54b033e5b240cf854b1012139c2b9855d0a5a2ec2273c4e7157215cc5d1452d833e152c296880995862ad450788092ce621a41ab8ab290d3260c55f8543095a2ada404c98302ae2afc1b286510952150c55b8391095a42c2296c19f0a9615cc4d180b916ee1a3c51e8b8d0a5a20244d188d902ae58b45cc961b177521461b2854290132ec40dd8baa8fbf4a344288c928fbb1dc449a92e68c5b08c4316437595be3c9a0aecadf08560dd49778adf08560dd40298429022a02fc0ae437595be098c2158429022a013405f815d09fa5f3a0aec0710c0e265c0ae96ff081505760f78adf01c612bc1ba8429085601c4026815d0f16320c051864501ae4bc487187fb0b7a178c5d6415d95be12bc2158429296205742f185e71189057656f84af085252c403881ef01c60dd4117842b009a057405f82630ff629aca3585bd16ea3e6a0aecadf095e10ac214815d29611f06a4c8e388f23571425a4779a61246f445042fb85f640923aac4b525851d4ea4e8f788e970edc1da800a8e6b3aec7f447238e6a4622326c72f29fd150e24d85428b8b08f42e245a18b8619321bac5a106e9149e397852685571df4155449189f212422ddc01f1169019e03395c689d7178c27540378efa00da263c5bb098d1c86be585bc802f0f8c00b45ad95be2f820b7c16f0ed1117e3ec8cd086eb16b43ef404980920dd20f8c1f108bd06d6bd78e8e834f159c922417b90ba216c3db915302f606d40d341578ef22ee45de8b8b15820efc0e881570ae619443a941579716055c93b89a082af125c0f0948717160784946881510f6204443c881310960efc0e888f911ee1944705928509364a0c3a58baf17022e5c3aa87570e461c840ca844d01c657c40e48ba90b86055c28d85f119491de65dc8ac117162ef45da8a3b077e1294a898eec8ea75ebc925474fa58a0144485411381c62b7c20092350ea6108ca3681128e6b0a8c94f929089ef4d9c36584f70855)) (q (ReplayFast.packedGroup 6 0x2d6c273913b146e127c5c9402f805e3a9c20c8fd115be35fc20680f12e622b7c20c801d081a048401880db0dee222c7bc86f906be427c980874c81b71bdc4338752806300bc090840d003a106456f80f1024a43046d3909d1dee5ce434a9293006207dc06d41258242106400e840d005e2b7c07886a71b2235fc7e88fad03263a9a017c121024a46c4206801d08322b7c0788f7909b23f4c7ea8fd11afe3eb4afa85c9048a168406d8873005e21b4716850109f63f3c7e586910d810496417820c8243178c206801d08322b7c07881211b5a46c4987976c824303c456f8419003a10347e990ff095e12cc24b84f9097e10b44138fd11afe38b47e58fad1e8e1704017812100ba07a4092820d046253a426f87891a721a0404b80990a2a288441f41259afe364409291251d4d12fe27f8fcf08aa3ed225dc6cf098e14ca234c4ff0af9072677e8dc108d23b82053cd890a7a10fc85580a70392006400f816e893f075c2a7448b9dce3a7a23ec6511fa5118e7bd8f6f2b26119c9a78f7e889f435c48f407180ca01c421444338fa618c4b4c441f8c0e5bec8b08a1e883b098c0ab427f81560f4a036c06d0b4a09fa190ca6b22a2278a154cadf0c46001412d415d893a4ad2029cfc115be10742f3940b1ef2014c38c815d2905014e8d880532856179ca0581ed04fa179ca058f7880a750ac2f39221064213e427f910b2816107402981ed297a46542088adf010e000c15495031bf64b0c74888f5274213f42998fc1083e0a9453a432189fe59cc2c6858f0eba06f4abb832117e60e6a20fc41f08ca118c825441f9bce11846f242798e0209e220bc35915210f265a8830314be113c63e43ad947a0ee4516438d81a63c1a1c1cc77071a327a1bcc7b121450d4e591813f18ed08861b4822105510c861e78f9a857b0af415642d3a9e244542d742c385862bdc50a834b15e50b0e1618a1b0682285a161c357068a2c22077c0ef09e20d7c32142b38832107c16182b3000a189c06580032ee50b0e20c841f08260014159862701960a0400182c303ea08e47d68fd31afe480c02e85cd010213645638ffa85870acc3138a271d4d0ace0028f790566106420f80050bae0a8411c94370da213647538f6305e20b0a159c0050bae0d7459c81ed04f90a1e91c820a84fb50dc9c5828684271dec336868d24764fba0ffd56b0282050c58041398d9e1c7c34d839a815b38bc2338e2480ab3cbc10940058e1e4c2c02a810b2076042c2eb870f015a04e4b5d80050c5217ec15984ad2ee6453c48c4139815a0014085823124065b04bb9891909b212b413e40ad821610647e98fc108ca374c002805508324d9cb478902801b12cc04d920d2d1e07842118c670ebe27d492987cc800b0154387810b0bae07fc002903b0abe559400691bf1fa63a9c6bf8f150c9e5dcc97c88a6801b1064207800500aa042c0ff903b0abe1c3c19f86ad0c1613ac87f800d23ee3fb2006c15b17a628fc00684e52d0a127c5e5400583fe015400a810b0866599c9938259049e001402690ff018647dc20c840f18ce29acacc93630272247a002c2d308264c9c127870f000a08c41b68317096a11d478a88bb1f5900161698497264e093c02a81ff0866042c156870f067e1ab430591f7095e02b48d58fed02b61bfc002889d1136218443d8581193e31fc3ba866b0d0a194465142d3a64e093c12c823100aa07fc14080150e1e175c16991f709c6319c95f855285a74c9c11881ff05a60a0427142d3a64e08c414081ff00aa1c3c2eb92eb0da6053c34e8fed198a122a159d1bf084501561e9870f26160152075c05110510156387836d0bae50dc1b9824f00aa0a7430f82b3067a070c1c180ea85671c3c3af8767252d01562eb810b0e1e0db48df8373049e0154157943705661c3c08590ff1d6e4bfc44896f70f810aceac586cf0da20b9c34c8a931b150156ac594372dc2372402a86cf05ce1a646c542879c1a317a13ed14f0b6613020e6c21f26e905ae13e913c822733946918a971662044c4fd922d1915056614d924100ba0c82031c56700c504f63b885670565044e54b837919ca2a5c59881131a2e04f468d88e9191504f656f8a97096657a46908d230db653541df88c71026182c42593f90851044e598813d1a36257c08989132272322a089c4af02d6044a09ecb3109665a3caf4844d0a9615ec6828d23077e2a5c0e68d2111c2205c3e380b5101e1fbc40987fd004e19c4155896125324714132821105a6332c8e183ad050e1efc9a1813d02b10b4e6908adf152e530c1698353196e5364368886686f3322c1ab8ce486431dcca8c932d09961b6c2e193970be21abc43788710f0e1f442cf88850cde1d6a18ec3151fa90c6e70482431c6109a63d981f284370f14ad441998ca651ea091c77d04360d2c0cc88152c3e057c0ed80d30f960de4091419981a61df425487a50fe221ec40d8acb201218bc32780f28247086c1ab831b033221243d181228333086c3be87b71096048c3d287a7102a221c0cc961e8247076c069815f06ae0c6c3ca80990fde2b2c41b81e9069612a43be88b90cda0c7460b881b016e01dc19092e10fc61f843f48269231e166c90e87931176048c28b43218dbe17d428d419983b6034c0af821b06ae0c6c3ca80990fde2b2c1a584a90efa19b418e900922be18bc19687eb0fce) (q (ReplayFast.packedGroup 6 0x12cc56f857901d206543048ba500d6512a0bac023002a0a741e78105021a03ac01784b315be05d42bc857d01d2065488b96cb015e23945d241758046005414e83cf02ea06ae0118adf032a445ca6196cb015e121a0bad14303d1005600e802f096607dc00a8f8d03621c7c086810503560654b4496cb064e5f5a00ac1f70046041408680eb002a088c728801d15be115c6bb8f931eda05d446a4223802a007401784b3036206ae011871f15be0654a30968925225b2cb32832f04b608cc3474015802a008c05f80c1003a00bc2598adf0c762454b6581ab0e3e06540d8c5790add06ae01180c1002a02fc56f863b122a5b2c19f8105021a03ac01784b3092e394401881ab0a9618cc299850f032a29dc81241ab8046041408680eb1ca2030400a80bf15be18ec48a96cb02fe0cfc2598a2101620074017849703560f640d888fb0b0a216c8a994411652194498d907683630d4c54241ab8046041408680eb1ca212cc51080b1003a125ca798c212b66205c3e381ab03622cfa018c3af006107de0118105021a03ac01784b303ee15f41d78f8f0b4616cc36a84e904e61c7a0fbc5a30046041408680eb003a12cc56f849703ee088c9c58229057a59d41398b552f821c7c6b08073087508a6111938b0b6604140fb84d9004604340178adf01e208a40028369174a149c38f88a8845307dc2d98023020a043405f80c1128a2e942938f9a844707dc01180bf01822b7c1148035128a09841118c5f07a1088e1149531044508a62d18023003a00bc15e864504e60e12111c5b3020a07dc2598023021a03ac05f80c1003a00bc56f80350c46251414c8ba50a4e1c7cbaa864712a21cb42bc41f78b56008c082810d01d602fc060801d005e12cc0fb8223055a155413786450e3e32c498d8950844707dc2d18023020a04340758adf2cea092c01a828b004604142d185b32cea245c56f803504960054086822283ef16cc2d18015004603040868105271607dcb3a824b286a245c111c1ff043e113a0ffc02f15be431a0fbd38b0b6616ac01180bf01820434082801d15be0ab42aa97c10c7e09bc30b8db11be65c7411441e9803a00bc1a74031806253cca2641af803a00bc3fb40db8966125c06d83a72276152c00e802f2c25069e374902c815f05a4057419995be0e02088c67d11e5036e0a78e49006307fc0d74023803a00c406d82b51efe036c15a84b3004600c40d3819918fa328c6538a6d0e360d841a58b7718c21ba4a2d811110763062088c01d15be038464d8f97022251ea0ccc1a701b60ad4018801d09662b7c24b81e901c207dc1de91752efa29cc67c8a67193e1ba464d82231f2e0664088c929022107de15581a683d312cc011849703d231dc63c8c0d0ace19b430741e9877a45d41c141a78966036c011800b17922f4c51f8bd916de38745e286650cda23cc5df40db8062007406d81a703d2195c7bf41e9834e036c018801d03d2063c7bf41e9834e036c259849703d253d469741e981b6069c018801d0f1d069e06d84b3092e069cbbd81f706ae0d041da8a99147a2aa45568a79243e4a2427181e883ef5dec2598497031e33ec5c68cff151607641a28cb3110233fc332866d11e630da0d3c1a706ae0aac06d41a781b60f0c32b84b3092e069c5428a8703ee1d5c8fc41f7950a159c32b8e3a834f036c1e186570966125c8ba977d14e62a940d38a211d1d069e332866d11e6295206dc4b3092e002c06d81f7034e1ab417082fb148629141b783b9243d0bee1ab8be92ea6076417bc8c90eae3872170cbef06ae292a0fbc00b1532194429441a781b637ac0188adf086d036e018801d098e3dfa018c4b3092e0cfc0fb86ef003a00bc01883d31daa3ff2018c0db095e069c00e802f15be00c438687072f4658d408384270032028c17083d72b4e3624b124031895e036c0fb800b067e00742598adf092e00d431d80310f420c941e982f707ea081c17d85be81b712bc0fb81a7067e007401784b315be125cb2a80050e1212fc388861b0c4218ec37780db0c82215c170880325fe040a06dc01d005e252c1e991ab0b7100c601880da83ef12cc0fb811b07d907de0fb818f07db00747e943d7803a00bc56f94a32f9a252a155c18f003a0f4c1e38f9283ef0cfc24b8df8834f0cfc2598adf092e219c35683ed034e063c08d94f50569069e56f88670d5a0db41b9833f0966125c0fb81a709be0ef415583d7102221e4a7c8aa5193e5d6c69644df867e007456f88670d5a0dcc1b681f7034e4e2c01784b3092e31dc67b84af19b619ac39c854b05c1069e24b927d034e139463c84df14bd139624b927d034e159c1e186fc834f159c24b815b151233f41e181d90e721d5c0d341f7892e13940fb815b29ea3402272c4b3092e34bc67d8ca3076a1ccc91e8c4f09c7199447941f7892e138c75981f719fd138e54594f514d907de24b81d91d6607da1f6c4b3092e002c26386ef18060fb4600927d17d90fb61f68be909be290a1f6c74507720fb226fc5670d761d6471d44c7801612cc24b865118050f966c083e51af1130601983f0897f001401a449fabde1a221e8cadf056618021afc65507a109163288d0083ef12bc670818f11e107a624b81df06ea159c52d41939dfa36fc2358edc824b0f2c9124121931a39fa06dcb8d14662e1c5c18b4d09ce0764335860e8063) (ReplayFast.packedGroup 6 0x2b7c00a8337067605a409782d4824f506c619410d9ef2360c7e88e2d1e2a3d8c99f8fd480a7106c02941098b62011c18a9156820b0d541ac81568083010404840f583ae4e9c409889710961edc40c924100fa0562078c1d1120e1f7c1df8459250103be2b8950681d72b7c00a842881c32b7c00a805f022902a60548a8319560d1463840dfa3920f6206ecdeb002a197c70c402595be009206dcead08ba3a7a057c04b0dd502ae27993628107091c084407181720572037c4d70906184c43a887710461f6c1f894151d3d01a67fd8a4880932b7c03440318406081410c80dc805f0aa412f4027802a2b7c5358c67017e030425f842904be265c03886072eb2059449b822e804b005408a40239f82005601784b3092e005401280310c16008c38281f7016246ac510850d1f9a044c0138d110606338c58e8a8319d222fc638402395be00543b3875f00624a5c4338f790156008c00a875f0062007456f8767252e219c037860b0966125c62f8cf92906020c29581990046007456f80150ece1d7c018929710ce01bc62f80830a5602ac194825b043e520c057802f0ba6104caa982310c16009424b80f100925b2c48f80ef1f9a1f0c0c683c8815f0ccc07a40ab81562b7c00a87670ebe00c494b886700de554c011802f096612bc06d81bf038e528c05780eb18be1bd439f846281b700c400a84af004601bc101824b0ebe2b7c3b3929710ce104caa9802f096656640fb80492d96242498d81e881572b7c00a87670ebe00c494b837080df2b7c00a87670ebe00c494b81b0806300543b3876300460074018806f01b6038408280df0156493453f8051029645b4094812728e6168c5f99584820b0dbc070c06f006200543b3875f15be1a64b798353034d036e0378031002a1d9c3af80db2de6179437488ee81b7008c3a7806f002a1d9c3af801d005e2b7c05586e90c760d0cb2e943d2e3651cc87640ab80de009401784b306e60d7472480db1f023dbc7bb850f0f2e207442087472d4101be0868adf002a1d8c3af806f006a227c018886b005e02ac07081051edd043656f80150ec61d7c0378035113e00c44358023040a1a8c1988a2f126e4e02082cadf002a1d8c3af806f006a227c0188023040a1d9c08283a10e3e1ffc4e2852707325994a3c4105802a00c4011806f15be21ac3b1875f006a227c05580e1020a392401780251ada007408682a3203e40746c6803d1fc5043601880150ec62b7ca3c8bf31ed9041600a80310046080c102806f15be21ac3b1875f006a227c05580e10e9e052c0948bf305ca3452070c02f18be1bcc10f85ac81572b7c03780350e3101be0188023040a009400a802f15be1a641a989370a820982018c0150ece1d8c56f803108b62312018c01515be00c434c8353034e2b7c00a80310d320d4c0c1868f064612cc3568a210db2125c1ae8157145643e49db889d156a28245c34031802a2b7c10984b3003a00bc2f4802315be125c1b9870101be1a3ca5082d32eea16ba012c023003a12cc56f849700de041408680eb004a02ac070813104c6060c1ae832302ae1a3cb488e49033e00c4a5086511ef61ae427a904c82630094011806f002a1a843b387630ebe0a8c14c918b0262037cb3d872307321bcc8b34131802a1d9c011806f05324894350802523160a8c0f680e1015604140868131017e03043b1875f003a00bc56f889f145e0984ac68399196216f409a864681c300940378105021a04c401180bf018200543508adf01c207b4513824b0672434419540e1804a02acbe78025015601bc082810d0262008c56f955304b6073419c40ab804a005435087670ec61d7c56f886706e65bcc8f5845a804b00543af8adf004a1c1c384862a804b00543b3802300de0304082810d026202ac36b875f0dce4e7c3508db70dd203ac3b1801d005e2b7caa98025053208144a3864705f607fc13040258dce1ba43b1875f08f6278c382802481570054350806f021a04143738db70ece1d7c9cf86e90dee008c0758763005e2b7c078836b068602ac9d98f0b1ede35d42e28f7d05f606ba055c023002a1d9c92681aa80df005435087670046007456f958b00de0384055924d059a4a541e7871f04de18142de85e5040a037c374863b1c25037e38f83cf15be219c1ae8f6c80df0e04037835d01bd01be0378adf0702219c0ba80150ec61d7c0178261113e0e0c37984af190d0e0e0179714870305d4037836f95be0054109c6e90c761c620bac01502ea1ba4384902d0c4e05d600e806f15be219cbe780150c16008cac594a30ece00bc259849701be317c67c852b29061bcc0ba8199855e099410941758496176c19a8f5f09a6459c53b864d27ca5ac206fc19900df0054350806f0e0a47aa037cadf002a1a84037802309ea037ca3c801d005e0d4c0ba836f06861ba41ae436f8ece1d8c3af889f04c65bcc2f286e9236a001c4c743538ece1d8c38383732316116a0bacadf002a1a8403784f502e901be3b387630da201bcb2687070dd2116c816425184a23de217dd0f72d610afe1e7871f1ca10aae5a182be84533034528813f15c5088eabe8820802b00540fbc01d005e5dca0d8c8672f9d06ae1e78d1482eb00740178d9481bf00740178890802b008c2598015079e0a74082810d02ea16cc2d180df0b6e1cbcacd891f036206ac20441b1879e))))) (q (q (q (ReplayFast.packedGroup 6 0x344ea41c7801a271a0e2c00d12d900a600a8028836300344cc41af801a26b20d5c00d134d069e0068968834b00344b8419f802a16f20ccc00d137106360068986830700344d2417b801a26ba0bac00d138105ae00689b282cb00344dd4159801a276a0abc00d130104de00689fe826b00344fe4131801a2772094c00d13c9049600689d0823300344db4115801a25aa088c00d137d03ae006898881c700344bd40e1801a25fa06fc00d13ad0376006898a81b300344b240c1801a282a05fc00d13790296006897280db00344ef4067801a279a01ac00d096900be00689e8804f00344e64025801a25e2011c00d13c100760068754802b43a4006c125014a01b40178135017e0034013806715be12fc01a8025003a042c01180152ee2046466482a501c20f3c14e85330352530a05fc02701b2019c00e8d251a5a2cf467b88d9193d0296006806d024a019c56f8035003a042c01180a50182178cbb8811907a6046c15d9076814b0054017806d014a0444071802513a602fc00683f500ce2b7c01a801d02161a6c34f83cd2ee2046408d8e511dae3fc483b82fd0c6503060368125005e003400a8adf097e0094aff894928da0302052c02706da0032013c02f001a2b7c03684bf006a009400a86cb018243fc27c8429080602940f680272bfd00be00e8023298a0034036802509320364058833f005e0da450085612a4e447a017c01515be319c006806d097e00940758035005e091c8e6936f085601342f190ff09f2130c01381a52d3d00be00e8023298a126406c800d15be01b401a8015005e03841b68561091a43fc28340d9801a2b7c03684bf006a009406e8067003a008c06c806d002a2b7c00684bf0852100c4658035014a2a9c00e80670046036400a8adf001a01b425f842908022a7436d8a85144200d4356833f2755029600680150149019e56f800d00da00d435684bf067e008c00a8125022a019c25288cd144610a4201813503a615a45438a9f0efe1de40528aaa80cf04540368067026a037c01184a519d5037e0948115001a2b7c03684bf002a10a420181310ad2003419f91e080cf04a408a800d15be01b425f80150852100c09880230ad212940338cfd11d2056a033c06d15be003401a8025067e0054246806726ce43fc06f8e72826304540928adf001a01b401a8023002a12944718b41014b37ec383870d0d961b240524129822a2b7c006806d006a1ab425f833f0046005409884a5085204d41fc8129166d04c63bb81d9022a2b7c006806d006a1ab401280b1067e15a4450877902f604fc0988135801a2b7c25f80152c7504c601184a51921045600e802301b2126401280b1298a158408a956682531ddc4494125801a2b7c03684bf006a009406ed42d018102fe0068adf00da12fc01a90ff0181022e34986c70f6501b60068373001a009406e8adf025202bc79a8137001a042c0928025025202bc156801515be29ac1b580bf064a01b4006836b064a04dc092801d004607140458f8c825304dc092800d06d6037400e802315be00543d0832502520714045842b041a5cd2094c0dd0f4252c4075412581ba003456f80150252049400287a1296210a2092c137004a0a7400a8adf14d600341b580dd079e04943d08131064a5aaa092c3cf025200341b5801515be04dc0128c67121e0a7453580e101ba04d419285fd29624c5c2ec8124826b2b7c79a413190560032094c00d06d6005456f8137004a0a74535816b29120c94abd412595be00542114119803a003456f8015000a11a42154115803a008c2b4849881bb139c0118323094a0074012832301622e1c51b8abd0efa5d82060cadf002a10aa00ec015003a5a3a039cb91156e2e644838b8280cf0aac8c1401dabd2003456f80151116001489986d0801b007400680671ef100760398adf0c4e098c56f8073002a0074885848c814b58d44a4408da1460d5c1bc40899ede3a7c11f8d7880e70fec00ec025018202fc03982991ef20034011801d2fa229ca00ec00d014a019c00a8adf14d6319c27e96a50112007404640a58046026e2b080d906ae5312046c0e1002a236c4cb82df1f35007600681ed01c2023400e802315be0054948891d14ee441c9d2854505c60fccb2682ec811b2b7c00a8533075e4a441f98a77011902260f6800d15be00542be87d9024a59d4376962b091901ce7bc800d00ce008c039977d094a0c8c56f823880e72b7c2a44067844e008a02bc5db0c51003656f8015022a015c56f8015084601cc02b804b003a57a40f681e115be0054b47920d08561d7c2fd85db001a319c08c809b24a624bc033837718ba14da02bc073041a01ccaf48adf002a015c04482a108510226af48adf002a319c906875f04a1015e56f8015022a005490687612d1e103c56f81e122a201cc2f38e971b5a15d402b91810b4e0982039c12900e62b7c0f08015026245449b7802503de098c633809b081e189caba91cd0a3a007426480a501820372039c025026204a40f781e100462b7c00a960d241a1d7c3b0967d026a098c04480bf06420464ba3892f0ff60f042dd91eb0e3e0f3c0398b2b14c2126c5344135802a078456f865f014a00540f0960d0ab104c609481e115be0054535837d29623bd407541299ef204c409a80152e1e0d44907875f2a7e04a209acadf04b504c656f84dc8253) (ReplayFast.packedGroup 6 0x1cbc0cf404789360562021c0d30f7900ee20189ce806335740358426802f031c004810b0255002601882310652031c1518009015600c4004861f0c4a189c1278259000a08c419480c705460a0412581ef02160cfc12d83eb009a4d8c20c840f013e3f043c280e705aa355c1729337079e0c548b38fab002e00ec4028d8480773f0479884a92249005e0f283d105be0d4455d8047114e10c424e839501ea3372004c10b00123f4c10981ef0496031c15183290062096c1f58093002e010c12f805504620a040858e2d00763a9c13d94d280770fac049825b0462031c151828104963a9c0378d711e8600ec225806080df031c14083eb01261f4c3f293fd065900ee01d93eb1ec607e47d6404384b6042c19f829f08361e1200bc2310502042c15b8073002e010c7048d3b1c3e38c421991128087010c7534061881a3f02021c27b007607f43e987e528d23d1a00bcf4b1c663ab47dd827b00762232004c031018e07bc085801700e63f4c15b824b1906031c1518ea70162092c063828105460ca4018823104be010c0308213104a114422e84d91f8200d46c18ba100123d0c36880a32f45002635684d707c607f43e987e5104a136422e846702160cfc31882670012024c04c809700de38bc56683d517b65bc4368406f9afe4494040817302e23752030c4d707c63a7c7a08d791c4a3e84bc181fd0c621f4c3f282670012026404b88c1010205cc0b882df1ba9010e19480c7054600c41188281049607bc02193c10d5250e42d98fcd229e3e644128ee6802f031c151803103de084c00b805500fe097a02acecd1185010e11880c7050207bc085833f1f463ab4412829f220250e412f401782163f4c030801700861ab406382a309ae0ca41f1803104620a041d0833f0ca22c0c60a81250ae61f7464f805504be084403781fd0fa61f543fa8871011638947d08f5d0c26165408f85990bde17b43b6953705b9022e228845d2c1e3f042568c8080df3a7c228845d2c1e3a8c23f8c808087031c151832927d5005e030803104620ca406382a30502092c109810b067e3854021801704be015623b829f0915005e08582311c2a010c1f18017045e17ac3288d8300dd005e70a823107420cfc18b8017079e0ae4a61965908ba194463c8b0300aa0492030c0c705460ca401880b100fe097c10896ed06d201840818ca7039a12a4045406184960f3ca6180c7054600c412f821302164e2c3689143069e4534074858b00c2083a045cca718322c1c0e680d30cda0b040e784ec80ff042c19f8477053e122c7564073849a167201ec3eb013e027412d80350af234ac24a4031804201cc0b78427007a031c045807306520a8c0b780310042092c0f7821300fe48fcbc686072962438c6dd8c6b03d610ac27a95b90a720f5c558858b201d01fe140810b04f631ac7ce86ad03e634ec70d807f1c6107ce41284d90f9235fc2188f1482df096c0b7810b081a56420b7c073004210a41f5809f013a096c018816f067634ac2bc416f87d600c402681b300e607bc109858b0b1255d41b98109a92e58440b74073807a00c40f780b10212096c0269363081e10647e080e705a615d4039849b0645042601e80c706520a8c055c00518d5022e06382a31d4d00f606382a31d4e00c40108329018e0a8c12581ef042600f404583eb03e6042469d915701560c6a0f9d3a90b6202ae05581f28213027414088830fa61fd408480ab1e6a07ce2ec804d248634f4a2f88ed0eca0a3c7b941098f4218b418b832504d1022e063828105460ca40109781007b00146c8403180420ca406382a30502092c0f7821302160cfc01e803104b60fac04e8ea701161ab4002942d09f21e8413d862d03d650e418b8acd03e600ec17e82010fa61fd49fe82d88117042c0568243046a04240458e3282133f4420c8fc108c2198a056d6151b09022e7f08f4b1b563eec78c86a5286100c6753810b015a491c85c860b000a34f40458030815b3f3c08584671fa5022e08497bb1a7a385201ec4e71f9d00c61d083e500623f847d18e33275a3ab2018cf37007a00c4056403d9f4a119c7ed403180623e7c01e8f648063139c2339169248e3d74b2983170115005600a8030801b00344b7427d802a09f21f5c00d2d350f2e00a83ca87b3005439043d7801a1e421e8c00d13d90f3600a84f68793003433a43c3802a110a1e0c0150a450ef600a879c875f003448141cb801a072a05ec00d01790e6600688d6825700340954385802a131215cc00d05710e0e00683f6870300549e741a1801a06821bec0150f310de6006855686e300341f5436f802a342a1b1c01508bd0d4e00689a886a30034393433b801a4cd219cc00d1bbd0cde00695d2866700345064331801a3312195c01511310ca600695c6864300347f94275801a09d218ac015262d0bee006899485db00341b142e5801a27ba171c01528c50b7e006965e85ab00546a242d3801a2672166c00d13850aee00a9722828b00340a242ab802a3cca154c00d24ad0a9600a8dfa853b00546cb425b801a59da128c01512b1092e006965a847f00544a34239801a567a113c00d2b01087e00695c0842700349b641ff802a334a0fbc015127907be00693a083db005448a40c3801a030a063c00d018d078e00681e283d300344bb41e1801a25f20ecc00d1361074e00689ca839b)) (q (ReplayFast.packedGroup 6 0x42c2ed9655057a004405792110846252c53e87ab0c821104256848122e21e0c0a34109815e095408585fb00ae15dc8b840e581ca595414b8fd506263e32072c0e9015e1c0a061c46b1b5d027e72c88d32e5203a423583a2813b0ab401ec2a31f1a04241538fd3007a04ac102813d0532012c15180b100c60d3c04e813902e1027602580c3013e02741098109007a04ac09e829905460ca42c585890e3e0ce43fc80e5073a0cbc47283930eca09b41de96f30a1905c62a580350af205246419291076619440e69447183105266518651193d04e60258329006a04e471282f9060a0c4c7ae8f6f1f4a55dc34f86eb04a60f0421383690e1a0ba4201873d142104e601a804b065204e40a4806307a9052618280630fed04e67e984510dd6094c23f8fb48213012c0318fc1054e3f4c74a803d807a3f0408482a71fa60a8c7c681390e820cca09cc13926ce3f3a09cc329021200f47e082a32f160cc201ec109081a00f409c407380e62a2a09cc419081a04f4084801d009604e41e08e11018504e620682a7027a136414c82a306520a040b8812b040a04f408484f923164e2c34d81cb228612ec7e741098096030c0848149083204ac102840d027a0a6402582a3054e0ca4140801f013e04e407a878102ee584415d953104e905dead1895d1f3504e60bb957702723e320bbc4d902e3142c24781708213052420c82a3027a012c19484ff0b1616240f780c304260e0c084828b06da0c9c8c84149854604f414c804b06523f04061809f0292163427f8f9b073a1d94b35978b05bd052609582a302923e6a095c20d025505ce7fd95f50e322aba095c04b054e04aa0b8ce592f0d05be0f68334827b0a9c02586cd0257018c48c411d83c620a207fc1f50e6a5dac2b240d181a203fa05dc53f1fa2090c11b8d6508a2358a04ccd7f1d4e1d447d6408d8c624fca045c08d2146105c54040638146030a02cc05900b64c5202ac61d0dc900fe01f9627037a59ccb1684d9029e513408587810002015479b8e79058e106435f84b72c7e1c4c38c8b29151633b436c833f0f69015615f84d92d265b4444790c92362178cb8c83d900aa09fc1cd403f89b2053ca26878100c600fc0458b79074e4b4438c8521297a003416186e3017223442bd82bf1b6a084c0f78d5d053a419a045c03f00c613640a7944d0f02000419f857b057e1cc404596d10e0e589404c80bb09225f240d985e30b9e498c0089689047602ac24484288177042c14680bb1aba109c00c828681771dac31e82db0416108204cd6d104264d9c67a80171ab9022e3898e790db21afc0178b29151633b405c87b5096e36d47e6825b24c500fe26c857b0f0200fc2568593037e186c310862709b2053ca268251057e02641d3834301161ba4b8c932881331884313870922e20dac0fb867d2e86154419e403f8c4e186c310854b09b2053ca268001007e026412880bb074e00148b88e7903221afc0178395165205dc54540bb85725dec1ad80a514362a0454380b902cd026626c857a80c713640a7944d089a018c310861b0af61b9c26c878104a20afc3b48195032239441e982f5062a1284b8c840f1b05018e22686e7029e042c3c092b92c7e5a4c2bd82bf0132018c07a95a32d12530c004823b0dc22bd414640638f021b9c15f9131089a042c1b592cd21fa111457a828d291a031c0049460807f06c45c1832106462ad406a866b039e20e45c64001838e2bdc0e7800118f202e40b38c7c800331e40e384a918de00fc03184ad2c5a00042ba944d1245018e63c8c7706e2018c606866d1c3a31f2031ca5f0dee047463e81c7179202ec63c865506e231dc79680630ace3874000885b00fa01e4848835f0cd21fb443183a105d62b3c14a411d86e231dc08586f718f2071c1408c7d0ca2159c70e920505ee19a4356811d04624b242b181fb048e3ab208ec37118ee159c63c865105ee1ab40e392050b86182c796885f0f4a217442587b71c3a19a4333875914be1dec496893116d201f487792bb016602dc0dc80d1023a31cc38c95c506d504760bc93f30a3100fe637839118ee056c63c81c714be0474a5b8b6910ba216442587ef007e0c5c1b68800807f2da46378c79038e315401f84532c8a303201fcc6f18aa22ec99695c518e500060b781c718f231f40008af725d21af4095400182de31d463c8c7d179205c460681c70176156c39286510ede12a44968c8304ca38e43c5817303ba29ec09e8ee900c6481417b885910b606dc06880cf0cce19a400085c314be213c3f688310a6212f48778295007e11ca0b9c4ad18ed05c60e380bb060d05be0e38c7918ea31bc1f7883710fa164463e408181aa02020b3c0d521a5052602f820321aa030a095cc63191a303203fd3cd0ed259ec139823e80cb1b2c364819f16aa07c48da933304de09cc095902d029208bc0328df30e3e01fa0a4c6cb26661b248da81f1033e2d54816825d04c2035c029894a82570f4c36586c92566067a078c55d01e101c60e78070823f1874110410386ca0a6a07ac3690d15018e3b8806281d3042c7e940df847a0e3a055c3c310ad02660b38384806700cc0a44097847a12c2049c2811811022e19f82c48103126c1cb407f9f0e3e4c22c8dca80e71944543406f8e3257d4177406b84c62eb2006c2cd001a0d5c1a280de80c31b9c0ff40558d36) (q (ReplayFast.packedGroup 6 0x3d4630834b294e45fc2a18045089a3212029c0010cda014c069962324aa194405c8b0680a707140e681d70ca20dd2022c6510246325201dc09d056100e60c9846d1ab5007e0f7814a803b044c66b84a30261003667e824501d1001e00e96ef1ef2007402a9577003a5bbc01c934d04ae021ca15869f007a17940298045021652f48ca941f000e0ac400693611bba01fc4e7803b0f0201aa006c95b128604bca069508800f0074b77941f2856014c02293e5000e4d84a84801f09f9001e01c8297003a507c0298065000e152c0064065803a4d34a1582572dde52f48ca80390d3e00f42f28053008a0dbc27e94d916f24f34032811f007601ae20a809b1f81003600e934d04ae5bbca0f919500721a7c01e8053021601d40068a75000e49fc0358a730aea5eccbd2894a80d715fc78381e3019a2e9202ac01d008a01549a54065833e10e401a955880ab00e401e801d0bca5bbc022810b010e092412b808300de023462f94bd232a1e0402a96510daa01ac03282b0811b031413e4083a906031453a406f8072095c1248231007a00742f296ef00a6042c03a827d297a03140068a7309563f0420a91d700de0ac4032800d2c9a02a434e84db1e0e0e3406a8f15112a3eb2037c249003a1794b77827d018a29cc1248257003a5bbc2f2803904fa52f414b82cb0742031400684ab007a014c0858075074a31642df854b0632487c1c68c1a80d72fcc1c083ce8073502400ec039003a44448b195f4803b01ac01c911122c61c6400e815a80d7014c9b480392222458c38c805b17ed00e6908806f00d6014c085807500421ad42b180831b0657d408985130192339c09a80392295020e00a8a4c80df2b240358f29008a1ad401093590ac605bc526406b808a020ca0b806f00d5020e035808300df0a5c90886b500dd020e0358053008a579c0108087040a09c4a84406b8d6a01ac029803d008a042c041850d22560084564820529b240841be408380d60114a0b406b80d61ad490887191592293496a919680d71ad4564805301420432031c05b0015017e66e849d0251016e140865f00be016c81d405f85020f4a02dc05b0652018a02dc06300b6002402f405b85024d7c7e9808d1cde016c7128fa51f060c4c15a405b80d6017c12382812222461c2ed85a304624d7c7e9808d011e020c69d8e311c362b4c02d8097069a398a047c2811b0e3f7c78d8f9500b6025c7318289056e508c7a640838f2e207c438881d07be01ac02f82470502461c2ed823126be3f4c06b82b5062641bc7868f3f0be639c4358937a80bf0a049af804b0106017c9888f3c81074f547e9833f01060234af9871901250236031828127ed020e4038063a7aa018a02cc05901a101ae01e918880d300acbd5406380565dca026c10b00562462024c329029e042c2828503219100b63c196f2805703a4026802b0092020c03480630b821924035846508b23f047da8fd509aa10347d58fcb1f5a1a442f88099005a01740478ea70bce50a488591ef1e2a38b41d881e7052e3d1c04a808c811f0a440474099883635fa047c1e50be217041a38751270a1f4a035c083009a01a46e9402b810601340348dd3010606cc01584ff23625f24026806900c61704324846508b23f042068ea7261e36446bf80991f6a3eb40f2939b0c9613541f085f129b61f4c3e88fcb01660ffa034d36700d5018e7e8804d810610647e084651ba601a49b3840f009a10647e0936b075e0024a78806303de039c16f40838106106404740838106023e7e084611f9d020e7e8808300d210347d68083009a106c32480ad011e3a9a056c28109264c440048282811f1924041841b04b602b40588fcf29b61d343a8915d08aa0754217815c8107020c6e940858226341c2128543026d01ae024806900120eba034c03d22150126035841b1f82104404295f50e3201247e98f7900d2024c225825b1f7a3ee47d3830b04820892042d6e900d701a40fa806a80d33a9c02980691f823f440858fd30d061c64afa80c1010a0ca4a2b40859ff62aaa034cfd100d23a6c75786f90e32106c891841c80d346c40428fd30e3257d40348dd301061c640428fd300a614047fd8aab0ca205ca034c0851fa6014c194803d012601a2041c46d1f9d007600e810b1fa6063c1da83d31f190076005801d02163f4ca45808f015e30241ac8f810d72020a057c08f02163f4ca45801d26521ba41cf809f978a1eb2047c01d067e042c7e9948b00161944041c1af0952150c7e084ad17e10076041801d011e0d4c0858fd302360cfca45913b0a961444194835302163f4c08d948b2276152c864408f82163f4c08d818f076a48c48db873b06650076041910b02160074004808f261e0d4a047c01d01060024885810b261e002c08580831fa6194419f8c02803b007423a910b021616e4194829306a63f0420c8fd508361034bef8f848107020c0858fd31b6602bc22b408382163f4c04f9697011e3024072910b010657d4514841921b60d4c7e040e581ca027cb4b810b1fa6042451481528213042c87640e5813e042c7e980af840e281c2b195f51811027e0858fd329e23f54885805f013d020eafa80a1140e09e431280ca8027004c22b805f01d23f540418f78813f43b4041c30d0e05004e04f80e50dd6004c12a810b0bb6595415e8a7d01060424375801304aa) (ReplayFast.packedGroup 6 0x7bc0858087007a003c3c0806b0056006442a804d04561e84050804b04650136007801d0f0200340f7802b0032456c0858087007a012c1b183cb11be49c2025c009009500662bd84d109c20062025c1ef00021c74a1d94810b51011e023805e803b042c00e84ad2f65010e06e8b2516522c6c0218b20803b042c006808702165ed4085843f087a00442d1912105cd00660988b1d0172044c0988ce919ae014c541400f8dce00343c0844d020e0132006c10b00f611340dd8019002200343c086e7001e46c402583871295003e03d844d03760034085806b001e008401f814f012d003e03d844d03760034373878100320044007810b00d60284310861b04a2215c3b4801d00524b341b582328053104c207914c803b186c3108b531ffe1334394400d857201ac006802921fa12dc02b83670039015e0478024803b015c030808302820072030ccff005e2d24670405781ba2c947778b1a803b15b435b884509de18444238129164a1ea43dd807d017203da00cc00f00f611340dd8061001a00a487e84cd0de6053400c840501220ae4085806b00ae36441fc93550826103c6c18dd9003a02c404a405786e6015c30195772be90186007809100f606ec08586e7029a018403986eb269629ba039c07b037601cc085800f01221b9c0a6801900d6024c209803f012f51342128120812b044c098866119ad024e08596732a9e14d48a64073a0920404b1f4019801e024403d81bb02164b3400c935906d601867e98ffb00e500a637b96b6803300a426782e2801f01ec0078019080e018496696b6811f2a1c50d8399002a2a02023c4a9008d0206017801519c101ee035807b02520dfc543407b80f60ae4035808100ea00bc5948ced00fa12a40af90f10f461e7c3d287b7106e03a404784250aea024cb168ce0812700bc06a921d085a48dc66381850f95023e0af82c88103042c0398fd280f70ae4085806b001a01ec040806b025249bc5438cff19d601f44cd407b801a042c047807b19fd023e035808188fa0202046c40b239a16ac8a780ba810f016ca458fd28107044c0988b4919ad0206545802f21b233b203fc725010101ee35c800080d72e34032c10b08fa0c8a021c0430b21018eaab8a42804f050c013405da7ca4bfc0b7405383aa059a013c02700c5011618f8887115648a2013c05b004d010e0d18886804f197c23e8a4a804b055c013802501b203c40524027804e0784021804501b2055c00083c503c21dbc02981e9014a4a34328881110f25432029c0d902ae0004021849703c215d4b3980a524920382022c4a501c5010e00080d902ae0f140f08043022a0294328924e8087055c06c81e1008619442b982fb014a0ae40da404381b207841cc86510ae619f407681e10ede0364641923304ca43840d240338d7e0002013c05b034d0056038912f24110006000802700661df40218065002a23f4b0f80372a260d2c34780f50869009e0198065008601140ad802710a2014a013c8170f4e020c00a80430066009c583807100f5014e032951302b600cc3be8043002a017403f4045802a042c0298033010e0e8438f804500d6088a043c8170f4e010c0198027002a021c5838f2f00e2152cb168c84810f00543c0881510f6010c019802703b6020c3288591036a2be42a59608810700cc93b80428067019402181db002a24e46538b03077e020c409881710961f1c3d3883d106a02e42b9933b016a24fc07781b702fe061c0c08c69022632643988575037615142a38c91096e10b4991815b2ce658b424b8c8101f211e423784710b9600ca041cca716060efc3b9961f008501fe57e844d15f101960328a6c80f70e44642406594d2010c93b8a1480bb076c1ee8813112e212c3db815f24825464265810326461ee402e80790c1a0ff42a6910480a70f1c1e982b5017a031c6f7404380a6049200ac0150086014e0858052802b00540008065008601ecb3183e9183101ee03d8043000223f482b806480f7005403281dd0086009c19f807b0eae19b42958c190712194446492050d5a062203dc06503ba010c70e8b0680df09740038260802b042c021800100de01fc7e9807b004e019416b8619067e0e843a0801500763184135834b069101fe000804300f601940138df900ca00042b384e706c229b203dc10b00de0194021800124b60e848bc8865103201ec035800100860ea401b834880f701ec0378043004e0194000913b067e005203dc07f00f6318203fc0650086009c000913b069629b403dc04300eb042c23e406f800201bc02d83aa80df010c02d81ab00ca0f1c92d406b84d600ea021c331000229a4032877f024a07740358c910b0e5d1442f886506461e946fc881902be1dfc09281dd067e29d403d8c15182e587c021819b160501ae035815b00ca1dfca5a88592e8a1fbc191806f067e29d4a6c816d00f6084460a91c5224e3202037cdf900c901ae7598065821605247e940558cda076c3be83db06ea0c0c40785c101e60dea00ac01504322ce47e04027895201540ad849700ca074c1989673039a00042ba80eb01e2009a032c1cd09b2042c0a2814f0ca239da02ac4a906620734085865100021bdc0e2821f01d607342b9955f217a34340e987250aea009a022c10b008a12a4029c47d0399011602982fb021611f406980010efa1bdc53688b916ee)))) (q (q (ReplayFast.packedGroup 6 0x40858fd3063a030a01bc00103ea5dfa019c001005f3e341878e2c805300ac085891908ee5dca00ec00500561b1400e40238f42005e00b8023001a075c191868f2456205c0328ac30646139c2548f2e802f042c00b4023801a0eb401281db147a0c8c45784e7095206d200acfd11afe0b3c7ce82470982037c78a400f802a008c0079511024e00dc0019538804700540078c35004630dc00086b9005230cc3b7816b14a214ac0ea938f185a06ec226802e801f00540b58c330952008c0938029186e1dbc52881d500022b8c007803f0d7a15cc1e280330192010c6a087c5185e20cc2ba8a5d246d00ce05c8573078a06b2017cc2f022e30a2014c0150451008e0118029002a294400a800102d622245714029802a30da011cc31002b005401195130002011425c8813112e011c014818d15de2bc479c8ae9089a21445724029802a008c017804500820594a8984b9102e1e9c40987fd03ae12a402680b7016600cc0258c1f00b200a2025c015004600bc0b280452a26150c0258c3a8067005400083b90065013600a8023005e059402295130a8630ec25484b9102e1e9c409800101f6068403c8077019e012c3eb802880970054011802f008a0104a8984b91026225c00095c518923ce40194029802a008c01789250082225c3fe9513000200a460f86dd02c2165c62782150df5011e00a80232a26011425c88170f4e1f1c01781d700020edc09f804702ca12a405c91e30341011e00a80450096011c088404b8046000400a9513008a23640258175189611342a18c3c809700049248044808f49dc6294041805e3132019c02f189d008e0008015008a14ac0128a5914b6194429640158066011401181db044648ac40a887b0096313c00a83c88067008c00080450c320b5c1dc835714b5008e011816503be05d4022802500024bdc40b88611e59008e01981750052008c313878101ea05ec00080410d5a58fc3898119004a1b8c11c818d02c6086c02681d921be5a240cc40418052008c07a817b00020d040ba818d116e0112019c04700a60594014802301ea05ec02080c902ea00cc0228001068206342b886510e85011e02383a10095011e02986f7008d014e1d080450c320104064818d0002476c01240418742014c02b804524b6159c02040578742014c0228029004605d42b384a5031a53cc954833f0d5a158a029c3a10dee01140148023008e03d40258175031a05ec32881d10ae601340cc85752ce6125c0da404d8ae6011432887251a1a0d2c012404b808a1df40ed84a92c3e205443d804b15e219442c881b502662b92025c0450efa587c40b87a7095249dc79780710a9658b461e4047874201140148c4f02ca2494490865103b612a424f8e8f0eae199c3348d9f0d660002022cc5115da295c05f922d0001010630c8174805f00bc0204043984e2b846118c2524ee0762020c04118a500be0208c3700863144255802e808705d4020d5950082044400080bf1e5a219440c894102d501060208c3500020ee48e340418082295c61984a71d6501060ee84ab000214ac3c687591c3900de02d8bc0805308c40068041005200dc52d9277142500de0858fd3008200340148023006e01f440b87a7095219448788af08083003401481db00b6008c0058c51000600ac3b98fd30042295c1b0807d07ba35e440b845d08d65c42017ceb314b500a602d80bf0306000c7e9865102e9008e5b18023064619440018fd28047016c5a3401181420042009c02b002653c2008c00100220aac017802900450046008862702163f4c01580411ff653c4364869d0d3e22bc0be97bd2429010619480298052004408582af0e9e053c2f085ae805f0aac000832900470044313810b1fa600ac7fd94f10e161c14b1a88af07aa1fdc04483091dcd0046313862122da186c31386210216008c00840298c4e032a008d67500560004890801300221c2cbd980ab2f69008e0158705003b004c00040199ef214ec000401786f23f4a006c10b002e003423e8128801b062c035807d001a286a00bc18b002e01aa006c18b00d6003400bc02f00fa2a2a006c00d002e1c540004017805e01d409440158ede12a43288573008900360068cfb00ea33da007c2d102d50036007800d00d60a1400b8019008600546808cf300ce01fc66f4015808e184404086511a4e221c43f87c70f4e203441a8879115a007405c8015039e0eec07e847319b201f40db87252bca065c2c18d5e803b05641f38022803304a45928cff19ba33c41f388530f4a01c200bc00f001a042c22684ad002e0a1403582b90032007417680dd00ce00bc0368227004600943088651271a1c94a8c8e03033a53bc3a4401d895237fc05c8b1f164e436450d401980d604a45438b2500fa02e40108d36802f12b40068285001e042c03580c7007a1a5c1f58337002e15ec22491432d763aa200bc1ef095a113415483eb066e10ac13b93530bae5e3a007c00d02161e04007801d03de084c00b84ad2c125834020857b0382006402582a907d610ac21193ff0051012e008966b01460f0401480e680335a041e682a511ea087200bc02b00320074109810b010e00f4007878100d6005c02580a1045a1e82025c06b001e00740858087007a006400b821306ee08cc15987ae802f084c0858017000a109c3d7808d1ab10066006801d0426) (ReplayFast.packedGroup 5 0x3732004c02d000a0124a4b80510056005c0108a6f0f42109c8e7851f025a107c08e4005800600b40158005008e00f40038023000210ac21391cf001200d401b40098006005c006835500610016002802b005a000c0238007007a002438696d12c9a109c215869d2ca212142bb82471ffd00260238007000600ac19f8005007a360c2158fd3006e12b400d40058056000c004842b000e00147e04009805a00bc0158009007a001c001803b0a12109c365870d00325ed425685750b16029a01dc4f500d100be004800309b200ac0008281120a5cb401d8f8d0056001c2138297005d00ee0038014805f005c1b58a6f0f420f5cbc6400989b200ac000802d0dee000c76f804d00960f8c1f8881f10e2011401f800900763fb40f885eb1c0e08c4017403f8056012c0018fd308d600fa022c0450006143448885b900125dd453b40298856109c962803500520472016c02d00a60cfc01182110006011c003803d290619b410f919f0fe620f4015842708560fe424b9267011612b401b4053805a0cfc011800106ba003c86e402380de008a016cf79005a000c015836d06e6011c003803d0cba080c02991dd2712054487e86f111663574292405386e6011c003802b005a000c7e982810da227c46c18014805b00b47bc4031808200f4876402d86e6011c102865d06da014cabb832b1ff2070c0df81690056111c0038df5006200b2029c003008e3f4c4f88373000e1364140802b002900de01b97b4800b001406d404d800a3aaa025c0051d3d011e0028ea6808b00147044041800a3a6a01fc0051b71003e10c800e8073041400640359ade258a019c00500720722014c10f006900662be8579006a0f0420182512c49001600080051ef20bc401f4005800a01240198000800b0004014801903ea38540028e74806700640fa82f2805300a400080190066012407f4033806600a60048041009200a40858001003207d47e9915508d64e62014c009008201240148001007e0bfc6c380410276171c02d833f000200fc17f82170092011408590c2808b381484f8465081a42ca020c00100324fa201fc0191ec500be021836a803300ac00c401b822619440424019803601240008019005d006e00080191f1a0c447ea401980321d3c1e94019803200fc0028041003650dc29780228037010400c803f000a1a7c01480432b460e2c68c801b1bea5892021c3250045010600c81f5007e0014014825f15ae06a40fa80050052097ca1c801b0d521a7cb128ac51be900fe00c803f005207d400b82332246175c00891ba807f006434f81f50052098c00891ea806f11fc01a4019806e002400c4037806e)) (q (ReplayFast.packedGroup 3 0x2c6f594a9000a1c6418b800f05c219b4023800722164fd42468ffb092e00945218a8d07720152002c003013e018a001c003000a011c965800900223de462f804f00b9000e0008005001200340098005001200442ed82a1000a0024008802b000609f4018400d800200140048011001a189400b94372f2d005e00080050012004a006c0050012004401c80408013001400e8046800b00140a7800500a2007c016800500121c64281802b00a20034003802926950036015800300650026002814f000a0ca4001800500560a040168009046213647e9800d000e576c0248427006e1e04b1f84ad10aa4522006c04b08d6) (q (ReplayFast.packedGroup 2 0x2c7ea80071c5a0c04001836b00863d8a001c00500060fea005c003041100260018206800f000c0aa4005800600140039655008d001e00180472216042c00396972ee5001e7e88003000200140858fd30b82011c885800700b638b40138014800b000c02d80050c4e1562002cf7900060004037821100b6) (ReplayFast.packedGroup 0 0x400280470012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31417 : (runProg 6 (evenMask 217) (s31417,get4 s31417 0) p31417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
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
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h76 h78 h88 h90 h96 h100 h102 h108 h120 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have good : Claims4 f s31417 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R (R Z7613 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z889,(R Z4891 u120 120),Z889,Z889⟩,⟨(R u100 Z1796 100),Z5413,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2633 113),(R (R Z7027 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3828,(R (R Z7749 u44 44) u108 108),(R Z165 u36 36)⟩,⟨Z1076,(R (R Z5004 u76 76) u96 96),Z1076,Z1076⟩,⟨Z2006,(R (R Z5563 u90 90) u120 120),Z2006,Z2006⟩,⟨Z2860,(R (R Z7174 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R Z379 u24 24),(R Z4258 u90 90),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1298,(R (R Z5111 u78 78) u90 90),Z1298,Z1298⟩,⟨Z2180,(R (R Z5752 u96 96) u126 126),Z2180,Z2180⟩,⟨(R Z3096 u44 44),Z7290,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4750 u76 76) u126 126),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1468 u31 31),Z5256,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R (R Z2475 u44 44) u47 47),(R (R Z6802 u24 24) u88 88),(R (R Z2475 u44 44) u47 47),(R (R Z2475 u44 44) u47 47)⟩,⟨(R u127 Z3296 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,Z7644,(R u65 Z29 65)⟩,⟨Z952,(R (R Z4917 u76 76) u78 78),Z952,Z952⟩,⟨(R (R u100 Z1865 100) u108 108),Z5441,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u100 Z2687 100),(R (R Z7083 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R (R Z7798 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1112,(R Z5047 u76 76),Z1112,Z1112⟩,⟨Z2039,(R Z5582 u90 90),Z2039,Z2039⟩,⟨(R u113 Z2952 113),(R (R Z7206 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4353,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1364 u31 31),(R (R Z5143 u78 78) u96 96),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2235,(R Z5850 u120 120),Z2235,Z2235⟩,⟨(R u63 Z3125 63),Z7333,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z690,Z4782,Z690,Z690⟩,⟨Z1500,Z5296,Z1500,Z1500⟩,⟨(R u113 Z2525 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3393,(R (R Z7528 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,Z7677,(R u65 Z62 65)⟩,⟨Z985,(R Z4939 u76 76),Z985,Z985⟩,⟨(R Z1920 u102 102),Z5490,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2743 113),Z7107,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z285,(R Z4062 u76 76),(R (R Z7846 u44 44) u108 108),Z285⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5071 u78 78),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2110,(R Z5659 u96 96),Z2110,Z2110⟩,⟨Z2986,Z7227,Z2986,Z2986⟩⟩,⟨⟨Z472,Z4444,Z472,Z472⟩,⟨Z1395,(R (R Z5190 u78 78) u120 120),Z1395,Z1395⟩,⟨(R Z2342 u111 111),Z6747,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3197,(R (R Z7401 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z744 79),(R Z4812 u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1517,(R Z5316 u96 96),Z1517,Z1517⟩,⟨(R u49 Z2542 49),Z6915,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,(R (R (R (R Z7547 u24 24) u44 44) u88 88) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R (R Z7707 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R Z1021 u88 88),(R (R Z4971 u76 76) u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z1938 38),(R (R Z5520 u90 90) u126 126),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R (R Z2804 u102 102) u126 126),Z7136,(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4164 u78 78),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1274,(R Z5090 u78 78),Z1274,Z1274⟩,⟨Z2144,(R (R Z5731 u96 96) u126 126),Z2144,Z2144⟩,⟨(R u63 Z3037 63),Z7255,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4663 u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1411,Z5215,Z1411,Z1411⟩,⟨(R u38 Z2359 38),Z6768,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3250 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4854 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5352 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2574 113),Z6974,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3501,(R (R Z7566 u24 24) u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R (R Z7624 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R Z912 u90 90),(R Z4900 u126 126),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1811,(R Z5417 u126 126),Z1811,Z1811⟩,⟨Z2645,(R (R Z7039 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨Z179,Z3832,(R (R Z7759 u44 44) u108 108),Z179⟩,⟨Z1085,(R (R Z5010 u76 76) u96 96),Z1085,Z1085⟩,⟨Z2015,(R Z5568 u90 90),Z2015,Z2015⟩,⟨(R Z2882 u24 24),Z7180,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z390,(R Z4270 u96 96),Z390,Z390⟩,⟨Z1302,(R (R Z5116 u78 78) u96 96),Z1302,Z1302⟩,⟨(R Z2184 u108 108),(R Z5825 u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3106,Z7305,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4754 u78 78) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1479,(R (R Z5265 u96 96) u120 120),Z1479,Z1479⟩,⟨Z2494,(R (R Z6813 u44 44) u108 108),Z2494,Z2494⟩,⟨Z3319,(R (R Z7515 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z7648,(R u65 Z34 65)⟩,⟨Z965,(R Z4921 u76 76),Z965,Z965⟩,⟨(R (R u100 Z1869 100) u108 108),(R Z5456 u96 96),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R Z2695 u120 120),(R (R Z7087 u24 24) u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R (R Z7811 u44 44) u108 108),(R u65 Z237 65)⟩,⟨Z1122,(R (R Z5053 u76 76) u126 126),Z1122,Z1122⟩,⟨(R u38 Z2046 38),(R (R Z5586 u90 90) u126 126),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2958 113),(R (R Z7211 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4366 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1371,(R (R (R Z5147 u78 78) u96 96) u126 126),Z1371,Z1371⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5865 u126 126),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u127 Z3162 127),Z7344,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,Z4795,Z694,Z694⟩,⟨Z1504,Z5301,Z1504,Z1504⟩,⟨(R u113 Z2529 113),Z6878,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,(R (R Z7532 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,Z7682,(R u65 Z66 65)⟩,⟨Z999,(R Z4950 u76 76),Z999,Z999⟩,⟨(R u38 Z1926 38),Z5495,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2753,(R (R Z7113 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4096 u76 76),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5075 u78 78),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2116,Z5689,Z2116,Z2116⟩,⟨Z2994,Z7234,Z2994,Z2994⟩⟩,⟨⟨Z484,(R Z4472 u96 96),Z484,Z484⟩,⟨Z1399,(R Z5194 u90 90),Z1399,Z1399⟩,⟨(R Z2347 u111 111),Z6752,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3201,(R (R Z7407 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4818 u90 90),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1525,(R (R Z5329 u90 90) u96 96),Z1525,Z1525⟩,⟨(R u49 Z2546 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R (R Z7551 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,Z7714,(R u65 Z126 65)⟩,⟨Z1048,(R (R (R Z4976 u76 76) u90 90) u120 120),Z1048,Z1048⟩,⟨(R u38 Z1942 38),(R (R Z5529 u90 90) u120 120),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2811 63),(R (R Z7153 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4198 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1283 u90 90),(R Z5096 u78 78),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2154,(R (R Z5737 u96 96) u126 126),Z2154,Z2154⟩,⟨(R u127 Z3051 127),Z7269,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4735 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1429,(R (R Z5224 u90 90) u96 96),Z1429,Z1429⟩,⟨(R u38 Z2363 38),(R (R Z6774 u44 44) u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7499 u24 24) u88 88),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4858 u96 96) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5369 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2593,Z6982,Z2593,Z2593⟩,⟨Z3521,Z7577,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7633,(R u65 Z20 65)⟩,⟨Z917,(R (R Z4905 u76 76) u78 78),Z917,Z917⟩,⟨(R u100 Z1848 100),(R Z5426 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2665,Z7044,Z2665,Z2665⟩⟩,⟨⟨(R Z188 u76 76),Z3854,Z7764,(R Z188 u76 76)⟩,⟨Z1095,(R Z5034 u76 76),Z1095,Z1095⟩,⟨(R Z2027 u111 111),(R (R Z5574 u90 90) u120 120),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u49 Z2920 49),Z7185,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4314 u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1306,(R Z5131 u78 78),Z1306,Z1306⟩,⟨(R Z2188 u108 108),(R Z5834 u126 126),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3115,(R (R Z7312 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z658 79),(R Z4764 u78 78),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1490,Z5287,Z1490,Z1490⟩,⟨(R (R Z2503 u108 108) u111 111),Z6822,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3324,(R (R Z7519 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,Z7660,(R u1 Z38 1)⟩,⟨Z970,(R Z4925 u76 76),Z970,Z970⟩,⟨Z1885,(R Z5460 u96 96),Z1885,Z1885⟩,⟨(R u49 Z2707 49),(R (R Z7092 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z247,Z3881,(R (R Z7825 u44 44) u108 108),Z247⟩,⟨(R Z1126 u88 88),(R Z5057 u78 78),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2065,(R Z5606 u96 96),Z2065,Z2065⟩,⟨Z2969,Z7215,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4379 u90 90) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,(R (R Z5175 u78 78) u120 120),Z1382,Z1382⟩,⟨(R Z2318 u47 47),(R (R Z5872 u120 120) u126 126),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3166 127),(R (R Z7365 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4801,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1509,(R Z5306 u126 126),Z1509,Z1509⟩,⟨(R u113 Z2533 113),Z6891,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,(R (R Z7537 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,Z7690,(R u65 Z70 65)⟩,⟨Z1006,(R (R Z4955 u76 76) u96 96),Z1006,Z1006⟩,⟨(R u38 Z1930 38),(R (R Z5507 u120 120) u126 126),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2767 38),(R (R Z7123 u44 44) u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4125 u78 78),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1181 u95 95),(R Z5081 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2131,Z5698,Z2131,Z2131⟩,⟨(R (R Z3014 u90 90) u126 126),(R (R Z7243 u44 44) u108 108),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4536 u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1403,Z5201,Z1403,Z1403⟩,⟨Z2351,Z6757,Z2351,Z2351⟩,⟨(R u63 Z3233 63),Z7449,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4823 u90 90) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R Z5335 u90 90),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨(R u49 Z2550 49),(R (R Z6952 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3467,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R (R Z7725 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1057,(R Z4984 u76 76),Z1057,Z1057⟩,⟨(R u38 Z1948 38),(R (R Z5535 u90 90) u96 96),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u63 Z2826 63),Z7162,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z353,Z4226,Z353,Z353⟩,⟨Z1290,(R (R Z5101 u78 78) u126 126),Z1290,Z1290⟩,⟨(R Z2162 u44 44),(R (R Z5744 u96 96) u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3062 127),(R (R Z7278 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z567,(R Z4739 u76 76),Z567,Z567⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5231 u90 90),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2367,(R (R Z6779 u24 24) u88 88),Z2367,Z2367⟩,⟨(R u63 Z3267 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4880 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1736 u36 36),(R Z5396 u126 126),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2597 49),Z6993,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3540,Z7586,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,Z7639,(R u65 Z24 65)⟩,⟨Z948,(R (R Z4909 u76 76) u78 78),Z948,Z948⟩,⟨(R u100 Z1856 100),(R (R Z5430 u90 90) u126 126),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2673 u36 36),Z7052,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z211 1),Z3861,Z7768,(R u1 Z211 1)⟩,⟨Z1108,(R Z5040 u76 76),Z1108,Z1108⟩,⟨(R u38 Z2032 38),(R (R Z5578 u90 90) u120 120),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2940 113),(R (R Z7202 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4328 u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1343,(R (R Z5137 u78 78) u126 126),Z1343,Z1343⟩,⟨(R (R Z2212 u44 44) u47 47),Z5841,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R Z3121 u108 108),(R (R Z7318 u24 24) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z677,(R Z4773 u96 96),Z677,Z677⟩,⟨(R Z1495 u95 95),(R Z5291 u126 126),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2515 49),Z6832,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,(R (R Z7523 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,Z7669,(R u1 Z42 1)⟩,⟨Z978,(R (R Z4934 u76 76) u120 120),Z978,Z978⟩,⟨Z1913,Z5481,Z1913,Z1913⟩,⟨(R u113 Z2732 113),Z7097,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3986,Z7839,(R u38 Z262 38)⟩,⟨Z1141,(R Z5066 u78 78),Z1141,Z1141⟩,⟨Z2096,Z5636,Z2096,Z2096⟩,⟨Z2978,Z7220,Z2978,Z2978⟩⟩,⟨⟨Z455,(R (R Z4409 u90 90) u120 120),Z455,Z455⟩,⟨(R Z1390 u95 95),(R Z5183 u78 78),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2328,Z6731,Z2328,Z2328⟩,⟨Z3188,Z7393,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z735 15),Z4808,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1513,(R Z5310 u120 120),Z1513,Z1513⟩,⟨(R u113 Z2537 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3437,(R (R Z7543 u24 24) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,Z7697,(R u1 Z90 1)⟩,⟨Z1016,(R Z4964 u76 76),Z1016,Z1016⟩,⟨(R u38 Z1934 38),(R Z5516 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R (R Z2800 u102 102) u120 120) u126 126),Z7131,(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R (R Z2800 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4134 u78 78) u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1256,(R (R Z5085 u78 78) u120 120),Z1256,Z1256⟩,⟨Z2136,(R Z5727 u96 96),Z2136,Z2136⟩,⟨Z3018,Z7247,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4550 u96 96) u126 126),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1407,Z5206,Z1407,Z1407⟩,⟨Z2355,Z6762,Z2355,Z2355⟩,⟨(R u63 Z3241 63),(R (R Z7489 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4836,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1629 u31 31),(R (R Z5339 u90 90) u126 126),(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨(R u113 Z2570 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3495,(R (R Z7562 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z152,Z3820,Z7729,Z152⟩,⟨Z1064,(R (R Z4990 u76 76) u126 126),Z1064,Z1064⟩,⟨(R Z1999 u47 47),(R (R (R Z5539 u90 90) u96 96) u120 120),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u127 Z2849 127),(R (R Z7166 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z375,Z4247,Z375,Z375⟩,⟨Z1294,(R (R Z5107 u78 78) u90 90),Z1294,Z1294⟩,⟨Z2170,(R Z5748 u96 96),Z2170,Z2170⟩,⟨Z3086,(R (R Z7286 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R Z587 u44 44),(R Z4746 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1455,(R Z5236 u96 96),Z1455,Z1455⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R Z6796 u24 24) u88 88),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3271 63),(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z885,Z4885,Z885,Z885⟩,⟨Z1765,(R Z5402 u126 126),Z1765,Z1765⟩,⟨(R u113 Z2622 113),(R (R Z7011 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3559,Z7596,Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7614,(R u1 Z4 1)⟩,⟨Z902,Z4894,Z902,Z902⟩,⟨(R u100 Z1797 100),(R Z5414 u126 126),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2634 113),(R (R Z7029 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z173,Z3829,(R (R Z7754 u44 44) u108 108),Z173⟩,⟨Z1081,(R (R Z5005 u76 76) u96 96),Z1081,Z1081⟩,⟨Z2007,(R Z5564 u90 90),Z2007,Z2007⟩,⟨Z2871,Z7176,Z2871,Z2871⟩⟩,⟨⟨Z380,(R Z4259 u90 90),Z380,Z380⟩,⟨Z1299,(R (R (R Z5112 u78 78) u90 90) u120 120),Z1299,Z1299⟩,⟨Z2181,Z5819,Z2181,Z2181⟩,⟨(R Z3097 u44 44),Z7291,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4751 u78 78),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1470 u31 31),(R Z5260 u96 96),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R Z2477 u44 44) u47 47),(R (R Z6803 u24 24) u88 88),(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R Z7512 u24 24) u88 88),(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,Z7645,(R u65 Z30 65)⟩,⟨Z960,(R (R (R Z4918 u76 76) u78 78) u120 120),Z960,Z960⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5443 u96 96),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2688,(R (R Z7084 u24 24) u88 88),Z2688,Z2688⟩⟩,⟨⟨(R u65 Z227 65),Z3868,Z7799,(R u65 Z227 65)⟩,⟨Z1119,(R (R Z5050 u76 76) u126 126),Z1119,Z1119⟩,⟨Z2040,(R (R Z5583 u90 90) u126 126),Z2040,Z2040⟩,⟨(R u113 Z2953 113),(R (R Z7207 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4354,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1366 u31 31),(R (R Z5144 u78 78) u96 96),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z5851 u120 120) u126 126),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u63 Z3126 63),Z7336,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z691,(R Z4783 u126 126),Z691,Z691⟩,⟨Z1501,(R Z5297 u126 126),Z1501,Z1501⟩,⟨(R u113 Z2526 113),Z6866,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3394,(R (R Z7529 u24 24) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3703,(R (R Z7678 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z986,(R (R Z4941 u76 76) u96 96),Z986,Z986⟩,⟨(R Z1922 u102 102),(R Z5491 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2744 113),Z7108,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4066 u76 76) u90 90),(R (R Z7848 u44 44) u108 108),(R (R Z295 u78 78) u102 102)⟩,⟨Z1167,(R (R Z5072 u78 78) u126 126),Z1167,Z1167⟩,⟨Z2112,(R (R Z5660 u96 96) u120 120),Z2112,Z2112⟩,⟨Z2989,Z7228,Z2989,Z2989⟩⟩,⟨⟨Z475,Z4450,Z475,Z475⟩,⟨Z1396,(R (R (R Z5191 u78 78) u120 120) u126 126),Z1396,Z1396⟩,⟨(R Z2343 u111 111),Z6748,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3198,(R (R Z7403 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z747 79),(R Z4813 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1518,Z5320,Z1518,Z1518⟩,⟨(R u49 Z2543 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3454,(R (R Z7548 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,Z7708,(R u65 Z116 65)⟩,⟨(R Z1022 u88 88),(R (R Z4972 u76 76) u90 90),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u38 Z1939 38),(R (R Z5521 u90 90) u96 96),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R (R Z2805 u102 102) u120 120) u126 126),Z7144,(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R (R Z2805 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4178 u78 78) u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1277,(R (R Z5091 u78 78) u96 96),Z1277,Z1277⟩,⟨Z2145,(R Z5734 u96 96),Z2145,Z2145⟩,⟨(R u127 Z3045 127),Z7256,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4672 u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1412,(R Z5221 u126 126),Z1412,Z1412⟩,⟨Z2360,Z6769,Z2360,Z2360⟩,⟨(R u127 Z3253 127),(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R Z4855 u96 96),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5356,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),Z6975,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3505,Z7567,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3602,(R (R Z7626 u44 44) u108 108),(R u1 Z12 1)⟩,⟨Z913,(R Z4901 u120 120),Z913,Z913⟩,⟨Z1817,(R Z5418 u90 90),Z1817,Z1817⟩,⟨Z2647,Z7040,Z2647,Z2647⟩⟩,⟨⟨(R u100 Z180 100),Z3842,(R (R Z7760 u44 44) u108 108),(R u100 Z180 100)⟩,⟨Z1086,(R (R (R Z5011 u76 76) u96 96) u126 126),Z1086,Z1086⟩,⟨Z2016,(R (R Z5569 u90 90) u120 120),Z2016,Z2016⟩,⟨(R Z2883 u24 24),Z7181,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z392,Z4294,Z392,Z392⟩,⟨Z1303,(R Z5120 u78 78),Z1303,Z1303⟩,⟨(R Z2185 u108 108),Z5828,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3108,(R (R Z7308 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z643,(R (R Z4757 u78 78) u96 96),Z643,Z643⟩,⟨Z1480,(R Z5266 u96 96),Z1480,Z1480⟩,⟨Z2495,Z6817,Z2495,Z2495⟩,⟨Z3320,(R (R Z7516 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3647,Z7649,Z35⟩,⟨Z966,(R Z4922 u76 76),Z966,Z966⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z5457 u96 96),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2700,(R (R Z7088 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z238 65),Z3878,Z7813,(R u65 Z238 65)⟩,⟨(R Z1123 u88 88),(R (R Z5054 u76 76) u120 120),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2050,(R Z5601 u96 96),Z2050,Z2050⟩,⟨Z2961,(R (R Z7212 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),(R Z4370 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1375,(R Z5168 u78 78),Z1375,Z1375⟩,⟨(R Z2241 u111 111),(R (R Z5867 u120 120) u126 126),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3163 127),Z7350,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,(R Z4796 u120 120),Z695,Z695⟩,⟨Z1505,(R Z5302 u126 126),Z1505,Z1505⟩,⟨(R u113 Z2530 113),Z6881,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,(R (R Z7533 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,Z7683,(R u65 Z67 65)⟩,⟨Z1000,(R (R Z4951 u76 76) u126 126),Z1000,Z1000⟩,⟨(R u38 Z1927 38),(R Z5498 u126 126),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u38 Z2756 38),Z7117,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4106 u76 76),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5076 u78 78),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2119,(R Z5690 u120 120),Z2119,Z2119⟩,⟨Z3005,Z7235,Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4524 u96 96),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1400,Z5195,Z1400,Z1400⟩,⟨Z2348,Z6753,Z2348,Z2348⟩,⟨Z3202,(R (R Z7409 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨Z758,(R Z4819 u90 90),Z758,Z758⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5332 u90 90),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u49 Z2547 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,Z7717,(R u65 Z127 65)⟩,⟨Z1051,(R (R Z4977 u76 76) u90 90),Z1051,Z1051⟩,⟨(R u38 Z1943 38),(R Z5530 u90 90),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2814 63),Z7157,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4202,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1285 u90 90),(R Z5098 u78 78),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2155,(R (R Z5740 u96 96) u120 120),Z2155,Z2155⟩,⟨(R u127 Z3056 127),(R (R Z7273 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4736 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5227 u90 90),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2364,Z6775,Z2364,Z2364⟩,⟨Z3264,(R (R Z7500 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4876,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5370 u96 96) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z6984,Z2594,Z2594⟩,⟨Z3522,Z7581,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,Z7635,(R u65 Z21 65)⟩,⟨Z922,(R (R Z4906 u76 76) u78 78),Z922,Z922⟩,⟨(R u100 Z1850 100),(R Z5427 u90 90),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2670 u36 36),Z7046,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z194,Z3858,Z7765,Z194⟩,⟨Z1096,(R (R Z5035 u76 76) u126 126),Z1096,Z1096⟩,⟨(R Z2028 u111 111),(R Z5575 u90 90),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u49 Z2921 49),Z7186,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z401,Z4318,Z401,Z401⟩,⟨Z1307,(R Z5134 u78 78),Z1307,Z1307⟩,⟨Z2189,(R Z5835 u120 120),Z2189,Z2189⟩,⟨(R Z3118 u108 108),(R (R Z7313 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4765 u78 78) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1492,Z5288,Z1492,Z1492⟩,⟨(R (R Z2505 u108 108) u111 111),(R (R Z6824 u44 44) u108 108),(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,⟨Z3325,(R (R Z7520 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,Z7663,(R u1 Z39 1)⟩,⟨Z972,(R (R Z4926 u76 76) u96 96),Z972,Z972⟩,⟨Z1886,(R (R Z5461 u96 96) u120 120),Z1886,Z1886⟩,⟨(R u49 Z2719 49),(R (R Z7093 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u38 Z251 38),Z3882,(R (R Z7826 u44 44) u108 108),(R u38 Z251 38)⟩,⟨Z1127,(R (R Z5059 u78 78) u90 90),Z1127,Z1127⟩,⟨(R u100 Z2074 100),(R (R Z5607 u96 96) u126 126),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2972,Z7216,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4380 u90 90) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1387,(R Z5176 u78 78),Z1387,Z1387⟩,⟨(R Z2319 u47 47),Z6713,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3175 u126 126),Z7375,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4802 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1510,(R Z5307 u120 120),Z1510,Z1510⟩,⟨(R u113 Z2534 113),Z6893,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R (R Z7539 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,(R (R Z7692 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z1010,(R Z4959 u76 76),Z1010,Z1010⟩,⟨(R u38 Z1931 38),(R Z5508 u126 126),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2768,Z7124,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z308 15),(R Z4126 u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,(R Z5082 u78 78),Z1235,Z1235⟩,⟨Z2133,(R Z5704 u126 126),Z2133,Z2133⟩,⟨(R Z3015 u90 90),Z7244,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4540 u96 96),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1404,Z5203,Z1404,Z1404⟩,⟨Z2352,(R (R Z6759 u44 44) u108 108),Z2352,Z2352⟩,⟨(R u63 Z3234 63),Z7470,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4824 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R Z5336 u90 90),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R u49 Z2551 49),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3797,(R (R Z7726 u44 44) u108 108),Z139⟩,⟨Z1058,(R Z4987 u76 76),Z1058,Z1058⟩,⟨(R u38 Z1950 38),(R (R Z5536 u90 90) u96 96),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2829,(R (R Z7163 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨Z360,Z4228,Z360,Z360⟩,⟨Z1291,(R (R Z5102 u78 78) u90 90),Z1291,Z1291⟩,⟨Z2167,(R Z5745 u96 96),Z2167,Z2167⟩,⟨(R u127 Z3063 127),(R (R Z7283 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z576,(R (R Z4740 u76 76) u96 96),Z576,Z576⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5232 u90 90) u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2368 38),(R (R Z6793 u24 24) u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3268 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4881,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1752 100),Z5399,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2598 49),(R (R Z6996 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3542,Z7587,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7640,(R u65 Z25 65)⟩,⟨Z949,(R (R (R Z4910 u76 76) u78 78) u96 96),Z949,Z949⟩,⟨(R u100 Z1857 100),(R Z5432 u96 96),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u100 Z2681 100),(R (R Z7054 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3862,(R (R Z7787 u44 44) u108 108),(R u1 Z213 1)⟩,⟨Z1109,(R (R Z5041 u76 76) u126 126),Z1109,Z1109⟩,⟨(R u38 Z2033 38),(R Z5579 u90 90),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2943 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z405 u88 88),Z4341,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1355,(R (R Z5140 u78 78) u96 96),Z1355,Z1355⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z5847 u120 120),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R Z3122 u108 108),(R (R Z7319 u24 24) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z679,Z4776,Z679,Z679⟩,⟨(R Z1496 u95 95),Z5292,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2519 49),(R (R Z6834 u44 44) u108 108),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3357,(R (R Z7524 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,Z7671,(R u1 Z43 1)⟩,⟨Z979,(R Z4935 u76 76),Z979,Z979⟩,⟨Z1917,Z5484,Z1917,Z1917⟩,⟨(R u113 Z2733 113),Z7098,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4008 u96 96),(R (R Z7843 u44 44) u108 108),(R u38 Z263 38)⟩,⟨Z1142,(R Z5067 u78 78),Z1142,Z1142⟩,⟨Z2099,(R Z5650 u120 120),Z2099,Z2099⟩,⟨Z2981,(R (R Z7222 u44 44) u108 108),Z2981,Z2981⟩⟩,⟨⟨Z459,(R (R Z4418 u90 90) u126 126),Z459,Z459⟩,⟨(R Z1392 u95 95),(R (R Z5186 u78 78) u126 126),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2329,(R (R Z6734 u24 24) u88 88),Z2329,Z2329⟩,⟨Z3194,Z7395,Z3194,Z3194⟩⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4809,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1514,(R (R Z5311 u120 120) u126 126),Z1514,Z1514⟩,⟨(R u113 Z2538 113),Z6907,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3439,(R (R Z7544 u24 24) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,Z7698,(R u1 Z91 1)⟩,⟨(R Z1017 u88 88),(R (R Z4965 u76 76) u126 126),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u38 Z1935 38),(R Z5517 u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R Z2801 u120 120) u126 126),(R (R Z7132 u44 44) u108 108),(R (R Z2801 u120 120) u126 126),(R (R Z2801 u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4138 u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1259,(R Z5086 u78 78),Z1259,Z1259⟩,⟨Z2141,(R Z5728 u96 96),Z2141,Z2141⟩,⟨(R u63 Z3024 63),(R (R Z7252 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4552 u96 96) u126 126),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1408,(R Z5207 u126 126),Z1408,Z1408⟩,⟨(R u38 Z2356 38),Z6763,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7490 u24 24) u88 88),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4851 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1630 u24 24) u31 31),(R Z5341 u96 96),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u113 Z2571 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3496,(R (R Z7563 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z153,Z3823,(R (R Z7743 u44 44) u108 108),Z153⟩,⟨Z1072,(R (R Z4991 u76 76) u96 96),Z1072,Z1072⟩,⟨(R Z2001 u47 47),(R (R Z5540 u90 90) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z2850 127),Z7168,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4250 u126 126),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1295,(R (R Z5108 u78 78) u90 90),Z1295,Z1295⟩,⟨Z2171,(R (R Z5749 u96 96) u126 126),Z2171,Z2171⟩,⟨Z3093,Z7287,Z3093,Z3093⟩⟩,⟨⟨(R Z588 u44 44),(R Z4747 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1464,Z5240,Z1464,Z1464⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R Z6798 u24 24) u88 88),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3272 63),(R (R Z7508 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z886,(R Z4886 u120 120),Z886,Z886⟩,⟨Z1782,(R Z5405 u120 120),Z1782,Z1782⟩,⟨(R u113 Z2623 113),Z7012,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3572,(R (R Z7600 u44 44) u108 108),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R (R Z7618 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z903,(R Z4897 u126 126),Z903,Z903⟩,⟨(R u100 Z1799 100),(R Z5415 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2635 113),(R (R Z7030 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3830,Z7755,(R u100 Z174 100)⟩,⟨Z1082,(R (R Z5008 u76 76) u96 96),Z1082,Z1082⟩,⟨Z2009,(R (R Z5565 u90 90) u126 126),Z2009,Z2009⟩,⟨Z2880,Z7177,Z2880,Z2880⟩⟩,⟨⟨Z383,Z4262,Z383,Z383⟩,⟨Z1300,(R (R Z5113 u78 78) u90 90),Z1300,Z1300⟩,⟨Z2182,(R Z5820 u120 120),Z2182,Z2182⟩,⟨Z3099,Z7292,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z621 15),(R Z4752 u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1471 u31 31),(R Z5261 u96 96),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2478 u47 47),(R (R Z6804 u24 24) u88 88),(R Z2478 u47 47),(R Z2478 u47 47)⟩,⟨Z3317,(R (R Z7513 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,Z7646,(R u65 Z31 65)⟩,⟨Z961,(R (R Z4919 u76 76) u78 78),Z961,Z961⟩,⟨(R u100 Z1867 100),(R Z5451 u120 120),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2689 100),(R (R Z7085 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R (R Z7808 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1120,(R (R Z5051 u76 76) u120 120),Z1120,Z1120⟩,⟨(R u38 Z2044 38),(R (R Z5584 u90 90) u120 120),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2955 113),(R (R Z7208 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4355,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1369,(R (R (R Z5145 u78 78) u96 96) u120 120),Z1369,Z1369⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z5857 u120 120),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u63 Z3127 63),(R (R Z7338 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z692,Z4784,Z692,Z692⟩,⟨Z1502,Z5298,Z1502,Z1502⟩,⟨(R u113 Z2527 113),(R (R Z6874 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R (R Z7530 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R (R Z7680 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z990,(R Z4948 u76 76),Z990,Z990⟩,⟨Z1923,Z5492,Z1923,Z1923⟩,⟨(R u113 Z2745 113),Z7111,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4070 u76 76),Z7852,(R Z296 u102 102)⟩,⟨Z1168,(R Z5073 u78 78),Z1168,Z1168⟩,⟨Z2113,(R Z5661 u96 96),Z2113,Z2113⟩,⟨Z2990,Z7231,Z2990,Z2990⟩⟩,⟨⟨Z478,(R Z4466 u126 126),Z478,Z478⟩,⟨Z1397,(R (R Z5192 u78 78) u126 126),Z1397,Z1397⟩,⟨(R Z2344 u111 111),(R (R Z6750 u24 24) u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3199,(R (R Z7404 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z748 79),(R Z4814 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1519,(R Z5327 u90 90),Z1519,Z1519⟩,⟨(R u49 Z2544 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3455,(R (R Z7549 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,Z7710,(R u65 Z117 65)⟩,⟨Z1023,(R (R Z4974 u76 76) u90 90),Z1023,Z1023⟩,⟨(R u38 Z1940 38),(R Z5525 u90 90),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2806,Z7148,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4186 u78 78) u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1280,(R Z5094 u78 78),Z1280,Z1280⟩,⟨Z2146,(R (R Z5735 u96 96) u120 120),Z2146,Z2146⟩,⟨(R u127 Z3049 127),Z7264,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4733 u76 76) u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1413,(R Z5222 u90 90),Z1413,Z1413⟩,⟨Z2361,Z6771,Z2361,Z2361⟩,⟨(R u127 Z3254 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4856 u96 96) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5362 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2576 113),Z6978,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3517,Z7571,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7629,(R u1 Z18 1)⟩,⟨(R Z914 u90 90),(R (R Z4902 u120 120) u126 126),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u100 Z1845 100),(R (R Z5420 u90 90) u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2652,Z7042,Z2652,Z2652⟩⟩,⟨⟨(R u100 Z183 100),Z3847,(R (R Z7761 u44 44) u108 108),(R u100 Z183 100)⟩,⟨Z1093,(R Z5032 u76 76),Z1093,Z1093⟩,⟨(R Z2024 u111 111),(R Z5570 u90 90),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2884 u24 24),(R (R Z7183 u44 44) u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z394,(R Z4302 u120 120),Z394,Z394⟩,⟨Z1304,(R (R Z5126 u78 78) u126 126),Z1304,Z1304⟩,⟨(R Z2186 u108 108),(R Z5832 u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3110,(R (R Z7309 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z656 79),(R Z4760 u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1482,(R (R Z5267 u96 96) u126 126),Z1482,Z1482⟩,⟨(R (R Z2501 u108 108) u111 111),Z6818,(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,⟨Z3321,(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z7650,(R u1 Z36 1)⟩,⟨Z967,(R (R Z4923 u76 76) u90 90),Z967,Z967⟩,⟨Z1871,(R Z5458 u96 96),Z1871,Z1871⟩,⟨(R u49 Z2701 49),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,Z7819,(R u65 Z239 65)⟩,⟨(R Z1124 u88 88),(R (R (R Z5055 u76 76) u120 120) u126 126),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u100 Z2061 100),(R Z5604 u96 96),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2965,(R (R Z7213 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4377 u90 90) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,(R (R Z5169 u78 78) u120 120),Z1376,Z1376⟩,⟨Z2295,(R Z5869 u120 120),Z2295,Z2295⟩,⟨(R u127 Z3164 127),Z7351,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z696,(R Z4798 u126 126),Z696,Z696⟩,⟨Z1506,Z5303,Z1506,Z1506⟩,⟨(R u113 Z2531 113),Z6884,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3413,(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,Z7687,(R u65 Z68 65)⟩,⟨Z1004,(R (R Z4952 u76 76) u90 90),Z1004,Z1004⟩,⟨(R u38 Z1928 38),Z5504,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2764,Z7120,Z2764,Z2764⟩⟩,⟨⟨Z300,(R (R Z4110 u76 76) u120 120),Z300,Z300⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5077 u78 78) u96 96),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2121,Z5691,Z2121,Z2121⟩,⟨(R Z3012 u126 126),Z7237,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4532 u96 96),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1401,(R Z5197 u96 96),Z1401,Z1401⟩,⟨Z2349,Z6754,Z2349,Z2349⟩,⟨Z3203,(R (R Z7410 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z759 15),(R Z4821 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R Z5333 u90 90),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨(R u49 Z2548 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3464,(R (R Z7556 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R (R Z7723 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z1052,(R (R (R Z4978 u76 76) u90 90) u126 126),Z1052,Z1052⟩,⟨(R u38 Z1944 38),(R (R Z5531 u90 90) u126 126),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2815 63),(R (R Z7158 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4206,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1286 u90 90),(R (R Z5099 u78 78) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2156,(R (R Z5742 u96 96) u126 126),Z2156,Z2156⟩,⟨(R u127 Z3057 127),Z7275,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4737 u76 76) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5228 u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2365 38),Z6776,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3265 63),(R (R Z7501 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4877,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5371 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),(R (R Z6987 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3528,(R (R Z7583 u44 44) u108 108),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,Z7636,(R u65 Z22 65)⟩,⟨Z940,(R (R (R Z4907 u76 76) u78 78) u90 90),Z940,Z940⟩,⟨(R u100 Z1851 100),(R (R Z5428 u90 90) u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2671 u36 36),(R (R Z7048 u44 44) u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z200 1),Z3859,Z7766,(R u1 Z200 1)⟩,⟨(R Z1099 u24 24),(R Z5038 u76 76),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R Z2029 u111 111),(R (R Z5576 u90 90) u126 126),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u49 Z2927 49),(R (R Z7188 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z402 u88 88),Z4322,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1308,(R (R Z5135 u78 78) u120 120),Z1308,Z1308⟩,⟨Z2204,(R (R Z5836 u120 120) u126 126),Z2204,Z2204⟩,⟨Z3119,(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4767 u78 78) u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1493,(R Z5289 u120 120),Z1493,Z1493⟩,⟨(R u49 Z2509 49),Z6825,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,(R (R Z7521 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,Z7665,(R u1 Z40 1)⟩,⟨Z973,(R Z4930 u76 76),Z973,Z973⟩,⟨Z1891,(R Z5462 u96 96),Z1891,Z1891⟩,⟨(R u113 Z2727 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3885,(R (R Z7833 u44 44) u108 108),(R u38 Z256 38)⟩,⟨(R Z1128 u88 88),(R (R Z5062 u78 78) u96 96),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R (R Z2080 u102 102) u120 120),Z5634,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2976,Z7217,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z450 65),(R Z4394 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1388 u95 95),(R (R Z5177 u78 78) u126 126),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2326,Z6714,Z2326,Z2326⟩,⟨Z3182,Z7380,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z731 15),Z4806,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1511,Z5308,Z1511,Z1511⟩,⟨(R u113 Z2535 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3432,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z87,Z3739,Z7693,Z87⟩,⟨Z1011,(R Z4962 u76 76),Z1011,Z1011⟩,⟨(R u38 Z1932 38),(R (R Z5510 u90 90) u96 96),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2769 38),Z7127,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4127 u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1236,(R Z5083 u78 78),Z1236,Z1236⟩,⟨Z2134,(R Z5707 u126 126),Z2134,Z2134⟩,⟨(R (R Z3016 u90 90) u126 126),Z7245,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z4544 u96 96) u120 120),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1405,Z5204,Z1405,Z1405⟩,⟨(R u38 Z2353 38),Z6760,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3237 63),(R (R Z7479 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4825 u90 90) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1627 u24 24) u31 31),(R (R Z5337 u90 90) u120 120),(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨(R u113 Z2568 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3489,(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3799,Z7727,Z141⟩,⟨Z1059,(R (R Z4988 u76 76) u120 120),Z1059,Z1059⟩,⟨Z1977,(R (R Z5537 u90 90) u96 96),Z1977,Z1977⟩,⟨(R u127 Z2846 127),(R (R Z7164 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z366,Z4234,Z366,Z366⟩,⟨Z1292,(R (R Z5103 u78 78) u90 90),Z1292,Z1292⟩,⟨Z2168,(R (R Z5746 u96 96) u126 126),Z2168,Z2168⟩,⟨Z3068,(R (R Z7284 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨Z579,(R Z4743 u76 76),Z579,Z579⟩,⟨Z1447,(R Z5233 u90 90),Z1447,Z1447⟩,⟨Z2375,(R (R Z6794 u24 24) u88 88),Z2375,Z2375⟩,⟨(R u63 Z3269 63),(R (R Z7505 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z864,(R Z4882 u126 126),Z864,Z864⟩,⟨(R u100 Z1753 100),(R Z5400 u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2610 49),Z6997,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,(R (R Z7592 u44 44) u108 108),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7641,(R u65 Z26 65)⟩,⟨Z950,(R (R Z4914 u76 76) u78 78),Z950,Z950⟩,⟨(R u100 Z1860 100),Z5436,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2682,Z7066,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z221 65),Z3863,(R (R Z7789 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1110,(R Z5043 u76 76),Z1110,Z1110⟩,⟨(R u38 Z2034 38),(R (R Z5580 u90 90) u126 126),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2946 113),(R (R Z7204 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4343,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1356,(R (R Z5141 u78 78) u96 96),Z1356,Z1356⟩,⟨Z2229,Z5848,Z2229,Z2229⟩,⟨(R Z3123 u108 108),Z7321,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z688,Z4780,Z688,Z688⟩,⟨(R Z1497 u95 95),Z5294,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2522 49),Z6835,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3359,(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,Z7672,(R u1 Z44 1)⟩,⟨Z980,(R (R Z4936 u76 76) u126 126),Z980,Z980⟩,⟨(R Z1918 u102 102),(R Z5487 u126 126),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2738 113),(R (R Z7102 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4058 u76 76),(R (R Z7844 u44 44) u108 108),(R u38 Z267 38)⟩,⟨Z1148,(R Z5069 u78 78),Z1148,Z1148⟩,⟨Z2102,(R Z5655 u96 96),Z2102,Z2102⟩,⟨Z2983,Z7223,Z2983,Z2983⟩⟩,⟨⟨Z470,(R Z4426 u96 96),Z470,Z470⟩,⟨(R Z1393 u95 95),(R (R Z5187 u78 78) u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2330,Z6735,Z2330,Z2330⟩,⟨Z3195,(R (R Z7399 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z742 79),(R Z4810 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1515,(R Z5312 u126 126),Z1515,Z1515⟩,⟨(R u113 Z2540 113),(R (R Z6912 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3445,(R (R Z7545 u24 24) u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R (R Z7700 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R Z1018 u88 88),(R (R Z4966 u76 76) u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u38 Z1936 38),(R (R Z5518 u90 90) u120 120),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7133,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4146 u78 78) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1260,(R (R Z5087 u78 78) u126 126),Z1260,Z1260⟩,⟨Z2142,(R (R Z5729 u96 96) u120 120),Z2142,Z2142⟩,⟨(R u63 Z3025 63),Z7253,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4652,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1409,(R Z5208 u90 90),Z1409,Z1409⟩,⟨(R u38 Z2357 38),(R (R Z6765 u24 24) u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3248 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4852 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1631 u24 24) u31 31),Z5345,(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u113 Z2572 113),Z6971,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3498,(R (R Z7564 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z158,Z3826,Z7744,Z158⟩,⟨Z1074,(R (R Z4999 u76 76) u120 120),Z1074,Z1074⟩,⟨(R Z2002 u47 47),(R (R (R Z5541 u90 90) u96 96) u126 126),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z2852 127),Z7169,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4254,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1296,(R (R Z5109 u78 78) u90 90),Z1296,Z1296⟩,⟨Z2172,(R (R Z5750 u96 96) u120 120),Z2172,Z2172⟩,⟨(R Z3094 u44 44),Z7288,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4748 u76 76) u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1465,Z5245,Z1465,Z1465⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R Z6799 u24 24) u88 88),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3273 63),(R (R Z7509 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z887,Z4887,Z887,Z887⟩,⟨(R Z1788 u36 36),(R Z5409 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2624 113),Z7014,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3575,Z7604,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,(R (R Z7623 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R Z911 u90 90),(R Z4898 u120 120),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u100 Z1800 100),(R (R Z5416 u120 120) u126 126),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2636 113),Z7032,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3831,Z7758,(R u100 Z177 100)⟩,⟨Z1083,(R (R (R Z5009 u76 76) u96 96) u120 120),Z1083,Z1083⟩,⟨Z2010,(R Z5567 u90 90),Z2010,Z2010⟩,⟨(R Z2881 u24 24),Z7178,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z386,Z4266,Z386,Z386⟩,⟨Z1301,(R (R (R Z5114 u78 78) u90 90) u126 126),Z1301,Z1301⟩,⟨(R Z2183 u108 108),(R Z5822 u126 126),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3101,Z7296,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z622 15),(R Z4753 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1478,(R Z5264 u96 96),Z1478,Z1478⟩,⟨(R (R Z2479 u44 44) u47 47),(R (R Z6805 u24 24) u88 88),(R (R Z2479 u44 44) u47 47),(R (R Z2479 u44 44) u47 47)⟩,⟨Z3318,(R (R Z7514 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R (R Z7647 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z964,(R (R (R Z4920 u76 76) u78 78) u126 126),Z964,Z964⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5453 u126 126),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u100 Z2693 100),(R (R Z7086 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R (R Z7810 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1121,(R Z5052 u76 76),Z1121,Z1121⟩,⟨(R u38 Z2045 38),(R (R (R Z5585 u90 90) u120 120) u126 126),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2956 113),(R (R (R (R Z7210 u24 24) u44 44) u88 88) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4358 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,(R (R Z5146 u78 78) u96 96),Z1370,Z1370⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z5863 u120 120),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3128 63),Z7340,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z693,(R Z4785 u90 90),Z693,Z693⟩,⟨Z1503,(R Z5300 u120 120),Z1503,Z1503⟩,⟨(R u113 Z2528 113),(R (R Z6876 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R (R Z7531 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R (R Z7681 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z998,(R (R Z4949 u76 76) u120 120),Z998,Z998⟩,⟨(R u38 Z1925 38),(R Z5493 u126 126),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2750,Z7112,Z2750,Z2750⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4078 u76 76) u96 96),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1174,(R (R Z5074 u78 78) u90 90),Z1174,Z1174⟩,⟨Z2115,(R (R Z5662 u96 96) u126 126),Z2115,Z2115⟩,⟨Z2991,(R (R Z7233 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨Z483,(R Z4470 u96 96),Z483,Z483⟩,⟨Z1398,Z5193,Z1398,Z1398⟩,⟨(R Z2345 u111 111),Z6751,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3200,(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4815 u90 90) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1520,(R Z5328 u90 90),Z1520,Z1520⟩,⟨(R u49 Z2545 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,(R (R Z7550 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R (R Z7713 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1046,(R (R Z4975 u76 76) u90 90),Z1046,Z1046⟩,⟨(R u38 Z1941 38),(R Z5528 u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2808 63),Z7150,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4190,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),(R Z5095 u78 78),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2153,(R Z5736 u96 96),Z2153,Z2153⟩,⟨(R u127 Z3050 127),(R (R Z7267 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4734 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1414,(R Z5223 u90 90),Z1414,Z1414⟩,⟨(R u38 Z2362 38),Z6772,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3257 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4857 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5366 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2577 113),Z6980,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3519,(R (R Z7573 u44 44) u108 108),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z7631,(R u65 Z19 65)⟩,⟨(R Z915 u90 90),(R (R Z4904 u76 76) u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1847 100),(R Z5424 u90 90),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2658,Z7043,Z2658,Z2658⟩⟩,⟨⟨(R u100 Z186 100),Z3848,(R (R Z7762 u44 44) u108 108),(R u100 Z186 100)⟩,⟨Z1094,(R (R Z5033 u76 76) u120 120),Z1094,Z1094⟩,⟨(R Z2025 u111 111),(R (R Z5571 u90 90) u126 126),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2885 u24 24),Z7184,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z397,(R Z4310 u126 126),Z397,Z397⟩,⟨Z1305,(R (R Z5127 u78 78) u96 96),Z1305,Z1305⟩,⟨Z2187,Z5833,Z2187,Z2187⟩,⟨Z3112,(R (R Z7310 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z657 79),(R Z4761 u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1483,Z5285,Z1483,Z1483⟩,⟨(R (R Z2502 u108 108) u111 111),Z6819,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨Z3323,(R (R Z7518 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,Z7651,(R u1 Z37 1)⟩,⟨Z969,(R Z4924 u76 76),Z969,Z969⟩,⟨(R u38 Z1873 38),(R Z5459 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2706 49),(R (R Z7091 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z244,Z3880,(R (R Z7823 u44 44) u108 108),Z244⟩,⟨(R Z1125 u88 88),(R (R Z5056 u76 76) u126 126),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u100 Z2063 100),(R (R Z5605 u96 96) u120 120),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2966,(R (R Z7214 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4378 u90 90) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,(R Z5174 u78 78),Z1381,Z1381⟩,⟨Z2314,(R (R Z5870 u120 120) u126 126),Z2314,Z2314⟩,⟨(R u127 Z3165 127),Z7360,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,Z4800,Z697,Z697⟩,⟨Z1507,Z5305,Z1507,Z1507⟩,⟨(R u113 Z2532 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,(R (R Z7536 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,Z7689,(R u65 Z69 65)⟩,⟨Z1005,(R Z4953 u76 76),Z1005,Z1005⟩,⟨(R u38 Z1929 38),(R Z5505 u126 126),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2765 38),Z7121,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4122 u78 78),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5080 u78 78),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2122,(R Z5692 u126 126),Z2122,Z2122⟩,⟨(R (R Z3013 u90 90) u126 126),Z7241,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4534 u96 96),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1402,Z5200,Z1402,Z1402⟩,⟨(R u38 Z2350 38),Z6756,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3232 63),(R (R Z7418 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4822 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R Z5334 u90 90),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R u49 Z2549 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R (R Z7724 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z1053,(R (R Z4980 u76 76) u96 96),Z1053,Z1053⟩,⟨(R u38 Z1946 38),(R (R Z5534 u90 90) u96 96),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u63 Z2820 63),Z7159,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z349,(R Z4210 u96 96),Z349,Z349⟩,⟨Z1289,(R Z5100 u78 78),Z1289,Z1289⟩,⟨(R Z2159 u44 44),(R Z5743 u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3061 127),Z7277,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4738 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5229 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u38 Z2366 38),Z6777,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3266 63),(R (R Z7502 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4879,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1712,(R (R Z5372 u96 96) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2596 49),Z6990,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3536,Z7584,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R (R Z7638 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z941,(R (R Z4908 u76 76) u78 78),Z941,Z941⟩,⟨(R u100 Z1854 100),(R Z5429 u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2672 u36 36),Z7051,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u1 Z206 1),Z3860,Z7767,(R u1 Z206 1)⟩,⟨Z1107,(R (R Z5039 u76 76) u120 120),Z1107,Z1107⟩,⟨Z2030,(R Z5577 u90 90),Z2030,Z2030⟩,⟨(R u49 Z2932 49),(R (R Z7197 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4326 u96 96),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1341,(R Z5136 u78 78),Z1341,Z1341⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z5840 u120 120),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R Z3120 u108 108),(R (R Z7317 u24 24) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4770 u90 90),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1494 u95 95),Z5290,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2511 49),Z6826,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,(R (R Z7522 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R (R Z7668 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z974,(R Z4933 u76 76),Z974,Z974⟩,⟨Z1911,(R (R Z5463 u96 96) u126 126),Z1911,Z1911⟩,⟨(R u113 Z2731 113),Z7096,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u38 Z260 38),Z3886,(R (R Z7836 u44 44) u108 108),(R u38 Z260 38)⟩,⟨Z1129,(R Z5065 u78 78),Z1129,Z1129⟩,⟨Z2083,(R Z5635 u120 120),Z2083,Z2083⟩,⟨Z2977,Z7218,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z452 65),(R Z4396 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1389 u95 95),(R (R Z5180 u78 78) u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2327,(R (R Z6726 u44 44) u108 108),Z2327,Z2327⟩,⟨Z3186,Z7392,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z732 15),Z4807,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1512,(R Z5309 u126 126),Z1512,Z1512⟩,⟨(R u113 Z2536 113),Z6899,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,(R (R Z7542 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,Z7695,(R u1 Z89 1)⟩,⟨Z1012,(R (R Z4963 u76 76) u120 120),Z1012,Z1012⟩,⟨(R u38 Z1933 38),(R Z5514 u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2773 38),Z7129,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4130 u78 78),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1238,(R Z5084 u78 78),Z1238,Z1238⟩,⟨Z2135,(R Z5725 u96 96),Z2135,Z2135⟩,⟨(R (R Z3017 u90 90) u126 126),Z7246,(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨Z512,(R Z4548 u96 96),Z512,Z512⟩,⟨Z1406,(R Z5205 u120 120),Z1406,Z1406⟩,⟨Z2354,Z6761,Z2354,Z2354⟩,⟨(R u63 Z3238 63),(R (R Z7481 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4827 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1628 u24 24) u31 31),(R Z5338 u90 90),(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨(R u113 Z2569 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3493,(R (R Z7561 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z146,Z3800,Z7728,Z146⟩,⟨Z1063,(R Z4989 u76 76),Z1063,Z1063⟩,⟨Z1978,(R (R Z5538 u90 90) u96 96),Z1978,Z1978⟩,⟨(R u127 Z2847 127),(R (R Z7165 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4245,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1293,(R (R (R Z5104 u78 78) u90 90) u96 96),Z1293,Z1293⟩,⟨Z2169,(R (R Z5747 u96 96) u120 120),Z2169,Z2169⟩,⟨Z3071,(R (R Z7285 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z586,(R Z4744 u76 76),Z586,Z586⟩,⟨Z1452,(R (R Z5234 u90 90) u126 126),Z1452,Z1452⟩,⟨(R (R Z2396 u78 78) u102 102),(R (R Z6795 u24 24) u88 88),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3270 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z875,Z4884,Z875,Z875⟩,⟨(R Z1763 u102 102),Z5401,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2621 113),Z6999,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3557,Z7593,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,Z7642,(R u65 Z28 65)⟩,⟨Z951,(R (R Z4916 u76 76) u78 78),Z951,Z951⟩,⟨(R u100 Z1863 100),Z5439,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2683 100),(R (R Z7068 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3864,(R (R Z7790 u44 44) u108 108),(R u65 Z225 65)⟩,⟨Z1111,(R (R Z5044 u76 76) u120 120),Z1111,Z1111⟩,⟨Z2038,(R (R Z5581 u90 90) u120 120),Z2038,Z2038⟩,⟨(R u113 Z2947 113),(R (R Z7205 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4350,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1362 u31 31),(R (R Z5142 u78 78) u96 96),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2230,(R Z5849 u126 126),Z2230,Z2230⟩,⟨Z3124,Z7330,Z3124,Z3124⟩⟩,⟨⟨Z689,(R Z4781 u120 120),Z689,Z689⟩,⟨(R Z1499 u95 95),(R Z5295 u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2524 49),Z6836,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,(R (R Z7527 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3688,(R (R Z7673 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z984,(R (R Z4938 u76 76) u90 90),Z984,Z984⟩,⟨(R Z1919 u102 102),Z5488,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2739 113),Z7106,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z276,(R Z4060 u76 76),(R (R Z7845 u44 44) u108 108),Z276⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z5070 u78 78) u120 120),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2108,(R Z5656 u96 96),Z2108,Z2108⟩,⟨Z2984,Z7226,Z2984,Z2984⟩⟩,⟨⟨Z471,(R Z4428 u96 96),Z471,Z471⟩,⟨Z1394,(R (R Z5189 u78 78) u126 126),Z1394,Z1394⟩,⟨Z2339,Z6746,Z2339,Z2339⟩,⟨Z3196,(R (R Z7400 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z743 79),Z4811,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1516,(R Z5313 u90 90),Z1516,Z1516⟩,⟨Z2541,Z6913,Z2541,Z2541⟩,⟨Z3451,(R (R Z7546 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,Z7701,(R u1 Z104 1)⟩,⟨(R Z1019 u88 88),(R (R (R Z4968 u76 76) u90 90) u96 96),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u38 Z1937 38),(R Z5519 u90 90),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R (R Z2803 u102 102) u120 120) u126 126),Z7135,(R (R (R Z2803 u102 102) u120 120) u126 126),(R (R (R Z2803 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4148 u78 78) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1273,(R (R Z5088 u78 78) u90 90),Z1273,Z1273⟩,⟨Z2143,(R Z5730 u96 96),Z2143,Z2143⟩,⟨(R u63 Z3035 63),Z7254,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4662 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1410,(R Z5211 u96 96),Z1410,Z1410⟩,⟨Z2358,Z6767,Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R (R Z7494 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4853 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5349 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),Z6972,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3500,(R (R Z7565 u24 24) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3827,Z7746,(R Z164 u36 36)⟩,⟨Z1075,(R (R Z5001 u76 76) u126 126),Z1075,Z1075⟩,⟨Z2004,(R Z5562 u90 90),Z2004,Z2004⟩,⟨(R Z2855 u120 120),Z7170,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4257 u90 90),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1297,(R (R Z5110 u78 78) u90 90),Z1297,Z1297⟩,⟨Z2179,(R (R (R Z5751 u96 96) u120 120) u126 126),Z2179,Z2179⟩,⟨(R Z3095 u44 44),Z7289,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z618,(R Z4749 u76 76),Z618,Z618⟩,⟨Z1467,(R Z5247 u96 96),Z1467,Z1467⟩,⟨Z2454,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z2454,Z2454⟩,⟨(R u63 Z3274 63),(R (R Z7510 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z888,(R Z4888 u126 126),Z888,Z888⟩,⟨(R Z1789 u36 36),(R Z5412 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2632 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3578,(R (R Z7607 u44 44) u108 108),Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31417 ok31417)
