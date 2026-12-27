import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s34636 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 7453232293481722200100) (lf 57349)) (node (lf 1319069) (lf 1135030262339436640) (lf 16375513148) (lf 1319069)) (node (lf 57729259987013) (lf 9150593961442522431532) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 8117306057544056471560) (lf 15638241445) (lf 15638241445))) (node (node (lf 109960827576452) (lf 3473755) (lf 9002956954059747770404) (lf 109960827576452)) (node (lf 26941055131685) (lf 963849490866470928) (lf 129757136912476) (lf 26941055131685)) (node (lf 114912858267791) (lf 954873079682203720) (lf 114912858267791) (lf 114912858267791)) (node (lf 138554371817700) (lf 108860778528776) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10035244966473436872712) (lf 963877532305375248) (lf 828760191729549360) (lf 10035244966473436872712)) (node (lf 8929061901273685835922) (lf 927851479636181016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 990909030104334484) (lf 1008923971792142422) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986667575) (lf 1044912086343614476) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107389979) (lf 1008913530458210348) (lf 1044932977064640562) (lf 6107389979)) (node (lf 8389107771) (lf 1008892084881031196) (lf 8389107771) (lf 8389107771)) (node (lf 139103053766813) (lf 111057050353724) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527069) (lf 765693303735009300) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335443) (lf 3440941) (lf 909817289648767012) (lf 1335443)) (node (lf 125355399856260) (lf 79172353589264) (lf 990906280384888900) (lf 125355399856260)) (node (lf 128107132035209) (lf 1135002771931103278) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781959) (lf 9002758780282980319240) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 3178861) (lf 11140464678) (lf 1155085)) (node (lf 33538124849165) (lf 1134986279256981520) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 954876376337989708) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 134149546344456) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 107213926793240) (lf 108856349261872) (lf 3422724115)) (node (lf 7852204053) (lf 1008922871206674456) (lf 7852204053) (lf 7852204053)) (node (lf 9076798001593970114710) (lf 990866691188293640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 936856484028383244) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 51131384569869) (lf 1135002774548742190) (lf 120958225186866) (lf 51131384569869)) (node (lf 1597507) (lf 9298122869240100470812) (lf 1597507) (lf 1597507)) (node (lf 1827035) (lf 1704031) (lf 1827035) (lf 1827035)) (node (lf 909407) (lf 7305712375291212873748) (lf 909407) (lf 909407)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 8707664933691781955620) (lf 11074117765)) (node (lf 2617548809) (lf 7822194185559232315408) (lf 990906280519106630) (lf 2617548809)) (node (lf 99740291233317385788735498) (lf 1135002771931398190) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117020816129425608) (lf 7305712368694143107080) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 95118293082253) (lf 3408249) (lf 11140562982) (lf 95118293082253)) (node (lf 1433647) (lf 819749693805658136) (lf 1433647) (lf 1433647)) (node (lf 120410819158163) (lf 1135026961187029068) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662547) (lf 6125057699778824273932) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677893637) (lf 136352529055768) (lf 13288128560) (lf 1677893637)) (node (lf 135801968418983) (lf 7379472334386467536924) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 828743701672427540) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 1062963870664851468) (lf 2056315) (lf 2056315))) (node (node (lf 990879889489084564) (lf 963877535123947578) (lf 111063023042616) (lf 990879889489084564)) (node (lf 117111478853765) (lf 819749695282135084) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 6124949611188743929864) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 1098959680723976212) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 8117450188125295378468) (lf 13356032135)) (node (lf 7046832137) (lf 9297942718657935556624) (lf 990907380701823058) (lf 7046832137)) (node (lf 59929625468997) (lf 1116994970222952506) (lf 59929625468997) (lf 59929625468997)) (node (lf 15772246187) (lf 909801896486076424) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745239183) (lf 3506559) (lf 127554489745446) (lf 11745239183)) (node (lf 7583703087) (lf 1008901980485435416) (lf 7583703087) (lf 7583703087)) (node (lf 51132995510293) (lf 9298167932724164952142) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028083) (lf 91268860657676) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159251) (lf 89620667564060) (lf 15570108464) (lf 12282159251)) (node (lf 8120639513) (lf 8264961085922410414108) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 990882084351082532) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732084845) (lf 738671706776043540) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319067) (lf 136352529055820) (lf 1044942872669356092) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 1116987273641558060) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925283) (lf 666607515668217864) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 1062963871201722388) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 8560036937906308562980) (lf 1106053)) (node (lf 1843361) (lf 702640708586242064) (lf 1099005860212703292) (lf 1843361)) (node (lf 1477220814650114056) (lf 9298276000423524368428) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16443547845) (lf 6272640657369000624136) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033385995) (lf 3277149) (lf 134151425392676) (lf 5033385995)) (node (lf 33538124898341) (lf 1116971880478769168) (lf 134156257230956) (lf 33538124898341)) (node (lf 8781650092566125297806) (lf 8265105225299742343240) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135037413930598572) (lf 8560199052099731406856) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 114908697059465) (lf 89619862257680) (lf 945853783786012720) (lf 114908697059465)) (node (lf 7852204083) (lf 1117002666804314136) (lf 7852204083) (lf 7852204083)) (node (lf 1098999269653250196) (lf 9150593986731289870426) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130743) (lf 7453313345080875483148) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550643867) (lf 1116999921515298860) (lf 108863597101106) (lf 12550643867)) (node (lf 4094009373) (lf 7822347314543632957468) (lf 4094009373) (lf 4094009373)) (node (lf 139103053717661) (lf 945863680263340100) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609606910172) (lf 882786895388868628) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 1044925280483147812) (lf 1409359877)) (node (lf 3691307015) (lf 6420169578360718196752) (lf 120959433146436) (lf 3691307015)) (node (lf 1044945627757707400) (lf 7896161322331974303790) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1908841) (lf 828737101985349640) (lf 1908841) (lf 1908841))) (node (node (lf 42334217707533) (lf 3285391) (lf 6789203551122010554406) (lf 42334217707533)) (node (lf 90673421238059478307651620) (lf 819740897712504856) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 63227623530515) (lf 1135020364117164108) (lf 63227623530515) (lf 63227623530515)) (node (lf 13577380161132323242088) (lf 8707908112678497615880) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403094675) (lf 10939367448) (lf 120952453562416) (lf 10403094675)) (node (lf 7852040213) (lf 117655261069336) (lf 7852040213) (lf 7852040213)) (node (lf 104575551798932480008470554) (lf 666609717040283660) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775554745) (lf 8707745985290935238668) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663781805736280076) (lf 954870335600754742) (lf 9003001997752602951730) (lf 85837127663781805736280076)) (node (lf 680003) (lf 9150593952646429409308) (lf 680003) (lf 680003)) (node (lf 1585337444088922204) (lf 1044950569250971730) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105583) (lf 8560090972305744085012) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 101166076067876) (lf 13221798021)) (node (lf 7046832167) (lf 774698308261478416) (lf 13960298570) (lf 7046832167)) (node (lf 129207314768011) (lf 1135007169977614390) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449976939) (lf 97865662087176) (lf 7449976939) (lf 7449976939))) (node (node (lf 774698310208405636) (lf 3506553) (lf 936856485773213734) (lf 774698310208405636)) (node (lf 91277957943850287122137102) (lf 954857684640038936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056162730178) (lf 136347495825484) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315731) (lf 6789140486433576091660) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108525670547) (lf 783715955829489692) (lf 990902974870536240) (lf 117108525670547)) (node (lf 1107986675685277846) (lf 7895981168451274506268) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1810525) (lf 945837291984273428) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 127552744914956) (lf 8255135803) (lf 8255135803))) (node (node (lf 270363) (lf 1116999922454822970) (lf 1044949475108126776) (lf 270363)) (node (lf 954873085387358340) (lf 837764093791649836) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 106994141370981130044981282) (lf 7231754255613330292744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105597) (lf 8707745989688981749780) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1140924421) (lf 3457359) (lf 108862657576996) (lf 1140924421)) (node (lf 32438747504683) (lf 9150404794865009737744) (lf 15839395948) (lf 32438747504683)) (node (lf 12249052438445024641036) (lf 9298113878533520130106) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129722662989) (lf 1062924286098374664) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11745222791) (lf 878287698908119056) (lf 8707908129171172032550) (lf 11745222791)) (node (lf 62125695672337) (lf 837769590141796376) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308438262509764628) (lf 963886876006727764) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104933028053) (lf 765688905688498188) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429905047) (lf 783720904101576748) (lf 1062970465587003440) (lf 14429905047)) (node (lf 33539064487979) (lf 9150422815860589019164) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057693) (lf 945849386612178986) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 936838892378947604) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269911) (lf 113262784806990) (lf 13556596796) (lf 1269911)) (node (lf 127008023060679) (lf 927836088755142700) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 8559955857719852957704) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 120956211920916) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 765702100633337892) (lf 1597573)) (node (lf 1351843) (lf 837748699420622864) (lf 108864805060676) (lf 1351843)) (node (lf 128106595147973) (lf 837765195719196718) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 747672308961034248) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3440993) (lf 8707908128071660404772) (lf 11476770955)) (node (lf 59927477723179) (lf 9298113855443775946768) (lf 9003074085033454960744) (lf 59927477723179)) (node (lf 114912858284177) (lf 981894677446475848) (lf 114912858284177) (lf 114912858284177)) (node (lf 7584211047) (lf 1044949471886901256) (lf 7584211047) (lf 7584211047))) (node (node (lf 114909770817673) (lf 1135014318145765392) (lf 1098976173398310960) (lf 114909770817673)) (node (lf 3422855189) (lf 123151745384472) (lf 3422855189) (lf 3422855189)) (node (lf 103367511432038389123694614) (lf 9298276029010826690656) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 8707691942095406694412) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627467) (lf 837765199141748782) (lf 8560199075189475590194) (lf 12550627467)) (node (lf 516155) (lf 8043735265026314502172) (lf 516155) (lf 516155)) (node (lf 1135030266232520860) (lf 945864779774967878) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056887) (lf 9932505108) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 801730897652367396) (lf 4630618117)) (node (lf 127005875298439) (lf 8264843985735028801552) (lf 8560280149878373056580) (lf 127005875298439)) (node (lf 50033081294923) (lf 9150539919346505515054) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121098345) (lf 114358336487432) (lf 8121098345) (lf 8121098345))) (node (node (lf 81000834017453136398098442) (lf 3457393) (lf 7453313359374526644262) (lf 81000834017453136398098442)) (node (lf 130303739125901) (lf 927827290380009496) (lf 130303739125901) (lf 130303739125901)) (node (lf 102157552558725185994768402) (lf 1117009263874179148) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132323209264) (lf 6124985642184786214924) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 14161207443) (lf 117660831105048) (lf 909834881834975280) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1117012562409111576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 882782499154460684) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641238713) (lf 111060070252556) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121506572230805) (lf 100066497790006) (lf 1044936275599523896) (lf 121506572230805)) (node (lf 1728707) (lf 9298275991627431346204) (lf 1728707) (lf 1728707)) (node (lf 1585337444088922144) (lf 15570108511) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023663) (lf 101165002326036) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9597689991) (lf 3424585) (lf 114360215633956) (lf 9597689991)) (node (lf 3825606693) (lf 7379481334988652527632) (lf 127556905664586) (lf 3825606693)) (node (lf 1053962173196812426) (lf 9298276005921082507318) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040960235) (lf 828737102253850632) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3416479) (lf 936859784308146214) (lf 1171471)) (node (lf 96218677297294) (lf 94565516541976) (lf 96218677297294) (lf 96218677297294)) (node (lf 1744981) (lf 8265096221399022469198) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 936838891842076684) (lf 2007157) (lf 2007157))) (node (node (lf 116558702747794) (lf 878304192388087836) (lf 120960238452784) (lf 116558702747794)) (node (lf 466999) (lf 9297933718055750565916) (lf 466999) (lf 466999)) (node (lf 53332555816989) (lf 1098959680724262932) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 9003001976861882023948) (lf 16980598971) (lf 16980598971))) (node (node (lf 221207) (lf 109964249923656) (lf 127555697705016) (lf 221207)) (node (lf 1630279) (lf 900814490990870572) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 8559919828922833928200) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 111060607123476) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4899151881) (lf 3227987) (lf 8560199067492894195748) (lf 4899151881)) (node (lf 96218878664843) (lf 837748703044780048) (lf 1062977069367787624) (lf 96218878664843)) (node (lf 61028197556295) (lf 963880277192048712) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792233005) (lf 936856483759947784) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1187857) (lf 878301992559493136) (lf 1062942977795948586) (lf 1187857)) (node (lf 3691405331) (lf 1116992771199516696) (lf 3691405331) (lf 3691405331)) (node (lf 134704470319301) (lf 1008922872280514644) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982863588) (lf 801717702841729036) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10330320810210796666888) (lf 94568939356204) (lf 1099008059235991600) (lf 10330320810210796666888)) (node (lf 138001260109995) (lf 7896107269240841109532) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718491165) (lf 111057050353712) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672121417788) (lf 747678905225494548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 999887088542466190) (lf 1135023667417153620) (lf 120960238452796) (lf 999887088542466190)) (node (lf 118211393151111) (lf 9150539918246993887276) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852630117) (lf 738665108900970504) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 8707854076080038838292) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3424553) (lf 801730896981262372) (lf 1597575)) (node (lf 1351717) (lf 954842291477086224) (lf 8117477227315245695044) (lf 1351717)) (node (lf 128106595147913) (lf 954858784151928878) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 91268592222216) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3539297) (lf 828753594659766310) (lf 11476885643)) (node (lf 59926672416805) (lf 9298122862643030704144) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912791167120) (lf 9298167929425630068808) (lf 114912791167120) (lf 114912791167120)) (node (lf 16040943823) (lf 9002956938666584981512) (lf 16040943823) (lf 16040943823))) (node (node (lf 936836693155233928) (lf 107212852920344) (lf 1044936275599491120) (lf 936836693155233928)) (node (lf 4094107669) (lf 1008919572671741976) (lf 4094107669) (lf 4094107669)) (node (lf 1108007568553951430) (lf 882780300131205128) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 9395732492) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51129237069837) (lf 981880387217866798) (lf 1044949474705473586) (lf 51129237069837)) (node (lf 2097336) (lf 9298113862040845713436) (lf 2097336) (lf 2097336)) (node (lf 778331) (lf 13556768842) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 1098959680723877908) (lf 1007727) (lf 1007727)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 936846590034198564) (lf 10000343173)) (node (lf 1035927981061849222) (lf 6715389541134645952528) (lf 9003074065242245660740) (lf 1035927981061849222)) (node (lf 99740291233317385855918146) (lf 1008901981559586862) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136904835899593) (lf 1062924286098276360) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95117487743115) (lf 3277173) (lf 9002839861568947552294) (lf 95117487743115)) (node (lf 1062944631225090188) (lf 1008892084880637976) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 120410953392339) (lf 117655261069388) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 936830095748923404) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 123158389325848) (lf 990899676335603760) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 138546787516440) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139035) (lf 1062926485121916940) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058410315284664) (lf 945870280353005580) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506840682637) (lf 1135014320695902262) (lf 107764488110136) (lf 121506840682637)) (node (lf 97926090784102505085681668) (lf 8264925065921484406828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564941984) (lf 1062970465587028060) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 114359141892116) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 1062939679261163556) (lf 11208351879)) (node (lf 7046897701) (lf 7895990169053459496976) (lf 8707908148962381332554) (lf 7046897701)) (node (lf 42336231399437) (lf 9298059835337991585850) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 101164197019656) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 3539325) (lf 13960003622) (lf 5301739535)) (node (lf 3288719405) (lf 900815587817930776) (lf 3288719405) (lf 3288719405)) (node (lf 64327135158341) (lf 9298122896727891165262) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389599349) (lf 9002749775282748817420) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237015) (lf 981891931620196380) (lf 14093533232) (lf 1237015)) (node (lf 66524279136281) (lf 9150368772665060474908) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605901) (lf 909817291058266148) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250171) (lf 6272631656766815633428) (lf 16846250171) (lf 16846250171))) (node (node (lf 778263) (lf 119859854393420) (lf 9003056044246666379320) (lf 778263)) (node (lf 98531217821735768226848834) (lf 963864884029259820) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892547) (lf 6124985639985762959368) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 9002920916466635718676) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900799099506311300) (lf 3424599) (lf 1044949473765949476) (lf 900799099506311300)) (node (lf 8633859947400709554314) (lf 900799097828081680) (lf 134154512400466) (lf 8633859947400709554314)) (node (lf 114912858300615) (lf 1117002666804346952) (lf 114912858300615) (lf 114912858300615)) (node (lf 110016824868412175078228012) (lf 8560172030501967134728) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 26939175837705) (lf 89619861962768) (lf 1044928579018129450) (lf 26939175837705)) (node (lf 837769598262853778) (lf 1008908577555300376) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330671253) (lf 9298276022413756923988) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135043461982748884) (lf 909804095509233676) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10330428900450345582600) (lf 963877534184423468) (lf 882803388063383602) (lf 10330428900450345582600)) (node (lf 137451504222362) (lf 9298059818845317169180) (lf 137451504222362) (lf 137451504222362)) (node (lf 139103322218715) (lf 909824987639660594) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180253) (lf 7453232284685629177876) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2214797329) (lf 119859854573658) (lf 14093533244) (lf 2214797329)) (node (lf 8486430125394151096454) (lf 9298122878036193493036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 7231862342004387381256) (lf 6778560549) (lf 6778560549)) (node (lf 3375385) (lf 6567788577942053109796) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90117) (lf 3522841) (lf 936839992964333604) (lf 90117)) (node (lf 15100813469) (lf 1135030264486920288) (lf 1062970465587003452) (lf 15100813469)) (node (lf 40136939708425) (lf 9298167914032467279916) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 8560027915313891016712) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3490139) (lf 120957285662756) (lf 1138699)) (node (lf 33538393350187) (lf 981863889644388368) (lf 134155183489116) (lf 33538393350187)) (node (lf 131405532717255) (lf 9150539933640156676168) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135037413930598572) (lf 9002902895471056437256) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10035244966473436856328) (lf 981891930814890000) (lf 97860561813552) (lf 10035244966473436856328)) (node (lf 4094107699) (lf 954873077803057176) (lf 4094107699) (lf 4094107699)) (node (lf 1098999269653364884) (lf 9298167937122211463254) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130803) (lf 1062926485121531916) (lf 16712130803) (lf 16712130803))) (node (node (lf 85232590957988797898440714) (lf 94568939651116) (lf 1098976173398392882) (lf 85232590957988797898440714)) (node (lf 33539064438813) (lf 85769423781916) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218709) (lf 13959422012) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345131228) (lf 801722100888240148) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597587) (lf 3457325) (lf 114360215535652) (lf 1597587)) (node (lf 1026915284114751620) (lf 1116971880478343184) (lf 1044949475913433156) (lf 1026915284114751620)) (node (lf 1044949476249747652) (lf 7822347324439237607470) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781927) (lf 6789167505832317108232) (lf 16577781927) (lf 16577781927))) (node (node (lf 42332338626571) (lf 3244397) (lf 990883183661023270) (lf 42332338626571)) (node (lf 59927477723173) (lf 9298275985030361579536) (lf 59927477723173) (lf 59927477723173)) (node (lf 50033618231379) (lf 963883575726948428) (lf 50033618231379) (lf 50033618231379)) (node (lf 1076488969238724782) (lf 8560280116893024223240) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5570207763) (lf 95668450738200) (lf 111055640952880) (lf 5570207763)) (node (lf 4093943829) (lf 116555749425176) (lf 4093943829) (lf 4093943829)) (node (lf 1794139) (lf 1044909887320743944) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 107761535320076) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85835946946058649289785356) (lf 878304194132918326) (lf 127555295051826) (lf 85835946946058649289785356)) (node (lf 565315) (lf 8265123215508996046876) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 129756331606111) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 936846588960456724) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 9002812838871671652388) (lf 13221601413)) (node (lf 7046750245) (lf 7895981161854204739600) (lf 1044949476047650886) (lf 7046750245)) (node (lf 129207314800843) (lf 954863182198439990) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355080093896) (lf 7453286321284087955464) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 95118293049477) (lf 3424633) (lf 1044926379994873894) (lf 95118293049477)) (node (lf 26941189349415) (lf 900814488306286616) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605361377491) (lf 123152819290188) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 6272631652368769122316) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704458261) (lf 138551552344088) (lf 1098987168514752560) (lf 5704458261)) (node (lf 135801968320663) (lf 774704902915325980) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 882786897200971796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 1098992667683880972) (lf 8389615707) (lf 8389615707))) (node (node (lf 990879889489084556) (lf 981891933633462330) (lf 8117477220718175928376) (lf 990879889489084556)) (node (lf 125907571875973) (lf 7600878308063751618604) (lf 125907571875973) (lf 125907571875973)) (node (lf 942187) (lf 630578717843881992) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 7453367392674450538516) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 8560172045895129923620) (lf 7305658333200028598407)) (node (lf 7046897673) (lf 819734302119346192) (lf 1044950576230367314) (lf 7046897673)) (node (lf 51132458639373) (lf 1135009369000869946) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224444023324234301610) (lf 9127297032) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892722831) (lf 95668450910254) (lf 129753513033766) (lf 13892722831)) (node (lf 62125695688721) (lf 95665028186136) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327672045589) (lf 9298276019115222040654) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641320661) (lf 8560036924712169029644) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429642899) (lf 107212853608476) (lf 15838576688) (lf 14429642899)) (node (lf 16711622839) (lf 819740901605031964) (lf 16711622839) (lf 16711622839)) (node (lf 53332555767837) (lf 945847187588923430) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366109) (lf 7231862348601457147924) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319063) (lf 138546787221539) (lf 1062957271447273532) (lf 1319063)) (node (lf 118211393167559) (lf 1135001672419475500) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990851) (lf 7231790284410349322248) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 1098992668220751892) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 8707610890496253411364) (lf 1138821)) (node (lf 303139) (lf 774698303697911824) (lf 1099008059235991612) (lf 303139)) (node (lf 1477237857281687560) (lf 819750797209681966) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16443547813) (lf 747672308155727880) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033517067) (lf 3318163) (lf 8560280132286187012132) (lf 5033517067)) (node (lf 24741897609229) (lf 1134986279256686608) (lf 8707908158857985982556) (lf 24741897609229)) (node (lf 8781650092566125265038) (lf 963880278936961096) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138554371768492) (lf 8707773004689676255240) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 88520417976457) (lf 107212048302096) (lf 11945787440) (lf 88520417976457)) (node (lf 4094058533) (lf 116553870311448) (lf 4094058533) (lf 4094058533)) (node (lf 1761367) (lf 9298167939321234718810) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 936849886958518284) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698127515) (lf 1135001675037114412) (lf 8117459203021131530290) (lf 14698127515)) (node (lf 8389107757) (lf 7896134290838605381660) (lf 8389107757) (lf 8389107757)) (node (lf 1135030266232520916) (lf 13154115652) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1139548161054703836) (lf 891794094777827348) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 1062939679261065252) (lf 4630585349)) (node (lf 6912663591) (lf 7379400270195359711248) (lf 127556503011396) (lf 6912663591)) (node (lf 1044949476249747592) (lf 8043735274921919152174) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66528037642343) (lf 74770817613832) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42334217805837) (lf 3375473) (lf 801731997163995174) (lf 42334217805837)) (node (lf 90673421238059478307602444) (lf 837755296490422296) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 63228026216531) (lf 981901273039798348) (lf 63228026216531) (lf 63228026216531)) (node (lf 111225898279995991999184944) (lf 9003056017858387312648) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12013707411) (lf 13086851096) (lf 127550328635440) (lf 12013707411)) (node (lf 11363716799950966112276) (lf 1135024762163740696) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 104576584825608357357961242) (lf 738667311078342668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456441) (lf 9002893890470824935436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663780156267462668) (lf 963877534855512118) (lf 9003056040948131495986) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 9298167905236374257692) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348640) (lf 1062964968028889170) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105567) (lf 9002812830075578630164) (lf 2105567) (lf 2105567)))) (node (node (node (lf 7231862348606289805445) (lf 3211591) (lf 8560118002699601379364) (lf 7231862348606289805445)) (node (lf 3825524745) (lf 9150359758868735950864) (lf 990906280787542090) (lf 3825524745)) (node (lf 1053962173398212802) (lf 8265069186607118663734) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742795) (lf 8560090965708674318344) (lf 7315742795) (lf 7315742795))) (node (node (lf 774704907479523466) (lf 3187075) (lf 107763280150566) (lf 774704907479523466)) (node (lf 96218744414351) (lf 963864884028997656) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 138546787516492) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 738667308729532428) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108525670533) (lf 819744752848519196) (lf 1062960569982206000) (lf 117108525670533)) (node (lf 1107986675685179542) (lf 8264916049926136627228) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332555817045) (lf 9932890132) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599027) (lf 129751768203276) (lf 16980599027) (lf 16980599027))) (node (node (lf 270359) (lf 1135009371618508858) (lf 1098992670636671032) (lf 270359)) (node (lf 1026930679425286276) (lf 837764096207568940) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892581) (lf 936825697433911304) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 9002893894868871446548) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1677860873) (lf 3490127) (lf 9002902910864219226148) (lf 1677860873)) (node (lf 90068884478223274941366282) (lf 7379535378184181071888) (lf 16376266868) (lf 90068884478223274941366282)) (node (lf 12249124504285601153036) (lf 9298276008120105762874) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727060930637) (lf 1098953083654209544) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706439) (lf 774708755769425936) (lf 9003056034351061729318) (lf 13892706439)) (node (lf 7583703057) (lf 954863182198259736) (lf 7583703057) (lf 7583703057)) (node (lf 121510330785989) (lf 8265123246295321624660) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641205973) (lf 765688906493804556) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 963870385950048390) (lf 819749701120606252) (lf 1098999263142838320) (lf 963870385950048390)) (node (lf 94905178124558541550665754) (lf 900805692481929244) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556749) (lf 11409285162) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852675792889672658419804) (lf 90169885884436) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269903) (lf 1135020368882270286) (lf 990902974870536252) (lf 1269903)) (node (lf 118210990497927) (lf 9150512896649229615148) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 8707529810309797806088) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 127553281785876) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 93469494558756) (lf 1138823)) (node (lf 1368227) (lf 900799095143333904) (lf 9002902928456405270596) (lf 1368227)) (node (lf 110514274869385) (lf 900815588086579246) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 7231871349203642138632) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3473761) (lf 9003056033251550101540) (lf 13624254603)) (node (lf 59926403964941) (lf 8043744265628499492880) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085573265) (lf 9150566955237920948296) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584211023) (lf 1062963870396416008) (lf 7584211023) (lf 7584211023))) (node (node (lf 720655664502898824) (lf 85764256006168) (lf 101159096746032) (lf 720655664502898824)) (node (lf 7852154917) (lf 7516815384) (lf 7852154917) (lf 7852154917)) (node (lf 135804116164807) (lf 1135043453861691504) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 882782497342455820) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111115) (lf 900827139535339566) (lf 945870282903142450) (lf 14698111115)) (node (lf 516151) (lf 8265096193911231774748) (lf 516151) (lf 516151)) (node (lf 1135028616763703452) (lf 13288333382) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056879) (lf 990873288056373268) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 7231925407792333471780) (lf 4630683653)) (node (lf 819750800901554310) (lf 702640714223419408) (lf 8707854102468317904964) (lf 819750800901554310)) (node (lf 58829979623499) (lf 9298113871936450363438) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584161865) (lf 9127198728) (lf 7584161865) (lf 7584161865))) (node (node (lf 81000834017453136196747268) (lf 3482023) (lf 101166210285606) (lf 81000834017453136196747268)) (node (lf 130303739076749) (lf 954848888546885656) (lf 130303739076749) (lf 130303739076749)) (node (lf 102158438002440724053245970) (lf 1135023662652096588) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132188991536) (lf 666609713886167052) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 12013756563) (lf 119857706909720) (lf 114362363183152) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 123152819290136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 114358605045772) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956185273) (lf 8117477196528920117260) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506572230797) (lf 107214598438966) (lf 1098979471933276216) (lf 121506572230797)) (node (lf 1613893) (lf 7379481350381815316524) (lf 1613893) (lf 1613893)) (node (lf 141302345474257) (lf 15838576735) (lf 141302345474257) (lf 141302345474257)) (node (lf 1958111) (lf 9002839851673342902292) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10134560903) (lf 3457353) (lf 11006345252) (lf 10134560903)) (node (lf 3288637449) (lf 783705505100316688) (lf 129755928952906) (lf 3288637449)) (node (lf 8634058124478159274122) (lf 900822185156345914) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 7231952413996934955016) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140973579) (lf 3441021) (lf 111061815083046) (lf 1140973579)) (node (lf 130853629149350) (lf 1116987273641295896) (lf 130853629149350) (lf 130853629149350)) (node (lf 51132995625029) (lf 954876378217087054) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131123) (lf 90169349013516) (lf 8121131123) (lf 8121131123))) (node (node (lf 116558232961156) (lf 107212853313564) (lf 127557308317744) (lf 116558232961156)) (node (lf 3825655833) (lf 783712102170083356) (lf 3825655833) (lf 3825655833)) (node (lf 51133398294605) (lf 765702102982148132) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846315739) (lf 8707908114877520871436) (lf 16846315739) (lf 16846315739))) (node (node (lf 221199) (lf 113262784528460) (lf 129754720993336) (lf 221199)) (node (lf 47834058006599) (lf 9150485875051465343020) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876131) (lf 8707493781512778776584) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 8117477200926966628372) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110510650499207) (lf 3277139) (lf 8707773020082839044132) (lf 110510650499207)) (node (lf 129204361732267) (lf 900799095412162576) (lf 1099005866386817128) (lf 129204361732267)) (node (lf 43435743043599) (lf 981894675969966152) (lf 43435743043599) (lf 43435743043599)) (node (lf 110016824881924623630630956) (lf 7748515291257270468616) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9346855575561) (lf 837759150552727568) (lf 97867943788586) (lf 9346855575561)) (node (lf 7717969971) (lf 1135007169977434136) (lf 7717969971) (lf 7717969971)) (node (lf 117112149942421) (lf 9298167936022699835476) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135043461982863572) (lf 828739301008605196) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10330428900450345598996) (lf 107213927055404) (lf 828760191998033970) (lf 10330428900450345598996)) (node (lf 102816283967642) (lf 8043681221830785957916) (lf 102816283967642) (lf 102816283967642)) (node (lf 105181121531399715726983244) (lf 115455096930352) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 114852675792886373586534460) (lf 6789149498030877360148) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2214830105) (lf 1135024766928781398) (lf 127557308317756) (lf 2214830105)) (node (lf 127007486173319) (lf 9298113870836938735660) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315693637) (lf 6567779555349635563528) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 8707908119275567382548) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204363) (lf 3162411) (lf 828752495148138532) (lf 1204363)) (node (lf 368677) (lf 963849490866044944) (lf 8707773037675025088580) (lf 368677)) (node (lf 128107132035269) (lf 1008901980485681198) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 8117315064743311228936) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624369291) (lf 3162467) (lf 91263492030502) (lf 13624369291)) (node (lf 33538393350157) (lf 8265123208911926280208) (lf 33538393350157) (lf 33538393350157)) (node (lf 123159329751184) (lf 1117002666804641864) (lf 123159329751184) (lf 123159329751184)) (node (lf 16040943791) (lf 120955406614536) (lf 16040943791) (lf 16040943791))) (node (node (lf 936836693155217544) (lf 94560953065496) (lf 1062950674377408560) (lf 936836693155217544)) (node (lf 7852236857) (lf 113257214492696) (lf 7852236857) (lf 7852236857)) (node (lf 999917328870719638) (lf 891787499385962504) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13872528070710259515496) (lf 1044912086343712780) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 33537050976269) (lf 1008901984982138926) (lf 1098992670234017842) (lf 33537050976269)) (node (lf 17181376672) (lf 8043744272225569259548) (lf 17181376672) (lf 17181376672)) (node (lf 778327) (lf 990902975072010314) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 6789203541226405904404) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 97867541135396) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 6862963493724590800912) (lf 936859786455629894) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 9150593962542034059310) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425608) (lf 1098953083654111240) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 95118293049483) (lf 3309941) (lf 882796790993616934) (lf 95118293049483)) (node (lf 129753983303820) (lf 85769423388696) (lf 129753983303820) (lf 129753983303820)) (node (lf 133605092925651) (lf 1135024762163740748) (lf 133605092925651) (lf 133605092925651)) (node (lf 7718199347) (lf 81373255860236) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 10939662360) (lf 1044942872669356080) (lf 1220629)) (node (lf 101717107859607) (lf 1135043453861691416) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 738671709124853780) (lf 138003407855819) (lf 138003407855819)) (node (lf 1121531563521933496) (lf 13959790604) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506572181645) (lf 107214866579514) (lf 8117450199120411656248) (lf 121506572181645)) (node (lf 97926681079912863791333380) (lf 783720900679024684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564843680) (lf 1062977062656868447) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658067569) (lf 9932603412) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 1098968476816998436) (lf 13355835527)) (node (lf 7046733833) (lf 8264925050528321617936) (lf 9003056054142271029322) (lf 7046733833)) (node (lf 59929625469003) (lf 927843783054819386) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943787) (lf 8117396129536604045320) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 3359103) (lf 1044949473900167206) (lf 5301985295)) (node (lf 26941189365777) (lf 95662612267032) (lf 26941189365777) (lf 26941189365777)) (node (lf 46734814781461) (lf 8265123242996786741326) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131093) (lf 6789149493632830849036) (lf 8121131093) (lf 8121131093))) (node (node (lf 3691192343) (lf 1008892084880695324) (lf 990907372917112880) (lf 3691192343)) (node (lf 466969) (lf 9297942725255005323292) (lf 466969) (lf 466969)) (node (lf 51133398229021) (lf 114360215920676) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846119099) (lf 738671705970737172) (lf 16846119099) (lf 16846119099))) (node (node (lf 516111) (lf 123156241842252) (lf 909834881834975292) (lf 516111)) (node (lf 98530627489893313900199942) (lf 981879282807177260) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892515) (lf 666607514862911496) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 13959856148) (lf 3260675) (lf 3260675)))) (node (node (node (lf 900799099506311300) (lf 3490135) (lf 1062963872275464228) (lf 900799099506311300)) (node (lf 8633913990596238000266) (lf 9150485859658302554128) (lf 8560280157574954451026) (lf 8633913990596238000266)) (node (lf 131405666967755) (lf 1135017065582264392) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824881924623227781164) (lf 8707745983091911983112) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10035172900632860393480) (lf 107212048007184) (lf 1062942977796046890) (lf 10035172900632860393480)) (node (lf 1089973376620322978) (lf 102262098051096) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134705007206549) (lf 8265123247394833252438) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023543) (lf 114358604922892) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 981879287706239020) (lf 114361155158066) (lf 1269787)) (node (lf 1126002723126591642) (lf 927827290380402716) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709890977949) (lf 11946156082) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719085) (lf 936839991890591764) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509830169) (lf 1135026965952036954) (lf 14764703804) (lf 6509830169)) (node (lf 8486466154191170060422) (lf 981879284283686956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 7453223270889304653832) (lf 15906709733) (lf 15906709733)) (node (lf 3408153) (lf 6789149506826970382372) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 91270471270436) (lf 155653)) (node (lf 1319057) (lf 138549404860528) (lf 1098999263142838332) (lf 1319057)) (node (lf 57729259986953) (lf 1116987273641852972) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 8707601867903835865096) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885787659) (lf 3178845) (lf 127554355527716) (lf 2885787659)) (node (lf 26941055131661) (lf 1008885487811264528) (lf 129757942218856) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 9298113886230101524552) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307833233580) (lf 936859782294880264) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 79724190736521) (lf 1008895936393117712) (lf 882803388063301680) (lf 79724190736521)) (node (lf 3825623077) (lf 1008916274136809496) (lf 3825623077) (lf 3825623077)) (node (lf 1098995421161226388) (lf 9298276023513268551766) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130791) (lf 1098955282677366796) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361555) (lf 107213927350316) (lf 107764085456946) (lf 10537361555)) (node (lf 68723570860077) (lf 1116978477548535836) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890928797) (lf 778300) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609606975724) (lf 828743699055116308) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 7158066364012550996100) (lf 3506477) (lf 11006246948) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1134986279256260624) (lf 1062963874422947908) (lf 1368103)) (node (lf 936859236700815496) (lf 8265069182209072152622) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15503777959) (lf 8560054936911655288840) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957921293) (lf 3260781) (lf 1044926379994775590) (lf 24740957921293)) (node (lf 59926403915789) (lf 774704900767711256) (lf 59926403915789) (lf 59926403915789)) (node (lf 63228026200147) (lf 981897974504865868) (lf 63228026200147) (lf 63228026200147)) (node (lf 62129856946281) (lf 8707854069482969071624) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570453523) (lf 107214597963800) (lf 13959135280) (lf 5570453523)) (node (lf 7852236837) (lf 1117009263874179096) (lf 7852236837) (lf 7852236837)) (node (lf 51133398278219) (lf 1062924286098661384) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710125199416) (lf 8117450174931155845132) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 85837127537679366701088780) (lf 107214598144054) (lf 129754318340146) (lf 85837127537679366701088780)) (node (lf 581699) (lf 9298140883638609985564) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 14093639762) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 7748434233061047418900) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 828752495416639524) (lf 11074183301)) (node (lf 3825606695) (lf 8043555114444149587984) (lf 127556637229126) (lf 3825606695)) (node (lf 120410416439435) (lf 1008906378532192310) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355080077512) (lf 936846588155150344) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 1062940778772791334) (lf 6346382602072256233604)) (node (lf 91277957943850287122169894) (lf 94563100622872) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 120410953375891) (lf 1117015860944044108) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880275) (lf 738667307924226060) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704491029) (lf 774708756574732316) (lf 114362765885488) (lf 5704491029)) (node (lf 828762948696850582) (lf 7600833263271384809500) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029609626) (lf 891794096455729172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 115458116829196) (lf 8389615675) (lf 8389615675))) (node (node (lf 990878240020267148) (lf 1008908582051905594) (lf 8707773031077955321912) (lf 990878240020267148)) (node (lf 125908377182341) (lf 7896026213243641315372) (lf 125908377182341) (lf 125908377182341)) (node (lf 942147) (lf 6567671468958578475016) (lf 942147) (lf 942147)) (node (lf 17249050873) (lf 107762072190996) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1122313) (lf 3359055) (lf 8707745998485074772004) (lf 1122313)) (node (lf 10920940896786848202760) (lf 7822239221555506102288) (lf 14765654108) (lf 10920940896786848202760)) (node (lf 59928551661581) (lf 8265069188806141919290) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 990866690986704904) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 89619861536784) (lf 134151559610406) (lf 11745222795)) (node (lf 3288702993) (lf 1116988373152940056) (lf 3288702993) (lf 3288702993)) (node (lf 64327135043605) (lf 8043744303011894837332) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 8707610877302113878028) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159239) (lf 1116999920441557020) (lf 16375513136) (lf 12282159239)) (node (lf 16644513974) (lf 7379535384781250838556) (lf 16644513974) (lf 16644513974)) (node (lf 68725987057741) (lf 11140849702) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329366077) (lf 7305649324896429572116) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319055) (lf 138551552344140) (lf 1098986069003108412) (lf 1319055)) (node (lf 127007486189767) (lf 7822347323339725979692) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990819) (lf 81372987424776) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 115458653700116) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 9002758795676143108132) (lf 1204357)) (node (lf 319523) (lf 783705503086870544) (lf 7453376426261984362564) (lf 319523)) (node (lf 1477237857281671176) (lf 9150404811357684154414) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 15369543845) (lf 6567788562548890320904) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3375457) (lf 8707854084876131860516) (lf 9597722763)) (node (lf 59926403964965) (lf 7896134284241535614992) (lf 9003056064037875679324) (lf 59926403964965)) (node (lf 8781650092016033906830) (lf 9298122893429356281928) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 9002920909869565952008) (lf 1957999) (lf 1957999))) (node (node (lf 114908697043081) (lf 1116999919636250640) (lf 1044932977064558640) (lf 114908697043081)) (node (lf 4094058517) (lf 117653516156952) (lf 4094058517) (lf 4094058517)) (node (lf 12618104422856248672278) (lf 1117015860944175200) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880247) (lf 101164465455116) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627475) (lf 1135014320024813612) (lf 9002902918560800620594) (lf 12550627475)) (node (lf 8389107741) (lf 8265069172313467502620) (lf 8389107741) (lf 8389107741)) (node (lf 1008927827197329564) (lf 990899676537126980) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153060609204256988) (lf 909808493555744788) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1098968476816900132) (lf 1409392645)) (node (lf 100617059360903) (lf 702640711807500304) (lf 129755526299716) (lf 100617059360903)) (node (lf 1044949476249731208) (lf 8265096203806836424750) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8121032807) (lf 882780298319101960) (lf 8121032807) (lf 8121032807))) (node (node (lf 81000833945388945089052676) (lf 3408241) (lf 7453286337776762372134) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 900805692213133336) (lf 95119232770189) (lf 95119232770189)) (node (lf 63228026183699) (lf 1008922871206674508) (lf 63228026183699) (lf 63228026183699)) (node (lf 13577312605488510992432) (lf 9003074032256896827400) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161191059) (lf 113262784528408) (lf 129749620326448) (lf 14161191059)) (node (lf 11363716799950965997588) (lf 1008926169741606936) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 104576584825608357357895706) (lf 747674510333100044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283625) (lf 936857583540027404) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736230924) (lf 981884785264377910) (lf 114361557811256) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 1116978477548830748) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450695200) (lf 14764728412) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 828743699323617300) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 8707691955289546227748) (lf 4764803079)) (node (lf 7046897703) (lf 9297933711458680799248) (lf 1062963874825601098) (lf 7046897703)) (node (lf 981897982089117834) (lf 954863184077553718) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742763) (lf 8707664918298619166728) (lf 7315742763) (lf 7315742763))) (node (node (lf 774704907278172292) (lf 3375485) (lf 8560172046994641551398) (lf 774704907278172292)) (node (lf 131403384971431) (lf 981879282806915096) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206032956583854226) (lf 1135043453861691468) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 7231862344203410636812) (lf 16309182643) (lf 16309182643))) (node (node (lf 85771907383428) (lf 878301993364799516) (lf 1098989367538040880) (lf 85771907383428)) (node (lf 1107986125593821334) (lf 774704905331245084) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555817037) (lf 990873288258060308) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599019) (lf 134149814779916) (lf 16980599019) (lf 16980599019))) (node (node (lf 270351) (lf 1135014320964337722) (lf 115461069619256) (lf 270351)) (node (lf 8412670170696942895236) (lf 9150422824656682041388) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 76974940848136) (lf 1925349) (lf 1925349)) (node (lf 2105593) (lf 108861583835156) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40133852274697) (lf 3162451) (lf 111061680865316) (lf 40133852274697)) (node (lf 90068884532266470469812234) (lf 837748700628860944) (lf 1062970472298020956) (lf 90068884532266470469812234)) (node (lf 12249124504285601103884) (lf 927851479636213832) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727060930605) (lf 7305793433487435923464) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892968591) (lf 878296495001272336) (lf 93462515286058) (lf 13892968591)) (node (lf 1466419) (lf 1008906378532012056) (lf 1466419) (lf 1466419)) (node (lf 134705007206611) (lf 981901274516242516) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664461525) (lf 936842190377009164) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31337759285257) (lf 878301994438541356) (lf 1062977062656868400) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 7600959364060951412764) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51132995575837) (lf 6375833648) (lf 51132995575837) (lf 51132995575837)) (node (lf 114852675792889672658419772) (lf 8560027921910960783380) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826971) (lf 963886881576763476) (lf 1062960569982206012) (lf 1826971)) (node (lf 127007083520135) (lf 8043735273822407524396) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852597349) (lf 9002677715489687502856) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 129752305074196) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 8707628904894762926116) (lf 1204359)) (node (lf 1400995) (lf 79169937670160) (lf 936859786321412164) (lf 1400995)) (node (lf 128107132035271) (lf 7822320302841473335342) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 7453232278088559411208) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3490145) (lf 765703200144965670) (lf 11476787339)) (node (lf 33538393350181) (lf 8265105194513416765456) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085524113) (lf 1008916275210747976) (lf 123709085524113) (lf 123709085524113)) (node (lf 7584210991) (lf 1098992667415445512) (lf 7584210991) (lf 7584210991))) (node (node (lf 7674566190327676371080) (lf 89620666875928) (lf 114361557778480) (lf 7674566190327676371080)) (node (lf 7852154901) (lf 136347495530520) (lf 7852154901) (lf 7852154901)) (node (lf 118211661586583) (lf 666607518017028104) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 909804095509331980) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698373275) (lf 95668450983982) (lf 13960101938) (lf 14698373275)) (node (lf 516143) (lf 954848890426392604) (lf 516143) (lf 516143)) (node (lf 1135030266232471708) (lf 1062958370959122502) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1056863) (lf 1044916484390125588) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 7305712384087305895972) (lf 4630814725)) (node (lf 1035927981531652258) (lf 9150287701274697891856) (lf 8707908145663846449220) (lf 1035927981531652258)) (node (lf 50032947060747) (lf 8265105211006091182126) (lf 50032947060747) (lf 50032947060747)) (node (lf 8121032777) (lf 990866690986606600) (lf 8121032777) (lf 8121032777))) (node (node (lf 81000834017453136398098436) (lf 3506545) (lf 8560118003799113007142) (lf 81000834017453136398098436)) (node (lf 95119165653132) (lf 963856087935844376) (lf 95119165653132) (lf 95119165653132)) (node (lf 102158438020455122562727954) (lf 981902372551442508) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 7231790286609372577804) (lf 1990771) (lf 1990771))) (node (node (lf 14161240211) (lf 119859854393368) (lf 945863679390810160) (lf 14161240211)) (node (lf 101717107957927) (lf 1117015860944044056) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139083) (lf 9396019212) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315284712) (lf 8707773006888699510796) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88521223348365) (lf 1116999922186387510) (lf 7453367412465659838520) (lf 88521223348365)) (node (lf 46734412161093) (lf 783720898263105580) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890896033) (lf 16375513183) (lf 123709890896033) (lf 123709890896033)) (node (lf 1153058960071049438) (lf 882786895388966932) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 11208302727) (lf 3490121) (lf 990882084149493796) (lf 11208302727)) (node (lf 7046832165) (lf 7600842263873569800208) (lf 134153975529546) (lf 7046832165)) (node (lf 51132458688581) (lf 900822187572265018) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726091) (lf 7453313342881852227592) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973575) (lf 3473789) (lf 8560199068592405823526) (lf 1140973575)) (node (lf 130853629149326) (lf 1135001672419213336) (lf 130853629149326) (lf 130853629149326)) (node (lf 64327672045651) (lf 8043744299713359953998) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389566579) (lf 8560027917512914272268) (lf 8389566579) (lf 8389566579))) (node (node (lf 954848892909928580) (lf 927848736091652124) (lf 129756331606064) (lf 954848892909928580)) (node (lf 8120639543) (lf 7822203199355556839452) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605909) (lf 90166329212964) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315707) (lf 9003074034455920082956) (lf 16846315707) (lf 16846315707))) (node (node (lf 778267) (lf 116561319460940) (lf 134152767569976) (lf 778267)) (node (lf 56630151028807) (lf 927836086473424940) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925351) (lf 9002641686692668473352) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 8560199058696801173524) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110510650499205) (lf 3391829) (lf 9002920925262728740900) (lf 110510650499205)) (node (lf 102815948431499) (lf 7822320286348798918672) (lf 1099008065410072684) (lf 102815948431499)) (node (lf 12322920488879339945998) (lf 1008916274136842312) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 110016382146554406048989228) (lf 107761266884616) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 26939175854093) (lf 878304191582781456) (lf 101166478721066) (lf 26939175854093)) (node (lf 102816619585683) (lf 102259682131992) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470319253) (lf 1117009263874408532) (lf 134704470319253) (lf 134704470319253)) (node (lf 1117027414004498644) (lf 76969840869388) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10330428896601853558792) (lf 927848737165393964) (lf 101167015591986) (lf 10330428896601853558792)) (node (lf 137451504287914) (lf 8265042150715703230492) (lf 137451504287914) (lf 137451504287914)) (node (lf 105180088500219139439820828) (lf 778288) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 139105067245805) (lf 747678906030800916) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2214830097) (lf 1008926176385433690) (lf 129756331606076) (lf 2214830097)) (node (lf 8486466157489772093634) (lf 8265105209906579554348) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315693605) (lf 6789140484234552836104) (lf 7315693605) (lf 7315693605)) (node (lf 3522833) (lf 9003056024455457079316) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335435) (lf 3309867) (lf 90163980402724) (lf 1335435)) (node (lf 94569074278532) (lf 981863889643962384) (lf 9002920942854914785348) (lf 94569074278532)) (node (lf 114912455598217) (lf 95665028431918) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 8560036922513145774088) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3309923) (lf 882796790993518630) (lf 13624500363)) (node (lf 59927477755949) (lf 1008885488885170192) (lf 59927477755949) (lf 59927477755949)) (node (lf 1008921229322158224) (lf 1135017065582559304) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16040911055) (lf 127552476479496) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 94568939094040) (lf 1098979471933243440) (lf 1204243)) (node (lf 3825508373) (lf 1117005965339246616) (lf 3825508373) (lf 3825508373)) (node (lf 1108007568553951382) (lf 945830694914506760) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943288) (lf 1062926485121630220) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237020685) (lf 95668451278894) (lf 115460666966066) (lf 51129237020685)) (node (lf 2097312) (lf 8265105201110486532124) (lf 2097312) (lf 2097312)) (node (lf 778319) (lf 1062960569982378058) (lf 778319) (lf 778319)) (node (lf 974959) (lf 801722101559345172) (lf 974959) (lf 974959)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 8117369123332002562084) (lf 13221568645)) (node (lf 3288653861) (lf 7379472327789397770256) (lf 945870284245319750) (lf 3288653861)) (node (lf 99740291179273090748661770) (lf 9298167915131978907694) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093924) (lf 801715504489578504) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 86321394720901) (lf 3252619) (lf 909818389160493094) (lf 86321394720901)) (node (lf 1062944631225090188) (lf 1116978477548142616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 118211795902611) (lf 1008926169741606988) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577896691) (lf 8117234002149041668108) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946361877) (lf 13087146008) (lf 1062957271447273520) (lf 1946361877)) (node (lf 135802102669479) (lf 6420241642551826022428) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 747678908379611156) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315186360) (lf 990906276626792460) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 720662262378037388) (lf 927848738104918074) (lf 8707746009480191049784) (lf 720662262378037388)) (node (lf 97926681115941660810297348) (lf 9150368781461153497132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 5460866824533992112136) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 990873288056471572) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208417415) (lf 3260747) (lf 7453367401470543560740) (lf 11208417415)) (node (lf 3825606665) (lf 783705507516235792) (lf 9003074068540780544074) (lf 3825606665)) (node (lf 51132458688525) (lf 1008908577555447866) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250187) (lf 8560117987306438590472) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956875) (lf 3383707) (lf 1062963872409681958) (lf 9731956875)) (node (lf 62125695688749) (lf 927837185984806936) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327135158293) (lf 1008919573745631310) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389566549) (lf 747674507984289804) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838675991) (lf 1008895937198424092) (lf 1098993765584617520) (lf 5838675991)) (node (lf 991289) (lf 819740899189112860) (lf 991289) (lf 991289)) (node (lf 68725718605853) (lf 945846088077295652) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 6567779561946705330196) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778255) (lf 123158389325900) (lf 13153894460) (lf 778255)) (node (lf 98531217785703672605851654) (lf 1008900880974053420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990891) (lf 6567707497755597504520) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 990906277163663380) (lf 3285391) (lf 3285391)))) (node (node (node (lf 109960357789828) (lf 3359067) (lf 1098992669294493732) (lf 109960357789828)) (node (lf 8633913991695749628042) (lf 9298059812248247402512) (lf 9003056058540317540434) (lf 8633913991695749628042)) (node (lf 114912858300559) (lf 7896134315027861192776) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127639725) (lf 9002893888271801679880) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10035244958226898321416) (lf 927848735286345744) (lf 1062963872678117418) (lf 10035244958226898321416)) (node (lf 1089971177395601554) (lf 1116994970222805016) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 981902374027870294) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147479) (lf 9395634188) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959660571) (lf 981891932693938220) (lf 11945869362) (lf 3959660571)) (node (lf 4094124077) (lf 954848888547278876) (lf 4094124077) (lf 4094124077)) (node (lf 139103053766869) (lf 12348809272) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719069) (lf 91269397528596) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509830161) (lf 123158389456992) (lf 15570108476) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 9298140892434703007788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443580645) (lf 936838891573641224) (lf 16443580645) (lf 16443580645)) (node (lf 3424537) (lf 747687702123823140) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 8117315080136474017828) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 1135043458626453624) (lf 1062977062656868412) (lf 15100813457)) (node (lf 57729259970569) (lf 1135001672419770412) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 9002749773083725561864) (lf 15906676901) (lf 15906676901))) (node (node (lf 5033271307) (lf 3244381) (lf 129753378816036) (lf 5033271307)) (node (lf 59926672416811) (lf 79172354015248) (lf 134155988795496) (lf 59926672416811)) (node (lf 8191291231262545068174) (lf 8043744296414825070664) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554371817644) (lf 111059801817096) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 114908697059469) (lf 1008913528579162128) (lf 909824986230177840) (lf 114908697059469)) (node (lf 3825623061) (lf 109958679560216) (lf 3825623061) (lf 3825623061)) (node (lf 9003002017000365523092) (lf 1008926170815397978) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130775) (lf 7231952416195958210572) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361547) (lf 1116987276527599660) (lf 9002893911361545863218) (lf 10537361547)) (node (lf 68723570860061) (lf 1134992876326453276) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218653) (lf 120952655151164) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975708) (lf 81367887380500) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1089541) (lf 3359023) (lf 990882084149395492) (lf 1089541)) (node (lf 3691372583) (lf 6346382602065745772560) (lf 115461874925636) (lf 3691372583)) (node (lf 8560226109437932765320) (lf 927837188266770478) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 801715503818473480) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143965709) (lf 3342701) (lf 1098969576328527910) (lf 42333143965709)) (node (lf 59927477723149) (lf 783712100156669976) (lf 59927477723149) (lf 59927477723149)) (node (lf 50033483997203) (lf 1008919572671742028) (lf 50033483997203) (lf 50033483997203)) (node (lf 62129722695729) (lf 9003001974662858768392) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 107214866432024) (lf 491568) (lf 10134659219)) (node (lf 7852236821) (lf 1135023662652096536) (lf 7852236821) (lf 7852236821)) (node (lf 67626072694859) (lf 1098953083654234120) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554793) (lf 8560172032700990390284) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663781805736280084) (lf 927848737836482614) (lf 134152364916786) (lf 85837127663781805736280084)) (node (lf 614467) (lf 1008892085954936860) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 990907373118521426) (lf 1843297) (lf 1843297)) (node (lf 2105591) (lf 97866467393556) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 936849888569131044) (lf 13221666949)) (node (lf 3288653833) (lf 8264916043329066860560) (lf 9003056051943247773766) (lf 3288653833)) (node (lf 129206509461643) (lf 100063074943030) (lf 129206509461643) (lf 129206509461643)) (node (lf 1925227) (lf 7748434226463977652232) (lf 1925227) (lf 1925227))) (node (node (lf 702640716170477700) (lf 3473785) (lf 7453367402570055188518) (lf 702640716170477700)) (node (lf 91277957943850287122169870) (lf 927836086473162776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605092909203) (lf 1135030259721961548) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880243) (lf 6567779557548658819084) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980732527781374738436) (lf 878296495806578716) (lf 13556596784) (lf 83418980732527781374738436)) (node (lf 1107986675685277862) (lf 7822194192156302082076) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956382669815962) (lf 909808494965243924) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332443) (lf 120955675049996) (lf 8255332443) (lf 8255332443))) (node (node (lf 990879889489035404) (lf 102265521045562) (lf 13960151096) (lf 990879889489035404)) (node (lf 1026937276696404162) (lf 819749697698054188) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 942115) (lf 630578718649188360) (lf 942115) (lf 942115)) (node (lf 17249050849) (lf 8117450179329202356244) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13745036271623) (lf 3408207) (lf 9002893903664964468772) (lf 13745036271623)) (node (lf 1400875) (lf 819734304535265296) (lf 15570960488) (lf 1400875)) (node (lf 59929625468941) (lf 954865383100809274) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722712141) (lf 1044909887320457224) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13892706443) (lf 107212047581200) (lf 8560280133385698639910) (lf 13892706443)) (node (lf 7583703085) (lf 1135002771930857496) (lf 7583703085) (lf 7583703085)) (node (lf 12544308438262509879316) (lf 8265105231896812109908) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104933028069) (lf 9002758782482003574796) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642887) (lf 1135014318951071772) (lf 1044956066809086000) (lf 14429642887)) (node (lf 1531963) (lf 837755297698627612) (lf 1531963) (lf 1531963)) (node (lf 53332555702301) (lf 909820589593149482) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727329235005) (lf 7453223277486374420500) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826977) (lf 1008919577168183374) (lf 13288128572) (lf 1826977)) (node (lf 113812943986823) (lf 7896134299634698403884) (lf 113812943986823) (lf 113812943986823)) (node (lf 8929278100447367282850) (lf 8117233999950018412552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 9002956945263654748180) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 765702099828031524) (lf 1335429)) (node (lf 352291) (lf 819734300642705424) (lf 936857587298123844) (lf 352291)) (node (lf 114912455614661) (lf 9297978763947629002798) (lf 114912455614661) (lf 114912455614661)) (node (lf 9003074085041038983332) (lf 6789149491433807593480) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10403029131) (lf 3408225) (lf 9003001990056021557284) (lf 10403029131)) (node (lf 33538124898317) (lf 954842293356625936) (lf 9003074078436385194076) (lf 33538124898317)) (node (lf 123709085573321) (lf 8265123239698251857992) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211051) (lf 13959757832) (lf 7584211051) (lf 7584211051))) (node (node (lf 114909770817677) (lf 1134996725959720976) (lf 1062947375842476080) (lf 114909770817677)) (node (lf 7852236851) (lf 119852807847960) (lf 7852236851) (lf 7852236851)) (node (lf 12618104422856248573974) (lf 1135030259722092640) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781975) (lf 8117396131735627300876) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111123) (lf 819750800632234030) (lf 111062620389426) (lf 14698111123)) (node (lf 68723570745373) (lf 7896161312436369653788) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298167940976811344028) (lf 1062957271447494724) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1056891) (lf 114359141793812) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 6789203550022498926628) (lf 2483134469)) (node (lf 127005875364007) (lf 7822122127965194256400) (lf 134153572876356) (lf 127005875364007)) (node (lf 1663051) (lf 954858786031042606) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 909801896485978120) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000834017446539126980612) (lf 3441009) (lf 8560090982201348735014) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 85767007469592) (lf 130303739125925) (lf 130303739125925)) (node (lf 102158438020456222141603906) (lf 116555749425228) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242032) (lf 6051198665889813790732) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 12013723795) (lf 117658683621400) (lf 134148203708464) (lf 12013723795)) (node (lf 1499191) (lf 119854284357656) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 765688908842614796) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283577) (lf 936859782563315724) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 86322065875085) (lf 1008906383028650038) (lf 12348522552) (lf 86322065875085)) (node (lf 1663171) (lf 1134992876326748188) (lf 1663171) (lf 1663171)) (node (lf 12987084341976450695200) (lf 15570108479) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 936849887495389204) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4765048839) (lf 3260743) (lf 9002839860469435924516) (lf 4765048839)) (node (lf 7046750217) (lf 6715398548333900709904) (lf 120959835799626) (lf 7046750217)) (node (lf 1053955576127045770) (lf 1116992771199991862) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7181262891) (lf 9002812823478508863496) (lf 7181262891) (lf 7181262891))) (node (node (lf 774704907479523460) (lf 3391869) (lf 9002893904764476096550) (lf 774704907479523460)) (node (lf 131403384938639) (lf 1008900880973791256) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056095482002) (lf 7896161339924160348238) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 7453223273088327909388) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954848892909928580) (lf 837759151358033948) (lf 1703984) (lf 954848892909928580)) (node (lf 1515577) (lf 9150359765465805717532) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 1062930883168428052) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 8707854071681992327180) (lf 16980599003) (lf 16980599003))) (node (node (lf 778273) (lf 1008916278633300040) (lf 120958627840056) (lf 778273)) (node (lf 1026937276495052932) (lf 900814488574951468) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990885) (lf 8117197971152999383048) (lf 1990885) (lf 1990885)) (node (lf 2105569) (lf 9002902902068126203924) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4899086345) (lf 3195219) (lf 8117477209723059650596) (lf 4899086345)) (node (lf 102816082665643) (lf 7822257235954015617040) (lf 1098999269317050460) (lf 102816082665643)) (node (lf 1695823) (lf 954873077803089992) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 7453367386077380771848) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7600842263877932630150) (lf 783715955024183312) (lf 11408900138) (lf 7600842263877932630150)) (node (lf 3959873587) (lf 100063074762776) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785941) (lf 9298140914424935563348) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298276040563618513108) (lf 8707628891700623392780) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 84626873552489231146975240) (lf 837764099630121004) (lf 1099005860212703280) (lf 84626873552489231146975240)) (node (lf 102816351084699) (lf 7822320292945868685340) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718556701) (lf 107758515421232) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 9002749779680795328532) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237135) (lf 1117009268907638868) (lf 1703996) (lf 1237135)) (node (lf 127008023109831) (lf 954857686519414828) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258181) (lf 6125057697579801018376) (lf 7047258181) (lf 7047258181)) (node (lf 3440913) (lf 134150351650836) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 9002776810074652622884) (lf 1335431)) (node (lf 1466531) (lf 927820693310210064) (lf 111063828348996) (lf 1466531)) (node (lf 114912455614601) (lf 900815590502498350) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 7748380183268449107976) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3514795) (lf 8560054953404329705510) (lf 13624270987)) (node (lf 26941055082509) (lf 963849492611383312) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159329751240) (lf 9150593976835685220424) (lf 123159329751240) (lf 123159329751240)) (node (lf 7449731119) (lf 8117513223126915891208) (lf 7449731119) (lf 7449731119))) (node (node (lf 936836693155233932) (lf 85766403489816) (lf 12348489776) (lf 936836693155233932)) (node (lf 4094107685) (lf 138546787221528) (lf 4094107685) (lf 4094107685)) (node (lf 135804116066455) (lf 74773166424072) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 114358605021196) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 963865988708352046) (lf 990906279176929330) (lf 1286173)) (node (lf 1507488) (lf 9150539909450900865052) (lf 1507488) (lf 1507488)) (node (lf 794719) (lf 945866978798223434) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 1062930883168043028) (lf 1007735) (lf 1007735)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 7453286336677250744356) (lf 9463472261)) (node (lf 1035923583015338118) (lf 6420241635954756255760) (lf 9003056050843736145988) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 963865985285799982) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835915977) (lf 1044909887320358920) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 86321394720907) (lf 3539313) (lf 8707691956389057855526) (lf 86321394720907)) (node (lf 129753983303844) (lf 981870486713761816) (lf 129753983303844) (lf 129753983303844)) (node (lf 102158438020456222074355730) (lf 1008923970718318668) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 7453151215494289850380) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 123156241842200) (lf 13153894448) (lf 14161436819)) (node (lf 101717107957911) (lf 136347495825432) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 990868890211549196) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302812360888) (lf 9002920912068589207564) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506840682645) (lf 1135007172595253302) (lf 936856486981173304) (lf 121506840682645)) (node (lf 97926681115943860034904130) (lf 7822203208151649861676) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1013431976714698912) (lf 1062970465587003455) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2105473) (lf 909808493555843092) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355786375) (lf 3539273) (lf 1044925280483246116) (lf 13355786375)) (node (lf 3825508361) (lf 7822203192758487072784) (lf 8707854105766852788298) (lf 3825508361)) (node (lf 59928551710789) (lf 9150485882748046737466) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 936849886690082824) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154255887) (lf 3506557) (lf 9002920926362240368678) (lf 3154255887)) (node (lf 130853629116558) (lf 819750793317302296) (lf 130853629116558) (lf 130853629116558)) (node (lf 51132995624981) (lf 8265105228598277226574) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 8707601870102859120652) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116558702747780) (lf 963877533110681628) (lf 134154378182704) (lf 116558702747780)) (node (lf 3825655833) (lf 783712104586002460) (lf 3825655833) (lf 3825655833)) (node (lf 51133398294557) (lf 882795693293994020) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250203) (lf 6125057704176870785044) (lf 16846250203) (lf 16846250203))) (node (node (lf 188431) (lf 117660831105100) (lf 8707854095871248138296) (lf 188431)) (node (lf 56630687948871) (lf 954857684640301100) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990887) (lf 6051198663690790535176) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 8707773011286746021908) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79174032212100) (lf 3424597) (lf 13959987236) (lf 79174032212100)) (node (lf 129205167038635) (lf 8265042144118633463824) (lf 127557442535506) (lf 129205167038635)) (node (lf 12322920488879339913230) (lf 109958679593032) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 110016824881924623630434348) (lf 8117450172732132589576) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 26939175854089) (lf 900827137522073616) (lf 114360618287146) (lf 26939175854089)) (node (lf 133603213598867) (lf 954865381221548056) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206597) (lf 1135023662652325972) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513980628) (lf 882782497342357516) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10330428900450345598984) (lf 963864889196724268) (lf 9002839868166017318962) (lf 10330428900450345598984)) (node (lf 137451504287898) (lf 900805694897848348) (lf 137451504287898) (lf 137451504287898)) (node (lf 123709890978005) (lf 120952655151152) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067245789) (lf 7231871355800711905300) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6509830173) (lf 119857707090010) (lf 134154378182716) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 963864885774172204) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852564549) (lf 738665109706276872) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 747687701318516772) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597579) (lf 3326251) (lf 882795691481890852) (lf 1597579)) (node (lf 125355869642914) (lf 1008885487810838544) (lf 13960249412) (lf 125355869642914)) (node (lf 128106595131529) (lf 1116988373153185838) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 8707610875103090622472) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 114360349753382) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 1116971880479064080) (lf 59926672416781) (lf 59926672416781)) (node (lf 123159329702032) (lf 9298276015816687157320) (lf 123159329702032) (lf 123159329702032)) (node (lf 16040911023) (lf 129751499767816) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 94562496643096) (lf 107756703416368) (lf 1812111379)) (node (lf 7852204069) (lf 981901273039798296) (lf 7852204069) (lf 7852204069)) (node (lf 1108007568553853078) (lf 9127583752) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259515448) (lf 7453367388276404027404) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51131384569877) (lf 1116988376039227438) (lf 9002956961756329164850) (lf 51131384569877)) (node (lf 17181376672) (lf 963856089681149980) (lf 17181376672) (lf 17181376672)) (node (lf 1843423) (lf 115462680338514) (lf 1843423) (lf 1843423)) (node (lf 974943) (lf 7231925398996240449556) (lf 974943) (lf 974943)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 8560090981101837107236) (lf 10000375941)) (node (lf 3825524773) (lf 774698305845559312) (lf 13960265798) (lf 3825524773)) (node (lf 99740291233316286277107722) (lf 1116988373153480750) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 128108541542600) (lf 7231925392399170682888) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95117487743109) (lf 3375481) (lf 114360349851686) (lf 95117487743109)) (node (lf 129753983254668) (lf 783720896249823256) (lf 129753983254668) (lf 129753983254668)) (node (lf 133605361361107) (lf 119854284357708) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 8707529812508821061644) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 136350381572120) (lf 1098986069003108400) (lf 46731190542357)) (node (lf 135802102669463) (lf 6715389547731715719196) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675210) (lf 81370236190740) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410180968632) (lf 1044949472155336716) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8117288054694580748428) (lf 954870335869190202) (lf 108863999754296) (lf 8117288054694580748428)) (node (lf 97926681115943859833552900) (lf 9297942734051098345516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 6051162634893771505672) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 1044916484390223892) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 107763145932836) (lf 13355901063)) (node (lf 7046897713) (lf 9150368766067990708240) (lf 14094565458) (lf 7046897713)) (node (lf 59928551710733) (lf 102262098198586) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250155) (lf 8707691939896383438856) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956871) (lf 3441023) (lf 120957419880486) (lf 9731956871)) (node (lf 3288719377) (lf 954858784151683096) (lf 3288719377) (lf 3288719377)) (node (lf 64327672045637) (lf 9150593980134220103758) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434676557187077582389332) (lf 7231871351402665394188) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838921751) (lf 1008913529384468508) (lf 14764703792) (lf 5838921751)) (node (lf 8120639513) (lf 7822239228152575868956) (lf 8120639513) (lf 8120639513)) (node (lf 53332555767885) (lf 11006631972) (lf 53332555767885) (lf 53332555767885)) (node (lf 2072701) (lf 6789140490831622602772) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614215221262) (lf 13087146060) (lf 990899676335603772) (lf 86441664369572614215221262)) (node (lf 98531217821732469624815622) (lf 94565516804140) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 6789068426640514777096) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 1044949472692207636) (lf 3293443) (lf 3293443)))) (node (node (node (lf 109960827576454) (lf 3391835) (lf 115459727441956) (lf 109960827576454)) (node (lf 1417261) (lf 954842291477512208) (lf 127558113624156) (lf 1417261)) (node (lf 131405666967751) (lf 8265069196502723313736) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127590573) (lf 936857583271591944) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10035244966473436872716) (lf 954870333050617872) (lf 129753781469226) (lf 10035244966473436872716)) (node (lf 1089973376418857106) (lf 109956263641112) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098999269653364932) (lf 9298140915524447191126) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147447) (lf 990868890009862156) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107144219) (lf 1008900885470511148) (lf 990889780730888242) (lf 6107144219)) (node (lf 4094124061) (lf 981870486714155036) (lf 4094124061) (lf 4094124061)) (node (lf 121510733455517) (lf 14966784056) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224653533) (lf 8560036929110215540756) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10805813393) (lf 1117015865977405536) (lf 15838576700) (lf 10805813393)) (node (lf 1646665) (lf 1008900882047959084) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 90169080578056) (lf 15638241477) (lf 15638241477)) (node (lf 3473689) (lf 7231871364596804927524) (lf 3473689) (lf 3473689)))))))
set_option maxRecDepth 524288 in
private def p34636 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27c2e285c3023a18a422c83d50fb2474c436860e914709b41b382fe90db00c4986930a90b3118c22a92ee8fcf17442e784d109b24be204fc09f23a61f6630392f2813f047404192f723aa17a496f90490c1a46e41d192f107aa053c41f88410fa61f6444d88590fce470404e809321ea3c34107864d00620a4c05785c901e2184404f91bf082e471a0a7c3a3076e13440a74859a38e192c08e92df209218348dc92f10746020c00992f723aa17a442c889b087a11bc45191bf0c2210042e4886d041e43d48d78765012219e41538f0c914717442e5841707f121b61d18083003617a42e885cf1142228c3e987d910b2210421f83b70a46134426c92ec823b4bdc8ea9307023a21b482452e98c9619d2436c5d30ba20ca41898fb122ea00e409580248cef11648e0411da60e4bdc8ea85d30ba2181c01d91d3004a4c3c974827f023a18348dc83a30c0e474c2f485d10b9a19dc78682ad235e43d43b2864d0ce6228445187d30fb221b4420930908ae11848e091cf08a2148c29791cd09b21adc25a530987464b8c7d8830f025645d233bc27f08ca00c498988410fb2228c9848676a6270e8c97183bf1f62136409691cca6231d9433b530f8ba600ec10e530d853e445a985c5e90c0e474c98193098eca46ba983c0552166092488b5305821a0322981c3bb260319e497fc84125fb22f445152fb850e445a96fd2f725bd4bae975881a87ab0ffc1ea52f78c164bce8248255222d4bc622b846525df47040498f0ca5cf412496fd1d51aff0c948d746d58e2605a41a443d587aa470404e809321ea3c3436a82930516474c30390488dab0f548e092f310821f643f380931e1a4b7c04192f1015d0f5696f83a30bd2172c041801f002635fc41f88410fa61f6442c889b11464b9c8e886010bf617f482491d323aa082c977864b0cf210f436a846f0b920fe41ea91bea5cf4b7c6bf883f0fa621641d185cb0106007c0098401237e0fe4237843d0c9e192c87a91d30122181c786904925ce0a5c88b52e78c9e43d40488f0d10821f643f3808325ee02ba96fc03100564b9a6bfc3a30bd2172c041801f002635fc8ea86030bfa182c8e991d12092192c20092ef237e0fe4237843d10b21f4c45086330ce935fe1d185e9077e13442e7801f00364b8c26f84d91f62473c8e684cd1afe46fc20192df25cf471c72c92e51e1935fe00f85cf003613340c984cb0b96004c0058d7f07f2145407381f1036e055296fc5230746020c200840323a2396497386010bf603c482491d325de192c05792df087d4bce1d185e90b9e007c00d80931e1a00c41df84d125e646fc20091d10bfa475426f84d9239e4be68e6852f09994bce2e5801f00260fe423c91c6813f020c30686010c0e46e48e891d30746193404f8f0d0126470497c83bb107e1f4c42c92f2a5f3101c8e392e51cb14bd642c92eb919620fa04fc60123a218348dc85cb003e004c9758401238e46fc1fc84790026002c30091d10c1a46e497591c70b96007c20091bf07f2120405083a30c164754133801b23824bd41df92e3013e13447d8818702a94bae30391d30c9a18348dc83a30c0247441dd88410fb2228c97552f781e2004c005807b1cb203e488b52f5907e1f4c42c80830c9e4bce21e846f0932471a978c0f10026002c037807b1cb14bbe14682a521ea024478652ed899a4732975c67525d31a9c88b52e78026002c03c52e58026002c0868078829f0e8c9718fb10036002c1db83bb09be00c48e78f0d0376053a971c5f7006613941df52e18e2605a428e52df90b2232c3f252dd8e4e1cb43da52db80860f2a96cc15d0dfa4b5e0bb872325ab200444b88c882af1d3c2a141518c02087a040c157001a054203fc081001201fa969c59f0b754b3e1d792ce8cf7186c19d805d047119de33d85bd0ced4b46966814ca59f198404e844ea59b04a409381f089131a84244529b8b4a1a84246478d835e06d405d81f1024e4a6a3c5c78b0f4a1e3294dc213018e00940d781b525354b2e02f8024a557085c95552c98b4a1222962d2c5103522ae46e88aaa587232c42c48498fa6212242fc3ab10bd21ce10882208fbb1f74439484b8bfe4b0a3eac7d510954b1e33c8859258b232c45052c38756106c1e5485f8c1213f41e747e18fc2217a960c21104454afe0fd859700d616bc95ec1032577224c3f8c8b30fe11a2e0b1816700491a1e34585cd0d0d4ae60b2816100494ade3a7818b0a854ad60308238a56708041ce41db83b6074c3a2836d0ee24ac641a88dd11991be609582fc8de71be42e786f2a55f4ab477482a521e14ab614c829705023bba787d087204a0a7c7694e5b9e1e03e472d52ab82561b0c17e52a983c607a40e152a7830e062c22852a1a542471423291b4a543117c22c91bca2ef11948ed51738312061c950503183ca07ac0e14e818802101c7404303860645cc818905b060a460a821c7a504ea0de2181d17706360c0c18b9042a53f4a7c18d831720594a963d2818906ed40c6184831f20614a8e29289d8a2e745dc8b952a1825600942f182fea2ef45dc1878325205d45de827830b22ed4a7e80d8325223945ce8229173062646ca94ec059253701740f852998f561e940ca8542a52f010c1e75295807e0552949c2a7053a0a44774500f85220a74151900ea5034a4c7a5846325014a4e23284611e8d) (ReplayFast.packedGroup 6 0xfe61d683f887eb0eb41fa43f7875a0fda227c3af089d11461d78450899b0ec426645198b46146228dc5a30a35167e2cf85b88a8f16842a345438b42150a2a0c5a10a8115162d08544a54f0ebc95345b78b3e16da9e2c3ad27894e5e3039396a6eb08549ba53e98c164d02110c21104414f9e100934ea5c3168c97046b9842e1ae2425c043109519ee109867a90bf011c42f53e580724e2c0a653e38bfa1bc29f0c11900b24c7a9efc205073d4f760b993db91221ff646287fca7b34ad411c861b08514f5e0968154a7ab0b4407480e100ed08de2e58601278e08da9e9c03307794f462fe863d279f175c3784819918a206243dc89710f520be462882ea79b06240de48bb908a22ea9e5c605079d4f260c98156a78f01540308428859f1ed416781f0a78b018431283fca78703a40728024a7834c9c9d543bd87460ef29dfc0110ba24b029dec5d900324c7a821c1912085489e91384dd09b23f12913cfe509ca489a265c3b109954eee86584e51ef94ee60c980dd03e14ede0fb8899034e203e41e880ea76b1d441ba45b18b2e16c2320c61b0c814ece7be90c103363b829d8d22b1fd6138493f53af8b2e1f042d6871b275b2244461c8c511854eae2cb81f70ac616b2732c0c10389373e7328dcf033e06846de4dcf9bce066c6e753a98c3618f2732cde11b8e067473253a780aa4e9601c80769e6f115c2328f369d2f183474b44cb8d9a132a9d1c3b1075614129d0c187017606f29cfc5a30e1e0fa428f539da27e3e6426d915c899704dc265539b962a029c5115399875e19842f3539780820acc96053958076015403b481f9076207a9c9c049079d4e4609684cca71f004400c8076a71b4e1c9c4538b802a01da9c4c05504714e1e311861f0f694e1614e82a71d894e0e1d8812d09954e063a8837687371f241cd537f8762132a9bec2130c3608d29bdc0d705914de63a88378a6ef06240e153758cc2027413d53738f721b643b7529383fe030408b524584020e5a111c2110c16088a777d2451dde3bac1438f1c9ddf4a4c1418eeea48b3ba477a82911e0548461698f4f8d3e1a6c2f343b987460ee279ac42d085211fc1fe4f3394e62dac0528bce9e533ca4915840524213ca6203840324893c96786816d1d753c7e78f8f291e4a115c7a74f299e3e3ccc22a8f289e67116c78fcf351e66118478f5371808a05329b7c7ad0f4a1cf29b6ccbf1996153c661536b84c2091c77153699c3e38e41248ea8a6cf1eec3b7523388ba1164919536580624d82136c20f011609b29b1c6f30d8214029b0c5f3077d21164458844844318340248220a6bf182c378535d808208723fbc83b0fed3a5e02492c09cef3a5c75384d91ced4ad631292b4a6b705140d353598bf6186c3a6473b8f9e1cea9abc7c90f114d563e7820907394d4e34a839505c6035c16348ad919e2344456535181c2045a9a7c7c907394d362cb87c30b5d4d2e102839c8f1b030405d878d00b200929a4c5f10eca19e29a3c74d0f8a1ed22ddc7cf0b754d1639587330f6909ae045826aa6874d0c336866f198d4d0e5ee866b18054d061088045044116ee2cf82090b754cfe0718114a67b094c1238ffea677407c120909ca673179c3708680a66f04dc267433187260cc299ac02b07754cce1d6805b01da0ff2998c04125814cbe049844ca65b062c0c3844ca657168c3458025030a07c2413c8dd104d4ca62cb85af034a4c9e447932591a22022455c6b1115621923a6c74d0e96179a991c2052643038408c40cf8cb21a8a065c0cb0016033a98fc213046d4c76049844ea56b084c95a5145a2aa115c8a2531b8f9a0d8c1cf5309a63648949849214a6374c6c22c84571e814c6e92684651e5d4c6632e844f089600743a985e6a62f090483d53159ce23a1674984571d094c4e2fe87310c794c3e0e980fea61b1d3c2c087888237081408d530b82fe14b2984c45f08ae3c82983c69505c21ac297dc695044e0b22244c5a501da122297cc09308a14bde3a984bf0a85372e7388e9308ca372a979d2f3244a118c7a052f388c2119c79052f19e7a49b42329220a5df17ec976c6550d09225644b8894a5bf081408c51bf8f9a1d2c3708784a1eb00fc96680249aff1d240c0836a90db167c2c285b890b316843ad87b49037011c1e547e7844201243ecc0450a111f4e31b87348e7f1ba43c3473b84120e7a35cc6cd026e0bf2307c0e10bd3081408941c78d7a179c38286f4838b07140f081c68b8f184c02783de8b8b00fc0a6409f813e474430085fd25cd170610387cf092a4b4a04fc09f029e39621eac73f0f4e1cea0a7c261222d04763b184670cf1027e97b91d5013e46e4306886c813f4bdc8ea809f0b8a04742f4814f239e137c42c83d5076e20fc3e9881b0b823c3404886b921e9170604f85c525ee47540a791cf09be17a408e885907aa0edc41f87d31036183c3ec91c10b8e027487a414fa5ee475404f86b7239a047400d85d10b9e053c8e080930fce14bc78684cf0062142c8e392f723aa1adc8e6852f0b8a17042f485d10b9a112c2378479237e10041de83d91147212441f414fa5ee47540a7845723a6181c436cd7f2091053e08e860f1e1a024487a92f723aa17a41ea814f107e1f4c40d86b98fb2171e97b91d5013e1ae48ba85c70b860474041801b23a64bec2e985cf1145183e1d992f723aa)) (q (ReplayFast.packedGroup 6 0x519e1c39466a93b056c0bb549b840a4d3aa4cc18b03851fd63fa8856a92f21fc43354958c6601bc9fa5493830a05240e054918b62523e9ed8178a91b1e9c3d68788914f1fa4453548ba8d64d4277fceff1dee115477c513d88b244f2a44c70b0f69521e21894858d2e11d2a41c75506ee1b1e36387b4a9031a5c163547f808a4b02a3ec7a905ad45268a4846308ba44c28a4d13908b24522a3dc65f04f951e63ac8378a8ef1a544468893104e227c9a986af04ce199415d54758e9e15e43c4533981ae1a5499c48d984de23640f59378a8e70ac406554718ad251be3de93eaa8db09bc3d287a906f207ac46c546b9126227c3f8888d104e0bac06b8695260e22c41278100a8d323643d78378a8cf1d141b654658d720ddaa31c853112551860368100a8bf501c357545d83fa01b4a2dc5b127b605da9f7c7c327de4d42a2cc7fd0fdd515e0d49325111e16aaa2ad2bb0b61514e41387eaa8a315e42cf544f8e9210c4296544da5720d2aa25c0db08ed512645b80fea88f1d6c2a3544583ee0ba405293512836224c0e987f101fd510e05f80b9004951062e782fca87f00fc063543d81c2236613782d4901f203c46c543b830214b2a1cc055263d50de98f834ca61f4c3c0d454358c364c7aa19c605078d50c6303821ea85f062c2a2542d8d2611d2a15c62507f5506e0fb941a83b71d143b881db119a209c1635429832a1d6c2a2542787c6121aa12c3e309161e4e3d8851e8d670db413382d48d5b1acc3c986aca84707dc9f554218f321abaa0fc0e105a9161e2c39404a83b00ec439541ba6a24c9c0d454198fe20402a0bc17d0351505604980cca82706a499393eaa8231d3c2a2540f840e167a155c0ab0cde0aaaa06c03b26f51fee99287faa8171254a04c20725a5501e9ff85b0a80b080c2cf54038d261ac2a00d3eb27ff225445a53fd90ca1faa9fdc6a105a90b2634b82c8a7f3186c9c4539da44e4e729fbc5ff078d4fd608088b70d614fce3ee8842a7e34fac9f7c77127b3227444753b9a57604029c6c24f2051207e42288109027207c4095385808a4dee3008872a6cb1f8c446536184020e7a95ec1fd01524af49f5535980a2014c0f847df8fbe204299ec5fb0c794cee95e9350a67303fc35788b78fea22da99ac01300ed4ca61f1851ea6330364080530b80760872981c56927d54bee44f86ae907320e444c52f3826e1b3417f52f1801200540aa478d807e1e32919c603267145ce1d1930291c3084c9ec4237842608da46fc213271923760fb93288fcf08443f348dba67a4cea2d6c7c10b5904762f8811c91a30b8497d48cfa5e64bc2465c21722e523162d093b8917b117c91948b988ca4d92459c2a3270922c61ca937a9153084c9ac489787464d82445c3a3266909ae327826a91071664985483d875e4c623e9c7050fa51cfe3e2873e858f0e541634441874e11021ecc3a507b10f7e1d283de86670e4c19942c9872a0b2221ec3a708790b161ca82c487770e8c1dd43b787460eda1dfc3a3077d12ce1d484b287b70e941ed43dd874a0f721f0c3a507c112be1d484ae896f0ea425b44b1875212c2294c5990a5114b62cc852c88eb167423a4809907a202241cc83d107120ce41e8832900720f440147f5907a1fd20efc89703bd203644b880c90d7225c4354855912e220a3f9c8970fe520ee44b88549003225c40040079076001a3f4c83b0fd11f7e44587de913f22cc4584869916621a2429c8b310a5208e459882290ef231443b482b918a20aa43cc8c510f121464628850913b2344467487f91a221fa43ac8d110e9218e4688862902b237440a47e391ba1f8a43ec8dd10f9219646e8864906b237441a482d91ba20b244dc8a9117122264548888830722f40c14887917a221a42dc8bd10b5172646585c88fa3232c3e847a391c21e8a40bc8df0f45205646d87a28b93226c2e44813913e1722408c89d0b91077e40a81de9013205c0ef48059026077a3f1c81103bd060e4028182800f1f8c00347df8fbe001a3edc7db000d1f5e3eb80068fa31f4400345af83ee165c2d7888f11a220240be81a7119e1d143b7888d11ba20d418a836aa7db011c27c83ce86d70e441b5436d87220db2295c5990a5514362cd850c8a23166c288450f8b36143a23bc59d08ed10ee1d3843a887f0e9c21f4439874e10e225ac3a909694fae2cb85ac8b53165c2d445ab8b2e16aa9e5c3ab27954f262d093c882af16840ab538984264e2294bc3ab252d4e4e1d59392a73308549cc539187624e429aec21126b94d460fe934c84db193c1365337840a4d42996c3af26594cbe1d7932ea63b1b3499b52f9875e4be2971c3a325c521b6101886c9aff0e446bf41518422054297bc3af2639171e1d285c690370eac40d52db87564b6a95bc5a125ed1be62c092b6843b084410e421f8422087a246c5a5091909e610a8278879b0eac1e643cb87560f2a29fc5a10a7d0f261d583c8879f0eac1e743c787560f1a229c3af08a511361d7844c88970ebc22545b9842e1be2243c5a5090d12162d284848917169424544c98762132211cc213047108d610982348477084c11d427b842a09ea17cc21705f10bf610b82fc899f0ec42674233842608ca1fdc3ad07f514862d185208a3f168c28f451d8b461472180c21706010bee10b82fa85ff085c17f427d842a09f21fec3ad07f9) (q (ReplayFast.packedGroup 6 0x57c6043845f015d51067f594411bc957be2c5818b0b2957ae2c585950967062c2a3443dabd610f4259944184b63daa285c0870c9657ba259cdd71bda0c946f0443d801a002c00495f1087a0ca46ff443dabea510419486b70246421c18a85cd0b9640e4259886f10e21f5442d843d08be40dc227847908de40d43088405009a0f7221ed0390b9631bc202903507f257942379037010e192c21e44b3896612d4285852307f6114481a95fb206d510619483272882093c1318ffd066a54eaafdc45f080a31baafcc335047157de3a88784abeb0ca41938ecaabe7124c1fc55f1abe2381c1918e6aabe3096c84455ef88be10f2af6c33505f957ae7f5928706524212af4c4650775579e04d809d06f154b6389952cabcb17342e5847907f2578e009844ea58f021c325845f258e10f2af0c27503220dca115c01b019908a6106822904561f7aaefc037019957763c086030ded576e22b864b0cf156163019584abb317342ee86eeabaf105431d55d580260322ae9d5d105f1568601b95a0aba3003400d80c6ab9f0efc97f8674ab9b17ec31d411d8c9a0472ae5c525087d57260dd80c6ab8f0afc15a865704f94bae97583baab8b175434455c38baa1a02ae0c15d2a4e56fe96a8172ab7b195497b55bb8c061e0437755b9832e1652adbc5d7046956d634095b38bba1bc2ad8c009002a054aad7c015047556b604280aeab57198404e827cab5319342e455a78baa113aad2c7dd109d568e32a92f8ab4301e4acfc013018d567615b80cc87b318441ec559b8a5e4be2accc05707f5565e04380b2ab2b182427b9296ab2719543405591807a0f2aac7c6a70ce9563636182faab17006c0a955898bfa1bd2ac3c1bb2529561636087810ded0f7e2028611009a0f7aac1c61907f5560627a957f825a054aabec03d083e0f2aabdc03d079d4e463609390aaf300ecabbc60b10e553d634a94f4aaeb0e443a28814898f175c1fc84c68d97085410982d2898f131c29046c78d961b1aab9c7450ee13ebe7d791cb0652411aab8c0a703ea06a2ab7c6e50dda3d3aab6c7a70a3d521606d9484aad711947e254718a9e1d0c3de81f728e20e3413452cb83e204c4965556983f6559e0b987fd112216c2ab2c1950eb6150aab1c7c50dd21ce2a70c7bd29c155863e58738aabf07ec0369490aabb037406f8024aab71614aacc7cb2809555e0be874506d5555610485b6aaa71c441a655518f7a153c9f5554f8a9a10c4925554d89324b4aa56c1fd2959552e0fe85b0aa931c040af8332aa8f0b5caa2c7a92565550e1c78387179555068b68ea904a64242a9fc257205154f63e6839eaa7754eca9e904b04a64462a9ec26104b6406aa9dce291cba09546fa4ef384c239a2419c5b11de620cc44c55398d16147aa9bc0711c6d43d6048821521e954d6a9a934317fd495e1ac92569de70d640ad86ff06653b26a9b8ef305323b22a9bc2a5053e406a826cf11052e4132a9ad3431a1e19c46615533833e068475d55318dfa549c464889510f616c40e5850ca80718c4a014f0f9e1e54c415282991df954c68b182971e9554be3368772aa5b05a4290552b8e864fc2a94c1fb02ed549e37e871e978b056c0ae8bc4a4af056ca2d5219830a06f209acf1f117a48642329256826304d409881f0aa4b0574a2d5253a4a63d2c22c922caa4719bc3358c08aa4318cc2054ba58aca159c2a68ba4aa3f107401e807caa3b12e428c5281a50248a2a8dc41d297954662108642aa2f15942b3855f1731516e3e0936783f6516a2aac7430aaa4d9aa8ac18903e1544e0c48378a93b01b4a4e55118d4203b424548bb91761b7aa6bc15f29ad539ea738302aa1f024432b8278a8771d24a1d550d83124e02a85c6c30de9191617280a51d89190e32185cb0c894c3e0fa87f3101a4c3aa45c1f50f86158ca455509a57603faa83c18929415416074822d05ad4a663d29298a8ab07f4a2a8100aa0700dc06253658972147207bc59702ba4d942d840f582fa0e440fa80f7034603d407c8805900a1ff40b740f79016201c3fe87e301ee05baa80c6030de1536e35094daa9ff01b40bb54fd8f9e167aa7dc13d03e6069aa7cc1f728e153de3a18770a9eb0b8c35754f3900220c2a78d465034d53be01c8078a9db21a444954eb85de35faa74c56103f65382a3bc2e328ed539e09582f8a9cb05a428f54e38ac24beaa70d3eb04d34f643b741db84d2076a9f8c7bd27e1537e16b822d06c953761d883af0a81536e07682d6a9b3075c08054d78e020cc2a6ac01502991fee3fd81a2a9a7063c0f853fda7fa0402a68c80f035151964068836a7df1ff440252fb8cda0ba43de935127de224c3cc92fa8b5f15a42d753b980d64ee294cc19528ca4a6240cc4b925c1099640c8264a7f703b49fd54cf815e53363f48846a997010c9e554c98eb209dc1bc54c780724d6401254c58072530e9ac8076a9834f649f554bf83d60462a5ec03d0791523e0fb813f291e4eaa8a2c12b02a544ce8a29132a97717342ee86f4a973182c10f54a584ea5292a5bc879112152d61338378a96713d40ab54b190fe223aa57c06b020152b606c80fea95719ac99c546d83ca4b4aa34d46d04de0e740f081e528d152a60f2839ca94f07941cb54a585ea0092a51c89527d5161e3e38586a94309bc9bc532b817a4caaa33c17d28cd527e0c281870049) (ReplayFast.packedGroup 6 0x399c07c95ac9eab0bac5264f15975e421c3009284915f1efc37f86a90e46230c4574f139126227c3544baf8f522ebc1cc4ecf9e2a115c7894ecd9d9e417422f8ecc9d9f119422b8ece9e3b116478e4de183c207ac0894bcda472497422c8f54975f1ea45d78bcd0d4e09241308de1212a0a741438ffd2d76404284ac5cd20a642ec30485cd0f5242f45e596c7212942f61bf96bca12b3ffc8018457212a400285dc7af0f661ea43c28c072a861d948068e072d6e5ae25e6cbaf20b21ebc3d4824904c2402cb5d901505062f32064c10d006e032284ac7af08f6579c2274eef83fe06f26f0cbdf05ca4d2c5434baf8f5e1ea430587850c1a2ebc3538de1053a2f7c603954304921d94b6390cf08ca4d747734de1975e378414f82870492098477790bf1c223b7484a803b01224c12777d6bb26ba3bba6f0c6a70c1a17345ef824904c2378485d90bf08ae119485e96c11db93786820860b2d8e5abc10e803b1cd6378418a8e3cad8311ec97b4baf8f5e1ea430587852d925b041738baead935b0413086292d924c2c9b456c98f5e1ea430587852d8e5ad2b62c15d26cd2f36b628bcd0dce1e12b63c5cf0b9a1ebcb5d96b906f20cd409982fcad830984b604baf87160e249598baead7f5afc6034ecb9d960a7414d8ed69d973b2c14f9058ad7717342e596baa083011410e4bcd8b9a172c7028055287257e416696b9208240541b48bcb0c622f32b62c5cd0b961ea470280552bf25ae4b5a56c383fe044ab60d30b1cd15afe1c696bda5662d32aa1d2b32a855aee166931f002609e2b5cc7af06ea0ddc166809904f15ade19a88dead6b0e74959954305d60814b59ca2714760e1c52656b185c22f42aa1cb4d2a86301ab57c5cf0b960cd4afc801506011e36109878ca92307eca4840f783f603daa6fc0e929bd4ce61719338a2e717cc8b956158f7258528a4c457229154ae2a7952aaa5f1eeca9754e98f7a53a2a4ec1f9293908de30682368b5f0e042d756ab85be5aaab47c6152d1d24c60fb8930ad0b07f4b4256758aa259d2b18c0312c6159be2f7966eabb717ccaed548781b6521aa27c181289d16b62cb85ac91a30e5446856ad8bf25ab2ac2c4ed2b09555e1c3955691730e8c45c426b841e09aaa87c2b12a1d4e4627a93908df3168437c56ad806a0eeab55c2d911d550560219414ad5354ec128825f1c055a9e2978450ad4b4b340aa54e58e265392b51c6150c2e1ed2abec5ff2af95a6e2bf969aad431bfc198569f84de573ab4ec091011a0b52a76d3eb29da11dab4dc4b92d2d5a6600d800d021e06e40635277a4a249fc2929276ad2f062c2a1569580e20d5ca9456938bb2174431d569183d2078c0df44c7802a058c263568f8ca217ec2f3568d8c3a0fe2b45c7b10b46059c28f953f80b607c2921c25d04c654fa907d14f1d1e03e479d4e7f9cfe3e9c1858f6a9cff0c8c186903a9ce3483c7389243080a488a738ce7f1ce1483e9078e7f1cd9483e921920e9f9f3f3c188832923353f3e7f183131f453e867d0831306223f3a7d0cfa1065246327facff523560ca47d44ff586260c447fa5243880e100c9214e7f9d22100473f51eb8d8e0bfa8efc5a501c607c2498c55127d524be49789310bcd476e8ed846108ae47aa8edd1df08b6476a5cbcabd02862e5ab44cdff1c920c2c731432b85de0caab43c6990bcd5a1617180d72a124d42b41c66d0f761abab40c0d90d2611daa7ec20929f959fe04d853708a159f6048827aacf71f1439a567982fa0dfc3e081f70aa24fac448888d111e230c41a93250e4a35fc18a81a6a9a71684a6956778a9a4d42359c17b03d61acab3ac17f035159ce0fb81a6835307dc0d456718f82549ab37c40127a559b615880c8acd71b04267566985d60402b33c6c32bd9599636186f0acc717742e78688acc3024413c56198b461694b0c560589a61154b02565f866a0beab2ec60525b54cee0fe933aab53083c2f595a8acb71b6c67b565980360552b2bc01b0299595619a8232ab1f1934ac75653825605329c9c60d2725079e3d581e70739594601c938b02a51f4636184fb2bb912b63e884ad0b91593e06c9454ac9b015403e53cb808e4f2ab25c6c32c9304ac17f5647866a4aaab21c60b2c8559160cb814cac8700ec96056418e36230c40b563f8f021642b1ec04f0c260f723edc7dd0fb558ee0fd87c127d658e69d68722ac6f05740fd87bd27ba4faab1ac36125b157162e595c4ac6718149f6563188b20efab17c41d2b210476149811cac5b1774267562b8d860bfab14c60b2661520606d9480844701141115627ac464faab12c7c326a2588e9ff86b0ac43181c9a0561f82564dc298ec3b126395876303941ca8ff181ca3f561b8caa112ab0cc05707ed573e3ad819506f1452632585f32b9d3bfe8a48efeac2f159438f93ad27d550ae030942aac2b165c2b086d70b5a584e9d6871eac23186cafc55cb810e1174ae5560fac1e0c4c18a8dd6ac1f37741948df2ac1b1a042ea86530ca24d14ae656098c320fe21e2c3c52c11582ead284aeac1300f40238de4ac0f1d3c29f56058a4a32aab01c6570d0958062eb8238abff195422743c5878a0ca401e80491bfd57f613c95fb8baa4c7aafac66108a10f1601e8ea08787010c01e8049008e182430283c3078a17fc21e944109ba3a84a2084dd2112510426e825b250d)))) (q (q (ReplayFast.packedGroup 6 0x495a0d1c1ad034628da5d6c3532dc9068eaa29039034606b454e86a117fe2d8c5d341a3839217ec30187a90f621cd40e481ad2e561a8481c90bb0f52313c0d192b3153e2eb45b1c389014a032c24d8f1683475b9c95987c12dca2d8c1c481a2a17717ec30187a90f622f1c1a996e52175068e0fd85b1111e4c9409e95672922074407c81a2a76f4edc9f55039839217ec30187a90f621cd481c572b835a28dc0e486030bf65cd40d686a12c1e40e4b9981ad04020724b9587c12e6204f41ad86070bf6126ca4880652e1940e60d681c90cca1a3481c8ff4ae6b1ea43d8873786c61cdab99d72f18095cc65a682e514655cae54e82e517fd40e617382eb0c624fbc5234ff585ce56b27b2c26104a63d923fdc17d0ff53f3e7fa8f659eca5cac8494e759f9e41f47b4831520712ebe5d78e74ae5f0b9454f572d8f8204f4a4848af8c5e22baa31c2e728c55cae18a8329207d5ca69f38686ae4f380c1898e4aae4b04f45cb57238f7a15849f5572183c2150ab8fc4a30a195c7614a829b1da55c6e22a8f20ae3307fc8ef53ef83f64fbab8bc16309995c561e894e4ae27418c1298e78ae1b5c3413082551bf95c460f4834cae1f056cb50541783ee0e0ca0b570da0f2094c74848338f8220cab85c89d118120ce0fd88329f431f0c2d84f659fea3db2794cfa11ec91fee0f987fb02e5047e794811eae131bfc1ac8722a7df1f0c78985b0a5434fbc0b94f11a5aa05da784c15b0f864d9a783d2a11e223c1c22b8f088ec31d8440a4e8b8f524f7a743ce871d1611646e94e8788ae3a1ab83d23f0806487a1f0c61307c15c1622b8896ae0706540c684ccae03123c2dd56ffa6aa2ffab7ec16906955bee9679308adf34d5424f56f78dae1c9287dc29505320a0487d56f585de28eab77c7af0f521e22b76c1fd0b624aee95d80faad77062417e8376ac1f1ea41ce5259a4b23d4c22c9234a91f3fac18891a2a0f74a147a48465245537b609884cc975f0864b078ded0622393a0bcc1791bd107265d781ad8f524d2a0d5c1ab039206b2772c6d90f76202c40688c311ae4dcc3b987972ddd2ebe5d7907b047a523c14c92ad052e5aec772548f8f520e64a478253047a0944aa28b4d149228dc3508be901b216749aa8bff15a204f4b768bc706c630143e09490addb07d41c9815b02de1fe43ff87fd105a1f8c3f88891066603ec3c8819927d5523e12982510f521ec4aa296f50e765bb4a478738adeb5bd4129825126aa523e17396b520de0bac52396ed0f86523c3758a40adeb094c128906f05ce5ad40f982eb027a1ebc3d493550f0a291cb768f5529f20d8c4488a390ffa056c0b741798622392a0bac179039605d2b79c1d1034d5bc62b494f9264e06b2b77c6a70e395bb683782e705d65ad4ad68a47027a1efca4856eb8db204f47e0507b8f524acc065506f85ce41ba51bd07b146e292416f8bba8b5f1ef42d756cfad7e0184350968c800300041dd506b84be09148044a6994d20d7c1aa8a0e94d329a41a98a22989f313c1af835515dd313e6278353166d40d602e82389d873b0c72e82491c1d3b0e130824721693a067408ec29ecb41ac7b28315206941ce2bb94fca0cb4bcc1a64ed7a0ca3b5c22c9072a0f70b9cb754ed1a0f60a7c768508d995e19b465940b5816a41cc832845521195afe030931eacb737bc1248e02ac270174b5f42cf8f5e1ecc3d487b10cf60b3aabad6cf1bfd4056843828720253b0e80a82851dad3a0614f82871d8539d6b078e068faf1b64b0985b083071b64a9341418db2596a08fce9d1d0239d2044ce831d56100473e40678db21ee406c859d03f21c7c46488bf100221ac0ef9575102a05cc0bb8475023e02243a1813d0282019c0c187d6add70b9416c8a5cadd3288416d8ae2adcf299cb72c1fb0dfe056c3e085b111221ff441788c32d4205cc18a871ea4d3499c3539268adc71ea43d8873cadc321b45f756df8f721b6438f56dd8016004c03e56dba10a092480256d980aa014c1a656d78f825b560fd85b0ada74f1c11c56d185d6291ab67c24720095b361758a40946f0b841758a36ad970d9419d81f0ad930b8455f56c782b64d9ab5fc33b04715af622b8dfaad7320bcaa456b7a10e1a9c842546385d628f2463d4630b61214e42988c6ad6b0bac50556b3a50e3fac18a91a2ad5f16c40a193dcab5b0bac525554382e607440d14e0d9c420c5470653698b12032a982c1ef02252fce2c2849a97e32fcc36c8bf0a4bb0d341b250f985d618c45254fbf8f521ec439a4f1584c24da25d7c7a9175e3c547df8398a0c3050c5a34fbfa0c23efa837c2eb144d418630585fd21093efe3d787a90f0a3efc87c925ca0bb1bfc39140b5816a418422d905c816b115c230906e816302d400180b0a1f30a743d496bf053a1ebc3d490f90eca424c83e839d2566078410280cb219e3b6470380f92d66091c1bc96bb201949767df9052a3c3106402b9608a1f34d2c7aa50cf884201fa7dfc7af0f521e147df50bda75a16c285dc73518093efe3008fbf053e0a749ae8f1a9f7f18043d4839d040a3efcb5a96c7043a00ec84a87651eaa301a84ad0eb048e3aaa7dfc7a92566410430092091f7e42545a6813d15a14256300860d23c21ea41ce82051eaa425487c96bb2186087401d82471ccd42568208fbf0cd64b8c42387e9006608749ae803b1e36) (ReplayFast.packedGroup 6 0x477c24b5707ae0e3a3abdcce8f243e101c93357b782da3f6abdac1ff0182044ab79c7c32de5503ea078496af6718741fa530583c64c12b92d725028a2c92bd8c6db0db22c9abd7c7af0f521b943c256cda0d237fc2029084aa735b6ca9c56058d865b3292fd249243e497cb0292649e6b3cd430e8428af5b0ddc13e57658bf65d92bd5c5710aba32f2bcec7af0f661ea4bce57a98cb2113abd3c6c326bd5e96047808d03e15e8e9f380caaf43016c1fc579f85de535abced38704755e6e17f834ca97f0784a5f56cdad9a14126e6c4071b995e361ac978caf331ee4bcbc56527d55e563688720af2704f40f987b90db25e0a407c7430aba05fc407574d8db21f04ba654138ace504abc8c66f1fd956fe37e815d2b7e1c8abc7c05302d5068eaa287a92696068abc6c7b92f19068e0cc81a3043e5d8c0658f0eaf1b07cc09f978b8dae5e0abc4c58329f95d6e9f38918a09b3b2482657318afe5d6ab78d6f10dfa58e2283c5490a0d5abe1ac96aeae5f0d941cf506fa0de5cc27facff52e5d5e1e83b823d21b155261139548af0b00fc0664bed84a638625f2c5d70bba1a8a5ebcbe517ae10c45f6480f834e203c9b9578382b61bfcb9552b78afa4ada4bcc3b1075a54b44bc578186920d1c0b2931eaee31ef409e9770a543057495040f586fe03d2bbfc1e107395d062b79740aefb02047d857698f725da2bbdc1e902ad5da60fb9768a6b705f41bf935aaef302047dd5777a7b64faabbac47f0a3d06660d68198aee704fcb9557718ad25bcabb7c213042e0d1abb6d3ad0e415da61c69768aed74bcc97056f383e64fac448888f0ffa4c94b798172aed315a436c974dae9a4faabb3c6150c7953c6aab838702fa53c2bb2c6150c755d8e32886848333066451b56878d3a5a1a78ed1ed1e3a478abb0c011003e0332bafcfc51f9a100c6f2575d9fda1a9c7f5575b897e5a5abacd1d32372119478657378a3a14640b383f8adb70ec41d68518ada305a41a692e12d9b085c1d886cd0bcd1e4e0f187929303247449085e692ff25fc4c085e69ecb3d945d756b9806e01f2b5ac32721115abe0fd96f120ba2242ab5c31520754f760fd813f27ba4eaaaa6d1d104aa4122a92c749030214aa0ccc7a92696066435087a92a4a08241ff954caa4b0664b5a807107fe01fc350849d1d1d53b61fe8428a1f343e4b6d5463a0c22b240a28aa4a1f3095411e90e09edb1b0437a4f55a7ce02020ccc7a9269606623c8d737250d06669aa81988e4b3fb4ab58eba8e431c943c8872083335ad487c86a10f521ec4b68859703f63d547b686e30e720d3c1b1946329da2f145248be9178e01ac06c839302ee41e43fc87ff0ffa301c3f187f111224f9c07d85ab03322d32a76c1fb0f860bac51c815b14863e849b38891048e5ae2a31c7a90f6212ec28e903983c60e727b6cf5520725b427aad6b52da207eca3190f90d3e068c3d487b12d9a53b431e8f55149201aca92839f0e7208043708b4d1eda301aa92c1fb069e0d8c5e3814302b65b9c83c8563180e4f9c5a64f55ad6a5b340d187a90f620baca92839f0e72078c10086e10d821b0c28e906f20c202047aa8fa7043e290c2b19637060a3daaa92c34f06c65abc0ad8a38a8c7518c5e850f98d361a7c0d190f905d6260c4c28f4ea1f323b447585e6a0735ad434d869f034607ecad696f11122230c3e083612072549417590f914865d5e37e8722a07356b40fd96f111221f041b0905d2eae0bac81c575791da23acbaa8a38ae7f12ec28c54edad6a068ca7693e7043e418404096f79fd609547b554edad6a5b44b6681a30f521ec4a7687350e7a0d3c1b186f7043e1b04b7b8bc52d5e2924603806b20f15abe0fd96aeadef146495a92ad2006105cb9f56af8f865abaa76d6b503f656b43e096f11122230ca7683612dee2fdc60386d72a4d53b60fd86a12b5a5bc444888c30f821a341b0905d2dee2f1c5248be9180e539406c856107a253b2b7bcf5521f25bdaa92ca4917ee01aca9250399306261481c97558bce12ec97056b5ad6a2b42b68d6d117fd56b6ad68c04ad535aa412e953aad9b5b345f757518f7a5d42ba7c6d90f825d3aba9c6dd028a139aba8c5650b515d3e2d4974d9122223c461889d0e3e1e5c9b9574b88ce3c8ab8bc51f2e2e1462ba4c09504f15d1e64f86db19095d1636d8ccca47f499c90f8401247d525ea279497290d43ee2a381e90a41405687d9014ad2b056cb4a574383f6056cb7357418ede203c0d354c1a98255ca9ecd3d90b515cfe6ff82551d395cf60ad9078ae77095411e8e1ca0f31ef49b35003a00641e2b9cc2532109585e3dc856503f653843cb9616a0f341e411e90daa7c350e49f0573784aa4222801c2550492400a956c261048e094c8044e81a55a3a02b9ac581285d5cce3e086d90aca1c7c3cb876aae5756fc38f41c9827a07223b9c7c1071619c436c85650ee55bc63e085b0add3029c5a04acfa6aa2b3ab73d3dd0b55559e0b4834c9edb04f41c694f90ad2224444787fd264a05c40e8967296c7094c7b641c9871a5bc20d1c7a92696068cab38ad103925ba4350935514422b4434393e716c62aeab64c2e72d915b960af850caacf1ea49a59566ad6b0b9cb5a556785ce068cb5a50bb827a050c5ca5061827a41820d1d355034541760ad87fd118605dc130905ca07329245e38c0500d6)) (q (ReplayFast.packedGroup 6 0x1aba832c71320c9626e3838734b1331c1cc4bc3e3265207bc24558958f9a4f7aa7fc1f929fd61ee31b987ab127089c7b858918dd259eac47c7c32a951116222848cb0f718e43a64ec7882e61ea38dc7bf2a96224444988c3113e1c6c3ce86b09d5f3abc18a8ec6b11b1b84b3d588b8e0e147ac44c0430bfe0f3288cce3322c2101c89b50a5a232429412c824d1fed621e31087b4b10b5a8c31d58838f9e4acac40c5cb10e561fe30683ccaf6750ac16b86a12f6559ae36580252786015416b50b5847a094485a527d8a1259ac280525ba4b64a34292927cb0fb175c31d538dae0e186431d51b7a71a44da84fd09f227245ac2728f92a23344648db901ab0f7015c03d5879808e0f22c3bc65d089561d62c4878aa0cb05a4a7292e12d7e4192a42c0a1057521ae3d287ad0e6920a6a40948510d620a2c39c7cb25a561c62fd85d50ca64d1431e56278f8607dcb13586fabde3bbc2ca586d833a06847c3586b8c0a1a02c34cd071a1e15745d358678c661ab2277c1bb09dd5c3e1ac970eae7f1c2cb9f544b8d2e512a263c70b098d5cc63a99730ae6b1d3cb9a56fd8e265bf2b5fc6252d7d5b0632c96c0895b0ea425652cb875a4b2ab06c5fb2c193cd6c118f34b05760ac7d050a5a14a08fc81456cf8c3e5b3ab46c47f2d19324664a8c910aa22dda8dbc24321313c2e7858465236d619697f83b6a49f48a47a38459249d618e006801500f96186bde82bc8c2b18542ff863eb0bf1964225428da0060a32c2ed1fd04924302c2dd21f08c63ceac2cc00f002e01f2924cf3b2492116490f48d1904e2342c2bd02522c2090c85058558bf61a12c29d02522ca0ca47c858518c6a33d2c27c6052b21613602a9840b09707a42a15849910e2102c23c4551e5d61162ad856719d542068408f6ea13f427c7cc84df1f11427e27184e1227d0a3681191530486427a145c28d0515610e1038493267d596e0708112a017596c805825b0482439aa00c61f0469204e327881304d539763e194010d5d382e72e8e0aaf7713ac9c953178236378498297ba9e271f0c78993eaa1ff38a488c824f2131437630a86010c7d424630097669c7338e412d902a851b0a3480982931da53a4e86e93171d250a2e87f8f4b0516421a70ece1d21d242441208ea89c3b387470282431c3d387612d8e1cb07f187423f86a2adcf07ecb735247880e100c923573b8c6a18cc67a53c9a79257fa74cc4df09a63a62b2dce1b1c02090c75152ad8c0a5d8a805d08b049e401a804c21504220ada72ed2ad2e76596a70ed00b049e42426f7d0091c3a380c6f7824d1be9387672e8259047e387272ed83f1cb94026c2182630496095c8045843b0863fec127904ab087096c12090b4b083187c98f583f8486383a840c4db21014e368b284e51f2113be01f84ef27ad382e9c68e371c1637c29c6d83f271a3fdac1fc25b04824292c1ece3704b237c2115c00d0455382e12d82431c15415e82b8e671bee090c7085057b07a415c1278ffcb07b090412d90c2b07738cc850983984824092c1bd141226e100c71958359c66458412790a0a8af159c0fb9456b06717ec31f58319c66409412d9160b05f39648248241216560b63e19626afe33a3c83b824121b14abe31a863319910a3614692aea1e3120c067500f8d9a5fc2768ced105323d0414b8ed09df7408c1528efa9d030a24c1641999d020662144d00f21e20a24815582da1da44b4146901cb0571f0cb114cab8aa232aabc1c3592f0543f67a091f5051e43f2c14c00f003a0332c13c7b10c3a5cdcbd958258f6637b2b39c17f0aa259ca38cd11722c21c648b2545f8f86517a08ac1e303de0452c11c3ad075610a2c10c1370a09607e1379512b03b09bc15b581b876200441d58023029a140241cd4f91072519ac0cd3650b2113060c784c0b02f12fc2ca56a18db249aa3ebc7c10fad555e36c90bd8f8242f4b3854138f524b4c2cf85792437196423d844a9e3f5a840e8836a8f0715f43c148bd83fa504a09acf1f026a22f423384632435504e053941283bf0bbc0ef88372aad605610a82110569019e1af86fd02ba019ac09c1e1073d3c460ae8f112a4d4c0e3dc9302b0231284970580f83c6167ac06c5830f0d602e2bd942eb01300dc063580781220ada407c38d101d60161bf8fbab0071bcc7f7580183e65ffe09e97d8affb194434057fb8f5e1ea41598784aff319fc2f357f7913a1daa95dd2bb27d55bc63e096f0afeb57442e257f387c65392bf8c13709995fbe2bc878287c3013c1f04079806e01e2b76c3f100c5550e0f9813d2a8551763e0806d28ba075cb7657ed8f5e1ea43c257eb89721642bf4c2b7073a02440f097beafcf04b427f57e5801e007406357e38c9a1f7a5b2c38116c95f861af9770afbf0e7c0f1834aaf6f3a3cbdb91c6afbb41dc7ed832924d5567e004959ea1f71ebc3d890faafb716bc57e57d985de53c2bebd49b0d0153062b494c0afab180c34057d3840e038c2498116918f231c20557d19e3247a422c91dcaf9f04f47dd57cd8c3a0ff2be5c4591f9154ae335952a898313042a357c98cd64fc2bcad7951f9d5f1e36182fcae4b038c2434b97ae4a2e5a260c54509821652bdfc7af06ee5ef2baed6b72eba0c44bdf57c586be5da2a47d48f21095f0e10291deaf8347f48ee84071cc55efe8d186a723495ef632d827caf77) (q (ReplayFast.packedGroup 6 0x2c9e45e8b0a85532c8c1548adf05c22354592949b164e482455997b1071a1bcc8974b1f862a40b2154c2050552099c575c0e12c1e0b52196d5c526790aa61968adf29362c9c154820524122acc591931b164a1bcc36c838d05c244ba196d49b164e0cb4154820524122acc98d838d164a1bcc36c92b115ee51a4c9f8ac890474d74307482187c65c92154c2a929362c9a154c20524122acc59182a9159220841c3839d15ee1f344114821904223563e6934a90432c8c1548ac910420cb43dd882315ee55cc3358b0a90474d545908b2524122acc411888d29f1208e9aa8b210b2e51a456f8695040a0e7457586ff0f761d7c1c99209102a1d0c58f8595253120869048ab311ae22549aa94f916410aa659182e705510cb6904952f15650aa65758b230cda4824559838f040a086c1548821104620ac46a832d328b1f341ce552f8a9215a4a7e8b20865b2c94336838f0ebe0d5436c832d0de654bc8b8902d033a4e5c7825209a4122c94ca1c7cd256565062e585d70ded482e1c592faa4134824564871727ce2c9c37986d907162c8c3368687241564fe89782e7164548269aa8201164664fc50c920915be0e5c9a593e705c22c8c31880c10e2e2c9c37986d906ca45bc897838115ee062495281bd05ea054c0229937057d482610080c116461c5c9f38b27266e596ca3486f30db22bdc1c095190c624822c9fcb230e2e4f9c593993f28d22bdc17586f30db20e0489748bf870222fac9fcb2315be0b8c34a8b2127ce2c9c31896250aca2c2ac85c7cd3215528e3e194a29bdb03b43628deca8a72acc2b38b0a91630bac11380d70d2a22c4a2981009c5308fc1208e288f671ebc3d987a92d464c4ac9ec3630e121cf2b11c7c32c46623ac56c5d50bba0bfcbc05745b15a1b74ba2492b925624a4012593ba446119493854cd8caa1142056d4cd0159496e2e885e313c227544ef89e513b218c436b86ef24b5461e3368cbe9f9708647b1918706223f2ac9cc5f30bde17dc94859378bf664cc34051cda372473426d8fb0b26b19bc3388cf6aa47548c60286711a2564ce2ea85cd0c7964c62ec85d10c7964be2ed85d30c7964b62f085d30d0164ae2ef85d10d0164a62ea85cd0c75649e97092b4b24b5394b5f96fcb24700b40cd80b2b18b2df465985691959533e02498c4a33f533c44544b58d6e12d27d2d19f1f5613647d2519f89ca136c8cf59218c0a564ac1cc043018d3c7e1239838917f0d5417786ff0e8a3c7c45f96de9e3f20b441a8f1eb23f5afc0769856b23b078c1cf591b8e0e1462c8cc14303f605cabb9c6eb0dc6179a6e2c69f0f6936fe0ff80c10385312e6e28dd5062636fa3cfc61907e9064e2ce859719a22e3409f81930e6202041ad8d40832716742cb8cd119be166c66b86d10f3e073c0ec87952ee60d3c1ab8c4b2a161b520c7c193031d632e01b98cab22f177437b5915812e113ac89c18b040206faa68c75331c215123b7d4d10edd6446add8db2b21f08141cb45b7840e16dac86c62f1b61642e1b19360b2131d4c2f384430a894b5e31a92d6b20f1afc3609696b20b04fc6a55903832a1d6c1bb59019b56136c6c758ff8e0e4ca2abdc4232af610aac7ec609078d63861d7860331c1625e3d487a7312d63eeb9a8080b1f3011c1e7418f831e0092c7bd8e31b595cfe6c584d909be36942978dacacaf002cb2b444989725cfca8e851b0f5a1c3c0f4868b0bce11242a3533f83fe4cfac7ad591023563ce0f78520a88f0654a2347538ea61d5c2f352d780e24b5ac78c0e309150f3602383cca5af0d8496b53f38bee4fca96bc79f039e07643ca92d6acb3002cb2c58ef8c2e1c2c2f34ce18dae3382c76c0430126031ac75c04110e5000e2ce8599000563a66da8d35272e639e6af83251b096396c6a8d5eb1c7138c6a558e18caa179ac6fc3291abd637601898d325ea0eea976d2ed1b31636e2ce85990116193c22058d98baa1a12c6bc03b00f9221621c88850ae563561948d4aa6231f2cc4d441380ae104c03e443b854e4c42001c84d1092216c41f843b00060eeac69c59d0b326302c68c4df1b59633e02b84228ae716642cb8572a7e713641de93f3319b16642cd86b7095d632e0498024b19316642cd84d90d6e632444b45738ec615cac64d3f3095d631ead298bcb18b18341e558c3811a024c96444398b3a1664325843887b316742cd83d8b183021c21d58bf8066136c1dc93f3317915d60ce8574b17b16642cd8123096162ee21d8885a5862212c5cc04d07b552de3e483988a1f3e84a5b850e8ce71d942f88672b16f50742e594389027083c40958b58dc21b9cb4358b38e121ed2c58c6fb0f620ccc11282d6ac6b07e40359634abeb0274afa585780c2615a94ed29d04753d8e7b1832906263e7ab74c0a92dd1615e31283f8a06743e4c2b4f639ec60c5481955718d8e0beaa32c17d28ce5194ab85747ae8e1b7436c8c8293e301ac55649ef93de27c436d8a0693df1b7436c89ee9f933fc47e484551fad62be0358bae8d8b1b2436287b4b15b32cc36c8cb0b15718141e540e581ca0b52c54c61b0471629e0f981f514295c2e390970b26e54ac63dc874528ce4ac43b758a594e601ac57f58a38d7e1af43da58a18c161bda9e1c14902964f0a134c7bd0ac21b743a282690b510b2606d82c8b13f1c1438185e6aff319f4bfc589d8d26) (ReplayFast.packedGroup 6 0x3fcc9488327240d5f0ea3b9755af860ff2949c21126e255749495751a196092491556e9a1ca092494350d58b2a16442978504a0c713042c840af810e02ba7ffd0d51ffe092483150d584aa08f48665001a002095411e90d4a00341c41249000a34717748d14ed584923b52b65c3ad07d25d52b4ec1e505ad412e07180dd089d3fee85a8ffb0492412a85ac255216959f6c0382beac170b04b5f55fb888e4b22af2d69d2cd5569e3c09592ab4b1e04bea556784be0944842552185d6454aa58c7cb295b1c1c39e548981c20b5a1e1c3c907860f1aa3bc7070a394a660bf9298a7df1a4c9f754538cae0ac4b3e48ad9f42224442895208d5722b435548b391660a5476548b3916640ac1508f02a87b50f40378071141550f651e806b158544463899566a0cf44441888f989f973f2c83351a384e648428c9d92727894636b0583dea3175ba451e518989da50f28c2c4511c9257ea884c65d0a6a1142879c47930ad3926afa93fb0899391e04b847d089918462bd8080896b175c2e7863a887b14d4c3b43dd84724df402c82d4805b11948c28467005a0f747d3987909f246821eed195005a3e9c23391a127da183420e841b23463922107c4f930f10216af284790796002400595a707f100b6016808529624652042c45f010a002c01683cb231e4624af29194805b021421e802d08be5b2c27584b5221240eca679477041e464c20e83dd1c8d083e30885f1074a020c09186b7232a463c20e809d1c9243cc026820f2fc5442619484b5887a5b2c27b91a6810b10f423394ad232a02148ce43dd84c24422042c4b507ba191c21e802d08be119c1d48123231601348c694cf28ee46848c785eb0c2213dc33091a721e61adc10780850fbd463621e8467234240ec27b9452a31746241ee846708be10f48c583292911462e2e685d52316103c1e5800907f211e48c7518ba31613dc8c654898b9a175420794cf079640dc004948588f20fe225ad19507ba173425a43dd87ba10f4b6584eb23390f7623391a129120f748ca84b5ac5e39221eed195290a0ffc21e84f70246134422f9751009a469c8c7947708a2113c308852308de0f74ad284b4aea35214a58c40f2311521621e84f7299e5212a56c4eb23415226304860d290b40eca29c329234d10f621e800d079e17fca299393234510f68ca94b1291210f4a2993930836468ea4291a2887b514c03293930276199405093f7078e63f41e4843d23395226a44845f08ce52b2b65c4672341541e20d93f6a963522422f8467295a514c9c9903b233a13748d398fd04b651daa56d18f28364682a44d4532726173c1e39477290b096c81d5477a32a106c8d154539c92546c8ca543d8d82506e29784cca7fb0c4c19283291f394c3e987936386220c8c8c1530f9f820c2c7d5530d83ea029c99c48af86b222ba962c2910cf24b14136529983ee15449a694b10a5548262e6991696634d8c3784b25838256540de4afd89ee4e4a3d5c5fb0d011dc62979390839b2cdc0e682eb14450736a4d81cc8d67079cc5145a38b4652220e6d355039a2cec59a9751162907365928a23039a038416b820526aa2cd459d888d111e20d444e930d157a2cc43b88ad3287a4d2c57e83970f560e0435996ca8ee32cec3de838b253248243b84b318e821d1457e981f16614c364468835039a2c9451180e105aa099c59d946715fa51a4598cb3115a54a663388b1496630b9c59b4b2585d62cda58ec6c7060124fe2b6935a9103173c34048698c061a120e6c1cd26aa2cd20e6c1cd167648240e68b3b25322cdc3e187a90d1a21a472e93eb0cca19b44498ad30fe2073459d92990d422c743d492b326962af4511930f290a52b2434c1f725662af20e6d299166e1a3449f81cd0cca39740fe949b144507369fe8abd127e4a6459b86a1163a1f0c34d87a90d1a4c345988b15089610c40e68afd2a0e2b4c337914a839b10c43a48181289e14b444081cd10d211d249fd3fd157a1ebc3d48941127e15243c487870c0655bc7a78b25320e152c59853fda7364ff456981f725322cdc3468e5d0cde2c529fecb3703ee1f0c9cd93eb111e4c9494c868d1cba19944a0893f28d22bf4bf6956f26b62c929cdc56716294a662d3939b16764a649f38b150ace2af29cdd545157a068ca3497daa61f099c137883915f94a6659a929927ce2af294cc1a3166e526c511946915fa05f41bf939b283548262b28b1496431424b53850495ef13dc30483ce820754341bb87550ded03f607e81cd020520261c9815b10112ace84184e3211121d69f584e910ea223a412c0d927fa5a02296d3eb296214b2155c21b1be10aa659182a926aa2c82154c2ab1592482455982a9143207d43e18825261e4d34050947715be51a457b920915660dfc3e19298a61f0aa450c82ab1592482455981f5104a4d34b42888f15be4c94a348af702fa0dfc0d44825a412514a155d2091566651c590838904362c2c10482a914320ba49048ab3014a652459287cd055620942cf8549261d651e1548a1924122accca38b0ab2932c2c1548a1916462c9c564920915664d5459099478ace0e24a22593f8496093c3914b27964e2bdca348b0b0552286456f93551642482455980a70ace5a14591552f8ea24d5a593d35516421f041548a1924122acc0be837f164d4a669048ab302fa4d5459082a91432))))) (q (q (q (ReplayFast.packedGroup 6 0x23dc317849d24cd01ee76a807b29fa23fc483849d24ca0f4e2b1854b11d235fc481407b9daa23f447b83ad075e0ec4765890107a601ec47489e12aaa490491d923d120e14942b489032c0e24424f0d4fd093901ee76a80190ba20eac2ec8011075a556c24e807b0c7e39c24aac95527ce27824f4c8bf1249278676a92b326aa1f34c988d7f075e64ac24d89fb13c227e44f489fd2a9e277a4f0c2eb2db627843189152adb719ac8aa49fb875e27ac4fd8a032a9e279270ece1d20161da482b553d840254f292dc3ab075e0ec492d563584020e6a92dc1353262496ab0cc54f13b1566622b924a92ab007c00880c712a955ce4d1892713925e4c4e6552b8e8214fa8f0c7a50739373e3df86312c6925568f08ed507560ebc6e7992b25364d5424d8955014e3cbcb8d8f3ca5370ebc1d896069b9f254c0118019003e00449c7892b029a01ac6e751e187560ebc09a895323c217440088873057d47869df89730c8b086c32249598ba2177c34240f585de259c0118011128605340ad813d06a603d47c14955875e25544a9895f2a9e25627a8c7c92efe4e02753cf511d4e03e48b550f3828a1b74ba04fdf870e55ca76bc0a726753b5635083ad075e03b42464ecd83d2078c0e04ecb8e0e5b6a6bfc18b29b93436076929a992f4a949594c93864a40ea62bc36307312ace1b187090692078c98d48c782fa07dc3e089311122223444788c3106a4c946bf81a7060e0c54a9344c98d921322429c66b1cb920ee95a94da8f233b3476b475da39641f418b91f685cf3f7c03f8fdf05ce190c76a91e129b65ccc9fc440b8e9e624426642e79fbe0b9c02b98d685cf3f7c03f949b0eba3f7c81992b500fe015cb5c807d007a00e476a991f08164cdc173942b02d25664c2b97d32c3201941e890f302221e44a958135057e2f745629795179d1e460b4951502d21474979975c88171d747ef903330ae01fc02b96b92fa6102c15f8ecb17fd102e3ae8fdf20664ad403f80572d7201f401e80392dba3b54b67991f0f224cdc0fd98572fa650ac0b495992c3201941e890f30222102ca9581352636332c63b8cc90f7a231a205d42b02d207c4a8a81c5285605a428e92f306920d3cc2b97d327f657bc15f84ed04f6197c3da87b72636102a3c8c07f160e081498d81cd0c6a41ec589475d9fbe40cca1592b502d2566428e985700fe015cb5c97d300fa00f401c8ed527f65b3c312991f0426586403283ad0cae324c62b8c97107654ac34081ff2a2a3bbc2e792f30a661d741a487b5069e1edcb9998572fa60f4420588531a19102e3c8840b03991e463c8949106520c9c829483b98ae0eb476a903304263f7cc8f862528564ad40b495990a3a324cc2b807f00ae5ae4be9807d007a00e403283d10a1260645598b2319e2320467a87c1107560667ef9819206565d63da853b20d5325e7ef949b00fd315e1d68ed52066084c7ef991f0c4a50ac95a81692b321474649985727f6195c03f80572d725f4c03e80392dba5b3cb0c8c972d4e1224088981918ae65ce3bf87790f69315e0b4851d03e214cca95951525e6315ac0cc07f2e664ad2a95d8190b29325e1d68ed52066084c7ef991f0c4a50ac95a81692b321474649807f00ae5ae403e803d00725ccc2848791266e526c87997472e8a18cc9278f4908ba4942649c6c10c06657262bcfcf0c6218cc0e68c9718f2315c6498c9f03f60e04a95579583f622b2b99c20526353b2e10d8eca8817615cbe983d1266e43cc2058852907707ec463440b8f82102c12a8635160e31dcb6b94911d9a2244447813d118622745bb973327ce3272205d7951192225441d96d708162c1a429cc950c6a5e54429840a9dab3f7c76a807eb2e329e4528c2e114a165be23c95fea0d71b142664ed59fbe015c03e803b20d63b52accc6210e265662cb6c34b0f4e4f7acb5d21f24d613947ed53f183ee15449db50b5a0964c22463c635118d2e462a685670abe2e42835c8d51fbe190a5dacbb505c22f7a800c56903ee4fc27ffc11132893fee85a906b1ff53b8eb6e844e9dab5afc8194ec19ffe400422c8ec1047a3b52760cee304aa3b027e5c3b508113d8e7b18fcab2d3194432987b4b2cf056c1ac9528ada3526c343569dad3a0e72ae1c5cb2b850fa61f487132da1659673f91eeb2c71b0437b59619fde657e7b583131f4d56b618f831724013fd67fa95acb2bb3d3c2f3865705a9656e85d814515756566a4f81ff03e2045c05b92b8a7631c24ab14ab3a76209545598f6ab2af194432b941eb2ab09548415953a0a60a5c78c5949a9b65ea4ca44fdf9fbe105c20c9951a0ee095493355b38b9a56caca7c71706c9653609b92e0b29707943d482d4b2934b3c1695947a0be41fc26d8f6ab27b12f4c9dc16328ed649e36084ccabf7039cafd59178dc21b9c2f358a3a48a1652c3bc7cd3279559eab3954cb03f1e9c28e58078f9a0e62606c35318193f7e02b803b1fbe01dabf1d4db259d3f7e7ef8417266e4c2c9a582ad0f52507a7efd6bf1fbd5f6e383871306c957de3e495f69e8b3d1426c8f4caf87491404057558c421c1c1fe5293840a045a79fd93b1e7d3f7e20c9033082e3f7c86cc24921b13f7e20c841721b6105c20c82452392507430592730b964c2c01d805700ee4a4c7ef832723e54a4e1d69293025a04a4093812b2f860d948889754a523) (ReplayFast.packedGroup 6 0x1ee487942ab82fa0e442f1802328d20bfc76a82c10ba200441d683af076254b44398f2905560d7c0f9813d1fb2354418089eb13e611cc9504301827a07cc1af817d0e8a1ee487995c113d90aae1d58f63075a3ca413f85e30ba2177c1d085d9075e0ec44a1892d164e24bc2b781451f4a42041eb92b11fce3f6435d85f9102506b64a88967117e253207ac0230022053415581ad07620ebca23801901c20b5c2ec82392e66178c2e886f107a603d41809761266d0c062e885df092a1a0c18043d381c206b416b80112c9a03d2180d93107560eb41d884230a0a04342c7925a8557081400f85df04f62baa0efd49b00cd03d6bb0860e80f7019c2e8801110e601ec06082aa80f707fc0708019003e177c2ec95472a8a507c13d8c972bf20e5a033c07b01ea019c0ef832f05cb491495987cd06c90aae9f3992b057d077e1e989631daa178c197802305fa00642e885d9002221cc11c82eb06a2077c39d90a52132445480d849d084238a20efc5d1002221cc01185d912324e3c0a6806b1c164c4c5d741ab83f201acb3441598f7e0562033c0f500ce01ea0afc7f111264faa0acc0d90d260bac31893f480cf0f4c2a4806702b224640af9244834f0cf411c415f8bc61744008815f25822484492836312862504378838b0db2086c82d415f840251a41ce87cd310624e40fe81a702be26ca0d3c1fd26a2223c44e815f1372268c4da874507024dca0afc34f0bc617442ef85d9075a0ec4a96892f1286555c4a04159aeb6019e1e9806702be4e3c0d381ab06c605620d5c5d1002221cc0119635029a01ac1ad8ddf1bea0c8c72841a7a7ce25920afc06707a607e42a483ad07620564a9693e712ae0d7c0ae806b02ee1ff444885ad26aa257a0acd3e71299019e1e98ed50bc617440ac815f0e2e1bc40d3835f0e2e174400892c1271e019c4b6836500d6086c6fa406780d61b642e8801125820eb41d78d271d1a3a0c703820b00ce0e2c7354067874225d44bc847100cd069e1af81f91daa0eb41d889eb131a26e406c952d13e6057403582e502ee50643ff415f82b20f4c9c7806b0ba20044960815f05ca0aaa0afc94712da642c4c441598bc61744011946905fe0f4c0088873271e01acb4440f580f60f4c2a48ed50bc6008c00883ad0762065c0fa87410c8a51a40af80f505fe05340d581df134e268c2ce80d9070204f41c8817d0e8a069c403880d0fc6235c0ac815d26e626ac4da87070a41077e2f1802305fe1744559938f0de201ac2e8801110e6065c011814d0bc60bfc5d741ab8bc6174400889b915664e3c43986f1315d03d60af864528d20f4c76a80230bc60cbc1808197035627ac4e6859d01e906ae0ad81f50a92077c1c6813d06a61dbc0d580a713751dbe40587fd072701ac0b741df83ea1524bff415f87a63b540af80d91259057e322946907a615240af8925271e249c0be8943070e1d140fa81970bc6008c2e8801105fe05344398ab312821bc43dc86d9175e1dbc07c90672059057e76a81df28d2057c0be892683bf1674496415fa8d20e4c0fa8943124e077c2f185d10bbe17641d683b102b2057c28d892e8c8b0f4c32285491012029c4b948099daa25d406c898d03ea178c2e885df0bb24d544bf87bd257601ac490464587a6065c00f8011018a4efc3224741832e01ec1e9801f00224d543a080c5101202949c7889913fa24e4174806b1b8522661e98197003e00440628809271e15241c4889890130f4c9aa8ed50bb2177c2e885e312fe26140fa854905d6202244cc0a5288a371c035893c9013178c2e885df0bb225d44c2898101b24ee49a84741832e007c00880c700f61f241ce81e128d24d541e985491daa0eac1d683af0762126c3a080a726123c5c7968d331e423cbc79c86650f021de47a185470d6e1364404837f1379202605381f501b210c423889f913ea270c49a87c325763c4c0be80f723191d060fa80230032007c00883ad0762277c4e989dd137624ac3e1859d01b24d441c8817d01ee22644eb88092a5a26921e9c3d326aa241a1e9c90b07a623a40fb8ed511fa152434987c327d6223c44a932511fe24343a088ed11ce23d41c483b1075e511c481817f0a9223ea473c54911cd1d063e68ed511fa16741d683b128d223d41c887410f461bec62b839d11e2078c3808521120123fe3e1854907a623a40fb8ed511fa4fac44a86930b3a0eb41d888ff11ea0e443a087a30dfe1bf4478952d12011d061d783b10e821d143a4891112061f24bbf854691cf239ca0b48ff87a623a4a3488ed07620ebca23890302fe1f0c2a481f727d6223c9928549071223ee0d488e7815623ea1e9ced511fa16742a485e300460f4c4788393328624343e086ff12161a4c473888d102a1d0447f96bb11e9239eb6b88e691ff0ebc1d887410e9212cc48143d384020f4c98d890c87a70eb41d8952d12021bf43e0835d121618c4b1c85a880f725541e988f100f623de3e68c5687a7242c03d88e729fa241c0ad83570f9a1f0c95988e711d24f74c0d88fe80f764c4486890b0c62243403d83d329fa241a1e9c8ff0bc617441d583b107a649ec91884d90dea4a3203dc90b0f7e01ec76a88fd0d2616741d583ad076253f448384ff30461b4403288f7120254b4478925711cd23de1d783b10dfa49dc6d796412a56240a03dced500f62434b4994fd1216)) (q (ReplayFast.packedGroup 6 0x3be489884652295007e0b68e328023007c00840678bee0ef200fc27f12b2019c239827f003e177c13c83849133158c9ad48458d020ada40ec7af0f0d204e3d6878683bf49140ef4809979a3cdc90e845f1e551fde8ed91ed23c6115490142e985d21aba3f2c13d2ce51f8e1ff849e8c9f0dfc2a888c68bc71f0449845d9a7b616b22e8c7c927bd171e0ff80c12cb516f645e80a7063223722c2c1fb2f31149ea8987a52565149617594948a0f5fdc44744b786a25522255d4a3116910de24b849f01c612321ebc6931e250ec603588b0875f511c2c643ad814e5a121d5c7090e710e1680a8e8084173d147914147828e09441229004828f409411f90a081931c241a340b3a5ea142a045c18906e5004623980108047479c20091fc8033166c2cc84b6800f001c43084408023008c1ff83d70032004403e402387ae02cc01180c90116082c0a39264841735fc1eb85e30ba2177c2ec820b018204344be85bb0a9a25fa105d38f07ad022e0648023037602cc04585e307560ebc1c2832307763f147e884571fda57743c0820a870b03241eb91ef028f04349c740c981660eb41d583af01660e8404585d10bbe1a041d583af074209b43c0832507560ebc1c2922e8047008c1d580110762051c06481470166022c1eb8023003e00440aa83bb075a031c08691ee87770c941918fee828f02cc2f183ab075e051c1dd826d2bba0e821ddc5d10bc61bdc00f80112936031a0a3c0b3003e0eac00883b1028e14041dd80c72936178c2e888d50de10eee2e885df07560ebc1d087810d010eb61d583af2fa10e869298507242e117c791426da49e204c90b845d1e45051e0118011029903260a685048167022c05983ab23ba5ab4423884125fa1fdc41f8849006a0ec48fc83ad23ce008c00c801f0bb20044064814724020c7c26c8329062646bc4ea917d2bf213fc2c490c1125615242c289e50b8e58dc4ee41478bc6174413689e50dee1bc4aad89dd028e35fcb0c91fa828f13443688197076247e41d791e90a9213ec2bf8fbb13b2048c0a3852703f65382064c5e3004600642e8801f0022254c064920104da1bdcc0d84fb1f7604f4495426d876247e41d791e9075647743af95db23fe1e048fd929b254503260118011065205347dd40b381160f5c05980c929364e3a064c323064a008c00880c9029a082e1918317003217442ec8e7f27463ec4b3295f90e623df41218fea8193178c01185d10022055437b8fee8167022c1eb8023003200441d7820b01920c94185832324aa463c0598fd084170f5c011801900220ec4192830b064649e48ce8fe50167232c0a9938f09f602ca064c08b0192082c2f1802307420eac1d683af07620c5c192830b064609b47e28e7f1f623f342fc96ad05fe0bf441f8845288e54b419a884913b2275c7be84ab0c2658f421b881084db15242f180230032007c00883ad0762054c495858909f616144f291a713ba0bf4b1b952d13ad03266bf92a307ae0064008830b064646847f488cb271e02ce6df8972811703244b980c904da414c1d8907f075e41b41d5905f0046177c008808b1da6021c05987e50fd24b0c42383bb0b7a572c3f190828167648c05996451ed5022e064808b202609b482983af20da0eac82f85e30ba20ac481290870be6192c1dd917310821d7c3b292fd211219d437896b7087f1cc4c03426d8756417c0118011006200cc7698f6b029a06bc0dd94dd210622644ec408b81920ebc83685e30046022c40e826d06ce0bfc81d836920a5022e1d7906d0c9e022c1d8907f0756417c01185df108a1f8421f852521061f8c1dd83b700621344ca395871da51f8e2fb87e281930ec41d7906d0756417c1eb801f0bbe115422b84592106421c769907701920434158880920a6404c7b599470066239c136881d108a0ef419387e38fc64222473c3af20da0eac82f8457210e1164769907707ae007c06482b12026414c2f1802306ce0da417f903a9013007c00895c88fc717cc2f79087210a1e043d5450788ae20221ebc3d70fc6019c4c9850705c2274244cc3af076241b4292907e902711542318f30901b094c731480988ca3cc23f1c3ab075a047c1eb85d10bb218fa3dbc64b08ae19d2283c3d70a0e38ca3b7c4591df91d06885830b224d19168b2858f864a449a283c0190ba2176423990251e3e096c12b90a122c2445c32095f90e6211c6238910a88e71744008887287af17441d58011075a10a41eb8e3308e621cc81244738032176412b8241222e428423995f9221511ce2ec931308e30c4c8b243d78ba2004403393bd10e60f4eaba823d17d90e167a6845924a90c061a794b6855744dc22b914683bf643c06341dba48a031a0d6c0a71df903d6913922f1fde136c93c407b870a076a033c06700f6077c0118011075a0ec410280f528d205349aa839d072e1f341a782ab12ca24644b3895f035a1b640fd952d217a255a155c205073a1ea4a0f82670bc617443e686f10f6e4d54a3483010556280c4ff96eb12710c061c6837f13990aaea3482ab139a2724bf08926855707dc2f185d10de20eac1d8817d1072281c4a182ab027a141c9db42ab93de178c2e886f128d20eb41d882ab139a26fc49387b9028a0d7c0f995c12ae654b44e042ab8bc6008ca3482ff05560c044f48942860305f40f9813d1f560bbc4d489b90e8a) (q (ReplayFast.packedGroup 6 0x4cfa3b6c45f08ca431a1dcc03107710dae0fb836a85bb173c16e46af8f825aba16dc7bb05b51aae0fb88988bc31164c6e45df8e9e1e0a2edc0912f7d174e381988c8b431a64afd4085881e02122aec04930fd10d61ab905c86fb07dc9db437583fa4aea1b5c7bd29810b762eb960485b70b8ca5542d9871a5dc20e4c1f303910a5e3e09530850f15b4c22428586b2527200ec0e32591005e00b93e700390a0e3e394748503078c1a6401d850e005c00e828129362302140c217042a005c9da837c803b0074062828305020a12062c017018a526c47540c583da0b8c4c1401d802e07b400e800f052e526c2ef88eb018a5aac4a282151dd2029c4b84297852e09fc10b8215002e4ed40f6801d001e0b7406288f311c60b6c7744297842a084416c8383202209fc1b59829052d0dae10a82d9070643b216ed49b002d0b6613f8217042a005c9da837d03da258416e821521d90a160f682110426085480e901105863ff20c0cdfb1c2a090c744408baa124faa00bc1ed042e00841098215001e005c21a82850302262c11382d901162514477838d027a05347ba42d9802e10d40c081ed050a089c10b821312de1fec17790aa850b07b416c86950ba6178400b84350d06085c1088213042a0a14463808b06d626b44a589b712d615741c782e10f7619b4862905904861682142c5d30bc2005c21a8683050a07b416c8695002e10d41ca8217042644440c0898b123a25bc4bb87bb0e8a166c1ba89870dfa205c461863106c25d5a1bac217042623ea0c0c2d90ba6178400b84350d06060216cc5d30bc2005c21a868303da084410a898305b23a021b5c217042608541ba83730f5a5c420c0c1ed042208540c0428583da084410a89b112d6060616e8e80802f07b49aa88d3002e243c50280c983fa1f0ca35988e802f005c9aa88d306d6242406489f7118e271c10b893b00d60d6c1c08e3d119a0bbc4d840c983fa07b406b8597042e174c10985db0eda18f449d806b06b6060470780c9044e26c20c0c93b0bb6174c31e81ed072a085c0108211001e4c4c1b18baf136204ec0a6815b100a0a140c089c68b431aaca7b436ba6aa234c2d0801706d607b417086af03da1a5447281fb10a623e2357c56511f10dae0f682e10d2a1ef4108821301ae07f4a35935129f255442a486af01424ce407f86650fe6387445a836a8d5f07b406b82e10d2a084410a82bd0cca1abc45a87f3035624cc48a86cb840252622d0d35511a607b410885d30bc2084c10a96ab0d063a044c588eb13061ef406b81fd0d2a51ac9a894f92aa215244a2897b040216840c586cb0382531470548fb86c60322477c5e50ba617842ed898091c7253c05288f2802f005c007807691a728044698217042a0e041c689c501162572469c905002e084c00788e311a601dc70848d3920a238c00b8211001e234c03b8df691c701ac49b48d383da005c0078227047e09044d78077119b174c2ed876d1ca20d8c31e48c1802e0844109800f203a426c03b82411c5522f61259004905718c4358437d86fa25bc1c4894e86fb0df41bf89448ff71fec1c0838b12dd1fee4c5837d13951db610882131c151b2e31486b1116a2474219c7f303550dae31486b083db07b410982150d960b441a2c7a929510cae3d29404852f0a0414b8eea85e701ac0ba42f1a40a4154189917e850b085c10a808a83db26740f682f30f8608244cd41ed83da2644178894902fa0a144d0949b11de10cc1798209133622f44ca42f3850a4d3c4d042f1850a4f9c4d04285868a0a144c7843305e607b44c885e5042e174c3af874505e22524100899d0f761fec3b688d3119a20ac41a82ef065653ac8c1836b0276266437b817b0afe07023fdc66b13290d16142898f06a6248a178c92303e60a144c781ed13220bc4bff42878422085421a97e505690a1621982f303da26442f282170422174c10982152222265c1a2834f06c6267c37e828513421bc43a287b92dbe230444e876d0ff625a410d9017050e40b23fdc433068a0d8c4cf828513421ee417981ed13221d141a78217042644444cb86fd2dbe230444e876d0cca4022142c9230866005c007828512d210d4477807700d6398a142c923042e084c8888997068a0d3c0ae843303da26440108211042a003c10d93e71292053409e8f591eb60a143fd4345842e084c1a383450f4e64722fcc7bb0cda1db2179c2f3086707b44c8837f070210cc4d0443584220854a4d992d056d0e4e0fc839285e707b44c88217002e003c17989a10db2267c46a88ef086a0d8c4c7892300ee0bbc0358e3c886b1b4410b821106050bce1798433a7ce2522179c923032e0084108800f027a05347b0821727f90bc62a4856929fa266a114c37303c247841ba41ed842e0854045894903da04f449141ed842e085404593b506e607840f581ed06ea0bc44d088fb042607a43d6834d131e25241c688c71332157411442f1801e4b42114c8e3042e084400e8213001e3ef47e08f9d1ec23dd48848af705e60bc44ca8fb71f6a10cc21a80350bf208a247dc949071a085c0108211001e248c0a6813d27fa3d82463c195118d23d60fb930291e31a84bd448ed80221ba43d6987b2cf523a60dd8093287d239e64c8b750aba323a465cf1723e206747dc48c7842e08543ad837a8bbf5f94c0a44738a8e15043a7859482db) (ReplayFast.packedGroup 6 0x9ea7a6c4e51e993a2e745941ea02b1b747f74fd782624dfa75fc6a71e913adebe58fd69d6b3ad475f84571d6d404e27284e324510fe649983f8a023181cb01470d8e221c342f350098ea6063c2a24ffd8f8a0b040f6872913d224b27f3c65d0f693f963df87c119293f66394872f0f693f36842905f080241a24a1c03712853ef66ff9085080e417a7dbc01b02d53c8e24d842a9e3753f424d4e6987c6126a6e6d0bb32b60aa26e3c0ab015228aa14dcf491b9a3c8a14ac29504fe4d7410f930b02a2181c14d429f872e0e640f2947c853b3784777429b8536371c14e829f04c2481a6e3ce69053e371a14ec2611e350a6e14e829b1ba609847a94fada59e0e827d5c5cb0471069e31181a69f4b11cc2c64f9d8f8a1e12795c239121a23340f84f29802a245214cc1b9036607c214ac299052a3ca47954f699da63da27cdd355092d0a66829829585320a5479491fe9f0705ac0f84f2da3660ca47d64f299e5a3ca27bace63080e47f27acc0552d710bde17b85e69e9f24244714f458ef61aca794c27f1e623ca27a1c48d09353cb6a4d8f2c9e731acc2f34f37801a37da798d72901953cbe190905a9e5b09fc3434f2b853a421a794d71d32a53abe09580248ed31d8c3b4912e902f3abc40b4f1f8c1213c4cb14f139e26050c0a28a089e27286409e8a2e9df70c74190902c9beb1d4c6fa4ed19da23bec8aa4ef9831e150a775d8950c85198e13b86629dd31d4c29f4ed9863a0c848444ed5825e05aa769c31d064241f2765c7690ece49d2764d127064e4592757c32920cd3a268268ec9223502be01780ae9d031c1cb9b4e6b924a26ea714d117209208f48594e1da0ee49ac18991949c1f5e1c8a74dfb865248026fbc6c705f937d632e84529bdb19349624ddf8ea615126e2d0251f220c448854dbfa5e650a498e4dafb2c20ca49b14d7f86220c748ba4191832206340124d5189e263f2699d65d0c0a63d2456c1fb00e222b248cc9192a71349e3028010995715dc9b287a70b3d315e3e3945097db144c29885330f6a079cb464bcd88f24f1202ec05d00b207c2366c1eb265a4a9c34c848a826f04dc36695ec975f0ab4b144161aaa605842674ba58bee4f4a5bfc4fb2b0d2c9e01c89c0963f1d443c34b1d8f825c2496a996695d702640f847378e121cda503c63106c21c82502c2012799280e227844d0cba150a47cc10f11f1280645487aa93ff0b34bde49fd83e224344e049fb821604144dc81f092b361f437741e783ce25624fcc1e7298525d60f389749267079c49949f783ce55c24fac1e732d127ce0f3997493df079c83549ed83ce65ca497c1e7125d27ae0f38b1c93d3079c6e249e583ce47aa4f0c1e73109277e0f397a48d8b079c36249dd83ce4a724ecc1e730e1275e0f398b293ab079cb5249d383ce5a8a4e8c1e72c191b1e0f386c6939b079c96549cb83ce545247cc1e711f104c60f3813091df079c47749c983ce520a4e3c1e726b1237e0f388de8f1b079c3c649c583ce4d12471c1e711c5270e0f392dc9383079c96849bf83ce4b323dac1e70f6907c60f381f0937b0d3c92196a9307926ee48487389373079c0d792d0936f079c4ac83f8930b2e944c249b5821a433a4d9c055286926c62eb85cf0c7d26be30985c8935b05fc9f849ab884a186431e49a98b9e18f24d3c2ad26b9269635b95a89347175c37a49a195a22eb45e3499f932e21ca4cec01b04f5266e2eb943693330024a6a499780124c7a4cac0390299264e00482389323186c31f498f866a0d924c6c5d52871262e2f78033077d262644987f112cd261e0fd835f217926164c08b870a9e2dfa4c0c5510ad233024bfc97f0ac632aa4bfcb7f0a962df24bec5dd0b9e1a124bdc6050d0925e600495d48b4b1a842d28dec8e031c04b72497780164cd24bac037298525ce27993ca8e171c2c0b1851a92e317f4398966492df0ca47cd496d8f7619aca7a496b8f4a5a6a4b4d11d20360c4c880496783fa03fa4b2c7c30d610eb62b383ac92c712e428d49619f323e0c1898f5a92bf17f437b495980be54fa4abc6390c6e179a4aac7c32845254e0ca875b2aca132c1bb49518aca4d3213cc09d0cc209e24a7c1e7270d253607580249297030c05d868a92931b04b819380928f12e49b2857d2ef514b60bf81f70a59250e048966c8e171464a72870b05f9250601f8129035e053249ec74f0f0924ee2bb859f03c64d92429c56510a524e6023812d09e6054a49bc61b084218fa49ac60b2c56003443949338c3a621a008c01132b924be0089958925b0044c8b492b80225fe2493c01123452496008977292470044a6849218022632a48ec01132111d4e0088752889300442244919802263ba0c7c011031d2456008966a922300449e1490f80224caa486c011293d242e008987a92130044c4f490780225132482c0113169240e00894a492030044b4348ff80225a3a47ec0112add23ee008955c91f3004487a48f380223d3a477c011298d23ae008944291cb0044908478d80221e32454c0111151238e008934691a7004491941c78022071a3a6c0110e99233600892b88d1700443454025802200922f3c0110bcd231e2bd94fc81cb4b3c724985f01c923067578ed89133004403a95e5022d1b263648531099d066616682b90331205e58f90188ff7084410990328727056c1c947838922)))) (q (q (ReplayFast.packedGroup 6 0x434c99592852dd25d44325934925fe22e2a6ed5f5320656aaa6ac2492766520aa68c51f0a32058c8c454c791f64a4aa62d1271dfa066c7c854c3a24e0a9c77e54c184f20a2aa55ca3f05d62f7a4d4c5d71351529625f8ee8a5731f1495c54a38bf618fc2ea9854a7472764c2a4c858a125d44b74932b27461d9c26f8c8497670a54b588bb295432a8417082eb14c12a8655082df18812a7e54f82e105d6297a54fcc3f05be2a7aa4fc9010915526616f82eb1839525663c863118ed520e5c1863117094556301877b22a951f66588631195d51d62e598d8a8cb08bc2f348818bba22029c5c00d2715514628485050aee133aa26c6311511138e9008fbb09c647eaa21c65730d50a8614a90251dfa0a848935437a2ca442c18a8f90a8472f7c3188be08ceb434cba892850c9619d2913c4d1244d4a16942824921c550668939191a2ca0c9c7c850719f2a40a4188910c9fab41c48c883111fa9505e39489f51249500e22785cd2839434e869824924a11dbe8a3876f226d4ff61b197dea7a7078c0de4d27802e349a47cc10711f114b62a8852c8adf15bcba953b98f724f4a205c74b0815004600b8010a57b0a5495e4a018ca628024c0c567130125262768948924f173449345718ae24ee2144c29505110b762ee82dca7eb0a54b4148e5802e2392776c0451dd9343e3df8d0e963f1f2458f53ab8f824eaa9f8c41d309d4f7629784eb0b9a114400d85cf09994f6e00b85e6832717f40c94007874e001a8cfc02b233d16f62b385bca7a70d64bc550f3871a43ca205c7ad08154f2e32a8b208207062408153c38f7e500a174c7c305d14efe268995a87d30fa4a7253bd8ace589a134c38104d14ee61c3946493b319444ec4903842e240a9dbc1b9036625d29d1d0df2637092493f52cba5964c6c5c94fb386460c947d951ed852a47b4893522997c22f7451f8bd903fa5bc213bc0372baa01da0c6c18d04ed3f16914922f09c63f129ced5cf26393ebe28285090afe133a769ced31f5d203e0f9880ea71f5b647c1538782fa53ea81ec325061e40f2747c2531d1d4dce1a4976f11994d8eb9c8e9ca497492c79e845924413bb6b2485cf10e53a4e98a8e93048e3bb29acc2511c654d4672b8253208d3a6e74d915f04c249fa9a3c5950b2214cc28253459d424a1c12790e4920f5dbc483533f8a8e13ac6ef4e51a08a444c1298e50a387115c8e14277802e09dc1bc533596222bd458b8839155d3b8e7719308a3631b0cc504f379e6e21ca87fd1b1222609847284ec39d8643fa995d85d224d4c6e2b6857119e5131e17c84c705f54c4e73f8fbb20a60c448be493d823e31d21bbc78b127a163217bc7b90db21c7213bc27705ee0dda981c68b0a394b765c28ccd0b5e318296ac09904f9428e8038e352146090481352cb8b4e545c96552d18a0204c493e46c98d921422966c13113dd4b2ec6285610ac62e1a845c2532115141e3de850727d53996c378e64a58b044408481f08b47168c3da48178276205a1b5c38706d5045e08b892f218d4b064849890a5772424b3d52b99212446c958c7750f694a8e04d844ca543017498f5277a4ee445a94ed0231f1e0ca48ab50839d36420c129915e817b02dc05e8024a00f401c70d823d1c014a6e1e9983aa51b098412a8dfe9c53655493f4147828e38a293dc5310b1549e60b3890ea4ef396492dc2532091494e3e086db2eda4eaa927ce971c15490e3599588a4831d3c3da523d95aa159456246758be6619433a423f84ae08fc70c523b929e08d2919c0170386071401c890c815b00c405683b8a46302dc05e8f82a44f132c07a4f83919a00940f8813306992e464e38f828aaf25fc65e8cad0aae2e024bfcb9112fd48762ad855118e926f64de953aa42f1acc37750f7852a445a209c03d0825189e3878626a1a3236c7164785802e24b43c250c9937e04c42824997843e08742e589969e2f172c2eb86ee9ddb432422b90d085270a4c15382911dd90a4e78b829321ed45de00b80249d9f3b3c22f91768d931b24282521180c62432902d6a7273947b68b182a3204947ae4968fbe91cf261447351e991f65b0a7b4c29521de458c1498efc9da73da4769831f1fc5479e0fc8a30a3c737dc6d751e183de19ec16b44498a1211242c850f58e1a0d32606d0f506be303287ad0f515c9401e1298247200d476ec0b8590a36727d4c2a47558eb21d544ab51a393a64c4a8d0c8cd06c9467630093308e471efc3914d0f8f821ee4687518f840a4c5a84dd18f21360aa28c7c143028a2a9a8c1c50501ea0aa28bfc093091945ce35986c50a0945564fa8684a2971ec43d48738a263653436a511b92121cd2487c0b7121d43d61aa8ad6a1db182c1ea50c793be03327dbc0131f6d203e09e880ea18b1b149bf50c1926626da855c7cd0e6d42964c29868a13704f45aa509983ce0fea843c6b30dea172c38a5081ab5e0bf283fc10f020e07c283ec1a3283d41b638687b4a0d7016411c5069a56a3c8a794c0131e51419e04895dea05f413c81783151ebd417e05e8f2aa0bb4ad4214505b9d3e48b42039284a0b31f144eb4fab843a087c0048faaa0ab08ac2e2504d85ce108a47ac94f047110d647a8435112140ee19e87b48e171ae438550178ca61d542f34f2980123ca22d1c5a30e1e179a3ebc6ff06aa1f5a6d7d9611b5e55ac844427b8bba) (ReplayFast.packedGroup 6 0x3712801cd0d1c924424ab9465d9fce114232cc3650cb919461a88af08c3f3e1488e8315220102ce0cc807f083a1944a95819900fe10748db80b3055205b4867938b00ca29fc6578c4303f222c460c861f00764e5448a829f1f7e0d9230fc61f0cb102ce0b6819900fe107428286b912c219440b6819900fe105c20e83ff219e4e2c01d941d00ee17342e78051164202cc3e68fbf313651447a140b38a0a14241b2873b296e4914bf580b28cb30d9457f465182da066403f8417083a383c32c8b310ca25694afd8f1a8ca3194c32892091df73f64a5b4b318f9a005cad785d50ca219544c6873b073e44f424d46598c060d9476994b71661187e3e695a887733e44812831d0622187c88b416d82da3bec0cc807f219e61dc20e83b90de64f9ca9591611f22104c9df81430c622c521dcc16d2af23bec0cc90cf30ee0ee432c873a877313440cc807f083a54ac0cc849b08de01fc20b841d07fe433c8b08efd226e45041dc883f109258f485093951e1e0afca11416d833201fc20e91b71df6433cc3b816d08274584a95947c82db3bec0cc807f082e539420e83ff271602cca2885cf05ba50744b040b3a36e126c237841302da3bf489b9163228e02cc1dc4efb833201fc20b94e5219e61dc20e938b2c3a383c77bc603002e3b4ca7e8b3109361f243ba839d03c23bdca8586f51ea225f435986a12b8d3bde93e94c10a893b4ead287812b65383eb0e985295ff3bec88b465daad6409232cd0251f220c4430fd033066a442a209cb210a0a177422184ce82db3bdc0b642798c3e4ae20ccc199007a196457f82211da60afc8a784132afa09e232cd32b03332bfc8a78ed303324cdc32e90b50baa1734a1c941d20061964af2465d83324a4c06e8e0f15fe500c7698199266e453c15f8bb483333b4c8a782e715fe25dc826940d217e1974a8888cf089e652488499330f9a066232ed14f1da64134a0694aa8cb3196432e89c53265413603f904d229d42fe15f8a369ef73c4c1758dcc9da72bfc32a954f27163dec1a78aff0caa587492294b7132a5f547694f7b95fe1954aa791c72b8217ecb02961d229e42fc7bd9076a17f25dc8a782e715fe5514aff4f7b847a3dec19190beac0b4fe41b193a8ab83453c4bb961d15fe5814a6695c12005581617389772a2257faafdd5cb2fa95796c4a99332169577e8a59766abab1b0c37b4b03960604f45b7419980aa26cc0cc8ee2ab97180c370801712ae240495c50ed80764dec876941cab93406c7c283112201570602a81a728726134ae192418f924902ad7c6e92fa95306a6093caab533efc6fb896097cb2f943594fe78cb23f9aab8cdf705f20bf4ab881a2aae714ec2805499a9322a1c1708a52aa8b4e2c01c899500ee0144aa2848aa9831954bea86030f921b943ba890120d9450ea3e93eea24309fca60483daf5220f27c5cf8b22860c9c890555b9986332c16c8b82a98f56ccbea4f219e42117490a4efb9df63d6c18f8f9882eb05d40fd9776a7df556c8145229a4125f5257fc5bb15fd3b8e4eb88f49dbf174c47992b8976b0a545da4affa452235457f4e0f81c64a4a57fd14f15fe0884abe995098f3181476f97d695ff453c173922915fe084401d937b0846618ca634aff9c1e48a4ab99229229e0b9cb92923f08464cdca1c85d529362bfcae18ee295ff31e463a8c7715fe31b493486310cca4fbaac3c12b304155ce99b89b2a45348a4995c03d00ee0154abe932b206548a62dd9228aae351a45f25229a656453c914930929570afca0b53fd8f9a1c249fe51dba3b61412a0bc295295548a6995914f00fe0b9c21192292ae218dc9c580170f9a4acc4ca94a9282e1c9c4fa88d2a95352a42435417802e108ca0b86392ae6561c4ec8146ab0f18dc31c801712ae1eac7a78be528d255d617c8daeaae728dc4be960311c955c6914807f2656453c17384232716005c4d993f90e1255c40cc87cd15661ed43aa89e4aae301fc8a782e708464fe49148017282f1c243e683631566505c39c86c312ad48a603f932b229e0b9c211938b12ee005cab8922900120154a8a9575057d55c600b93090bf64ea4aba522980fe4cac8a782e7084655cc00b8977265601fc17384232aea0a5491482bf052a55c48e35229884618a41a7836529ca0afc9145575b26626a499e993711fe61543e489d3056a5a743a8827caae701dc01c82952752186c2fd85fd2ae6027c15f9570aae757e46d7532b80fe00ec9bd8221265555c61ad8ac4aadf64ccc2a556b9afe3e42aaec35b0551556e7ca832922dd505e38489f4931b1cbca0b4961902e25824c1c6870f8a455439a4279852a49a44c182790036531a13cc1a304f263c4a0f9033131a113aa7bd163228e117c77e4279a9ee09e286cd0d924cd3b7e2ea995728711db63b68edeaaab1f143c3513d83ca12327eec70d13d93cf68f88f3d03363f7285ad0b525253c0ec8195f49def3bdc89e8f02aaa3640c7a88c970b21553e8259292aa93174c495483d907a1ed277bc4571ded551ebd4844f089a1d5c7ec483b90765442a9fcf4703363fa2a98d37f01e93bde22f8ef6aa5744dc77e846522c5429e853916f06423e52a32c27328c9545e9fd93751a1954560d18915146d429e1268f710642429aa84c5d50b9a18faa7dd6dd2c9a241aa7bd511259d4caec678076a5ab062496a50d3852a)) (q (ReplayFast.packedGroup 6 0x593403e957d044243e203ac7cb0f8e1bca01dd355007606647ff8082807700ec1b285328077026c041910100fa0664a8c808300ea09b49ef87a729f600ecab3426d8106526c0cc809b2a3201f417394e500ea618c041811104da00ec985961d283a635cb2696e90b9e271cba3937f1c1e4a1407a96b30d4e614203ac083321e020ca4d8075033201f4a8c809b04da5874c5b96e92e8a41ecba8928504921194770426d9b5e0cd481940758106643c041819900fa546404d826d2c3a526c03a97451fde4a1c944947d0d4e050c589426d8106066403e951901360b9ca72949b00ea5d146d79287244e51f203ac01703321244039807500fa1dbc13692c5119a0cec209426dabde063c951826c8edf41f43438fac8d07141435c8dae8cb3571c1b782b4813706640418111328a026a299d90f0105104e13893d48137020cc878365033254640418111021201f417394e501365874a0e95790b9e141428481310826133c299852f1f5e4b1419d83a129aa5aca04dc07d05ce0664a8c80830cb2026c1b28683052a43e419a948f0e4a09547e6472597a618c45e8409b86ca06640418111021201d424a809b0036008409885012936061204dc19900fa1964041807300ea026c341d49b2b665f5415f409b86ca0b9ca72951902220a5487c8213066a0cec012948f258a2314a11809b24fa3b4c1d0465986ca01f417394e50332020c2828daf08270cdc979931d032a4b121dcc3371b5d0b7619a8dae810701f40cc90cf01060b741dc90ed0f9a0e7c1008f7b2ded0ee60418199219e01f4ab3841300f90b760418199219e01f416e83b921da4dbcb7198770f9a0e7c46f81e505ae42fa1dcc0830332433c03e83b92af2559a1dcc2dd01060664867807d0772104ea0e9395053e2a7c1ae809e8773553476c82bf0e4a505a16ec0830332433c03e82e705ba2cc41ea42dd81060b7430194b72b690b76b0e80830332433c4bb807d05ce4f2c39d849b1a1a52dcae194391ff5020e9aa8082830f3ad4059ceb708be11947e14083830e020c0cc90cf271601f4c3b87cd05ba50749ca95792566173c17e8f7b01665aca16ec0830f9a066403f90cf30ee0b740c3938b00fa104c39497c70cb20afc3e683b88cb31ca414a81a31fb21acc9bf8523291e5d745f78255328d148e30189f50eea1a0a209cfbf23c50ee64fa92292b96126a16ec08300fa0b9cc4581e33289061e041819900fe433c9c5897700fa061cabc87290e5e61dcbe383b9091e551c88482bf282e0b7412a87908773061c0cc808300fa0b9cabc89770dc61bac3978729002e126c88489011fb2400c85f41878332433c041938b1f7e142428281870f9615dcc4d9173099d061e0cc807f0a0a020c28490cf1f7e13441ff938b12ee01f417398770f9a37dcc4d9173099e196424d85230a6611bc24681e513f2009c01d8fcf1ec617bc1de8255107e23040c392c308b26302041d35501050b767ea82dd08ae11647a942dd9faa48d422f8f26810706644bb938b06ca020cabc807d05ce539477b849b29560e8485f94db1c920cd4c8182bf2a2d02ce1248f7c8107020c0cc807d219e02cc01d961d283a4e542e69355033201f424d94db29320e843928f7b04024a9c4fc41879ece41d418a903681670d946d7833521f1020e0cc807d05ce0d94a7290cf271625dc32c80832c3a50742e79451093634341d0949881070d94a7286590106514416e8dae81070d9424d8d0d293236bc19a8ec080fb01f4041990f12ed02b696e8cc4810701f44bb819902225b7400980b30036002c0a9899509a2065c24883ff01e2547c04180ad24661dbc2bf961b2a5502b677e80ad226d02ce0cc807d2dba10840599579077255e400d8b2081670d3c03e897703325b7424a84210222004ca8f80dd003601948db80b306ca1f3439a87030e0e5e3c5c888c50136061c26785051886163477f40b3833201f4009951f2dba46dc4bb841708420444b9998532c3a50742e7841329ca006c28284cf01662312884c9f52b5d187e7f3844a81670cdca1b407d8166643c30f910930c626540cc80b30212044401c807d00a6272c1ce87a70f9a0d9489396d92c963bb48b29293864a4092904c9bf02a5450eca28364a21302cc0cc80730c3e00e40888109137e45da784c2fd1b5d310e6218caf16163c2465650a7ad4e1774a0d461f8c3e06647ff80b29c1f0bfc1b782ba96435f1c6e246598a0a1424590852f2c59061646694d303e206142c8461f8332187ca8d81992a32187c8538e0f2af2196430186f50d863712707ce0f236e187c0cc95190825429e30f80b3214e4406a4d86f2a14f066430f9519236e104c8db81990166124430f95192c3a57fc3b791428cb34584a9590b48c3f187cabc81992a3202cc088810907721964be3812f826604bc0f8461f8c3e0884c29461f83325464880910906ca141435c89610c3e00ecb2690a6a21344040cc80b30222042403a80730a0a1ae44b0821102620092880c1992a3202cc08881090a1214140988e0f221254ac880803b283a01f42e78057138e53948a0c533099d442603a807330a608440125101a7de42d695794948167066400b807f271610740598039274e59444ca80770402014c02888ef139606c4922839d0f4e1f341b2834d2c56413697984fe82db164493e40b3a71605b405997c72af2) (q (ReplayFast.packedGroup 6 0x18fa224c3092031107e45e8dfe883304cc1bc4413ab5a414c18d908887733cb482242cf863e4072143c12f05fd09de94f911283b7559435c990283330d6c1ae8650830b0dfc1c68c6a80ef492c03b8f20828f0a1c5c941178e6a1b144ab410b828a050c55740cdaa92187495c409b8ef61dd4836407d8d425f3203bc463308d01ce0bf8528807b07a49e9403b80760074b5c805300fe00dc4fd803c80ab14248a08504807b007403f803b0216651401e801d007600dcb2694cf0c8640ca01ec03b003a01fc08685bb003a01fc02a949b007600f408596b9138e007401d8643006e5934819803b003a01fc08696b900ae48fc06080372c9a55e49a38c8480ab00f400e807f0c8600ecb5c8057021a00dcc3196dd0346245491f8bb2807b007403f803b021a453a00ec017007a00ec00e8055021604144df807280ab007401d803700fa01da00ec01d00760334085809b00aa17f44d483b8819b00ec01b801d013600f406681170e62076a08bc03b006e01dc028938b003a026c2fe803d019a26d420c841f326626a448c949f022e1bc437a959f0372113cb9a927c822f007401d89a9006e01dc02885fd083e27e437a959f0366062c968409b807600dc0a3803d003a00ec01b8533013601cc4df81168137026c01d8037082601da04dc03b006e026c0a3c10b00ee0804acf409b807600f406680370a66026c4df807300fa009204dc03b0a66007401e8037013601cc08bc12f26f636ba04dc03b006e27e404d8533003a26d44d4803d019a106420f81171fae00dc06381b303161b3492f4117a9ca54e43d3972e819b02e44bb40c5831e151a04dc03b006e026c085807700fa00ec01b810b00ee007420f85090372567a04dc01d007600f420f80370a664324039807713f2026c0d7959e813700ec01b803d003a107c29990c900e601dc28493b72b3d01ce03988ea807b005c01d80c5003a026c02a803b019a01cc0cc8533003a26d404d803d0c6e18e48ce8419006e045c11590c703d2051c94e81a30f9a4ff4c4a8b91138a646c3a992cc828f26cc33d914b1131045e05e812f1b5d03360c2809a807b00ec062801d013600f402ac72d0e620e7a01ec017007600f408280730136015400e89b530e618dc31c919d0832107c01b90c9004a02f44ef80cd03464ff4c4a978f0e5605344718448819b43242e280cd2e661962066c50529ca1ae44b04055803a107c01d89b5006e084c02a89b30a6601dc86480251132023c167914a813700ec04d80c5821609da04dc01d018a26a4ac4803b04ee01cc00e89b5326614cc062992f1352467420c841f006e03340cc914f052a068c2dd948931e2026c97b811706ca051a08bd4e5125e045c7eb906103d211cc07a8bd71fa114ce0f5810512e9033600e803b136a64bc01b805527f226cc03b80e1125e045c066867b01223a2a062c03d003a26a406285fd0773526c37840c5803a00ec01e810500e60314c97919d083e00dc864802513be06640a383b906c9031600e803b136a64bc20f803700aa4ea44d980770bfa038486480251132023c3d482cf073d007601d801d018a14ca0ccc1050216066232cc0cd1f6e431a299c03b006e01dc00e84138f9a4accacf42e79cfe46bc829831d1f7506164bb803b3286540a062c10b3289007600e8221030a43e4062418580760b9c0858397003a0b9c01d841318f214cc01b82130172042c082807311d6526c060841d06ca084c2dd833b030a0884a699269214a38a2299c2e70076084c039841311d60414085801d025e26fc1108dc48827007474b80c52ace00ec1738105021601cc00e841d006e0d94109892f0676431a173c01d083a031401d803700ee015486c40c5803a10748a7401d803a0d94c8780c48223172c9e740c5803a0d9401d803712ee076a00ec0c5007600dc088810d00e6042c08280b9002e4d2c47588cd0f4e1ea409894d31f06461400e919308450446062803b006e01dc00b8977119a4e2c088959e851b067c99d426d9f0e44bc18a91028223014401b820127ce4acc4e587a70f525b6448a82ff0bba173c13e941d10890316062990f007903160888295018a044401d826d021a04140398037125e08ac01d807326ba042c0868037004a277c19d828c84db00ec01b897727165452088c03b007a01cc0858105022206664df8b27002e02f2088c7fb007a01cc01d810d006e0414497822b007a01cc01d810d006e042c9ae8025124202444ef8337067e04448999071070a508a088c68722aa2582084cb5305c22e0a04dc2952d922b4203ed59f006e06bc0da89f8807b09dc01dc19900fa00ec01c803d044255f420e964d21f100f60cc809b084200f204dc03b0072066403f98592dba618cb2681090222643c477899502a606c40c4839d0f4e1f341b2938f2c96413201ec03b00720664136803d01360424088920884db06643e6987704da04448a1989484db00ec9c592b31329026e0cc803b007a04240888b27248a066401d803d00e6044408489bf09a20ffc01c807d052a450c041809b04224c2cb0e9579004a0aec04e83a1250a434c75f8674813700ec0cc803d02220424039807d228600e487c808384260cec4fe403d807600e403e801712ee4e2ca8a93a700ee265402980510402491495989cb03e20d943d387a9271e3ca477686588077066401d841d007a) (ReplayFast.packedGroup 6 0x5b60b6842c8d8f3ca4799416d8d8e570c24d9017207a0acc30382af2c4221cc9fd8009001a4c7c81595cf140a5fcc0b68952a0570abc3038873001a220417f95c309364fec004931f20554116b5f8428a07f0e04ba6503d9c16405c81bc33517a926264c485a8a02f1b1c44095c308524ad480b8e991c15405e44082fb202e40aa81ac315206746041308e3ca0574d14813d027064e0c548be50279f4e0c3c7dd5017ac422f524a9c59512a6051c86f931b22bd3a661578607002e405c114818d05f9381e8648fae8d8f1b1c3e48e990f621ebc7034fdd85be2d5a74cc0170cfe19f43e4911b1d323f741b25023801621ca80fc37f2de51c7e3e0871ea01b0bac16f8c388d8f10b43e4849b27f60abc350801707ca24ac3638bd4a00b4ccc16b4ebd84c209546fc4de79bce03e475e5003b25a2de23c9c79325a5135689a913f09aa44e27ffd4db291212627fdd3fb2bea34320b0c5d7263a0582793d15909a644da777cde11e4e3bba716d01f2276096c7164ff99102570c30198e12ffa12327f1d5a3091927362848505268e27327eac0bb018600925bcc8812b862de4914497f8b8a154ebfa8127025241fa13cc67d0cfe09e4aa4414792fe154c0a34fcda03a44ac12d8e2a9f6f121c24280eb30813eb60358ae09f473eb47d1832723353eb6186830f1fc53df6495874d0d9d3d9e0f581e503793d8e216848108513c9e0a4814b23d1381e703842c9c6b409c8b3825b1c6938a67608153119a04ac1a64e079e4e10a262cd5cf2bc211425bcc98d2a01090e1218e0696cb31645b28b7898b30e341bf8c589c0f0c94755824121d5090e192825b04863882185ce0706160c3c7148ff9049e40fa7a9c087233d06de0db97069e9b5afc119940100b21232799cb8707022d9a796d2b52d964f123d1c94d0919120e34a87a2884f120c2134f29871a0dfc6314d0f9a1e1ef43e18d128d471a8c3da494d81ce2532793c9f5307e1ed2790d7dd2c9238721f2c3e5093d20763d4881c93fb4e749794231802e071495490310296554c11889fc90271e9c4094effa81e126277bd3c92c35189e1f786269da7253c4954e07a0ae0c2c7034b31acfe2cc245dc0670bee22ea0dbc5fb08e506c60db81b103e13b06005958a8d47253c3514ebf8c2e27b275bd22324c613649394eb593a64cf274cc3e51cff005c33f8e738e9a1e1a727c8cd069913263a784c886170c2c1928e4f04b646aa4f5c0152bf1155e74c8e7309aa39f20a3c97f028e155a2b6c7a713d5154e2ab85530ada2e8a734d26124de13649104e31831615025ebd2cb31890f96216842907ca126a178cbd705e1381e7039093049e4032714ce07061e37ca6ffc72929fa27d4ad24df7814e03f26e3c7a50b3d324e807969f25e523f6301867d11fa026a642c6e50eea24cc4954c7993b21eaa621c72922112f5e81e908f061646a25eacbd517ae0c3c6494bd7a34e0c2c8444bd5a40245f4189905293d71eb43d885a2933b24cc2f34077a99a163403b40898112491c9098405246d197e32f8371133a27aa5e9c7530a8d2ece52380a716952e46ae8929495d702545754b35966a3cca5a9c00d21890fd61fa83f70baa578a59acdc723152cc623e81f0964f640c2c54b21a25e44b43b1912893f3059c4fc4b09811a45fa578caf101f237942728ea095e33d3475d49fb837650fa4fcc0eb2dd9272e1ad835d162926ce9bc95cf254524664d9891908c2470a4dac149035e079c01249b3a37a475c22a91c492ef07d450f497583fa07dc504492f8dca1bb42f34919a376116c8da4915922a091412e8e12922b38b4125909c85570aac8b148ef84a209746fe48df80824dea462c5ff079923063c08686917b181440d48458c663012411c609108a53f210dc73b043519d609782fc8827104c97342cf87d6018a13bd29f04ee0b3c897401fa22e007c7c8441fa4ee19d493b825d083d1c565ea96d727fe4f0a12bd0231c62095c88a465993a6179a11fc23f305d0f7630d83dc8ca31ed449987148bbf5e049be435192ae196c32f89c282b301ac0fc815884b326fc94a421f864a46b210dd8070436194412c821f300e086c328953a843f601c10d8651043d096610c88c0843f027c9d4982e8437601c10d88c506b60d7459b421bb00e0964462835b06ba0d4459a8af104363a5c10e94b9043e05448208009001a172c2e78607085210b48c188231446196459d87c9117a177c9bf482390461244c9283fc8cb30e2ca5c92fb29c6152432c955c8437601c462835d06b62cd410d96350ba20d7455e838914464e6ca22421bb00e23141ad835d167619b410d8295137a0cb481548c58436230604f821f2091177e10f86070b9e087400694b91d2e14142ef8e69099d22f636a91312bee0bfa3b7c3171f751906182831f234d12ae25586ac883f38cc12b9024847f08fc20f453380ba50d212cc259300e1dba12cc2590a66190212cc25907aa054420990f691331824422c4f7078d1fee35f877712bd096612c90f68fb3188ca15476f8ca21902311d2e1256a146428d8623206919d69ac8dfe84b352e43b7823f04ae096433a8e9c8edf37fc131824b210a401433ac5fd132117e61c593f50f3217e2320c09f043e54ec320982e8cb33a5c3ec821c8a6714cc328c35b06ba2b4a299c35b052a190c1ae8b09166e18cc8b044738c32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52dc34346838c0a4fb47394651885a10a424d847f07c61942267cdaf0a0a142434195870afa5fcc2674813802250c46fd47a383f625d23aec2fd05f604cc9bc460789365f72211c0112e510ee681892a92422070a10fd505045a1ec44834011a6aa00447be821f190a181434086570ca6544cbfe82011026648444083b9056607147b38f43050e17a21dccf6b043f4914008408f811e0c5c10f8f2f1ec1087e18d83191edd023e1dc8fb3209e0c9c7af404b843e1d7418d831f20a10076211842d00ae4e92008cf7d2b862204c9b801d0c0e0abc3408653044221ccb0e804b001200341cb839903c207943d38379002262b498f81991d8500767be888126aa0074642860532421a04bfe86530cae0ad4ae88043018e1e8c04783791e4100767be9937003a26f27becf7d296d3e1620a848c91cb4ea44d488e49daf159c76b421f8eba087c82349ab935610b273bcf991f090c5e18e8317063e3f022abc5571ced3e8e3d3980e831b0bf40c682fa9f333e8c7cc8319225d3e8e18d83211f0d3e16889911d064e3e127becc8504423dae4098dfb9bf60eecb5a8f6a902732143029633008e63e4a7e881302924f9cc9097fd0d0222043d186530cae544c1108f20812b5eac04a430b8616415a409cc85008e204cae8814c9027321430280472ca6053400d88130d02195c7db4813990a58cc4b980170c0a19f4409881d0f922c7c7be85d71f463ede11082b49f4709f4b4e946506c93e4e7ed832320ed37ee7dd8dfb20a53e0e1948df09ecb005c95d4f4d8c0a005c33e87c50ef2446ca83841b301a127a7a1ce7f1ece533c02490630f4539fe73f849e9e6f4ad46868f4c9e671224b5f8fb69e53455c3b391509197410c012419f833e232a3d1c017081e1e8c24d4e7f881e3d0a642c03b0095008e01191dc99070034500d5ed0bae57e24fcc94d093527360c78bd292a716e45ea4921990218c464147e3802e574449040cd8cfa19fc00b80cc87ef127c8a741b78ef63212025c1b711aa1f8c02583ff07ee17ec9c643f787ee1f8e3f1804b07fe2744a4d81b68fc706dc46a81b72936012c9a587a70f521f8c15880c1017202fc00b8b7907fe4d5424b8881283e041c102897f06ca047c00b88cd2d7e3e0c1a689f9050e27344a947e3836e4d5402583ff231d06de500804b0fc60ffc0db4de785ae07949a74de389fe3a6426747e3a6aa1f8a1fbd7b9009503a6bd980e901da0fda500d35514011f8e3f1804a9a173a8c12390e69403012c1ff849f2f7126d673e83131c7d156e1238de280974d540254345836a26d2169c2d1068a0b4a04accc70ab6342a025c09518f2012a04ac7c9073a078404a82b126f24f9ca4d95d105660794025874b14020d8cbfa9574940317ec99e97670c86186430b842524823f8c24d40958f92012c3a58094833f067c0d08eb88e971dd48d140958096379c00b87c929361e1c58f874b012a0d8c48582fb093e3c849c285e8812b1f2473f8619073a17ec40e8a011026490458f81e52936190c212849b012a123481194cc940317ec9d48a010e6255526f3c7c9073a078402587810ef2274c99e83631bce4e14157937b26f20024006823905f250dc81390e5048e3a826f3c04b0f921de44e9933d06c60ad46f3929a9dbf0c94750825322c927863ba877b13c13a66bf385089c4350d4004937a812b536c15a95c717620252700c1eb0919379e9be82cd13892ec6bf195aa812b0254246404ba6aa012a5b4ce0b066a3d944b04a7b83d22f4a53ad6bf1c1527763cc8e5c9207409c90086759fde0c348d345e99f463ee48fb831522f50fae27f92f317a906160c28bb107022da21f2c2eb1fb909e612482611c4105b66f38f92828f098412a8e008097051c9a587a929362204ae180170096463c15982b1283e05b45bc8e0b05ba08144ee81eb0cea36ba0b6d34b0f520ac4a0f80c1017e1e9c10288d50b8a25fcb29812727c24972025c14726961e943d3949b1102570c46a804b0566181c157860f0bd24c146f080df06f20d94439931f001a5e6a025c017028e526c5bc934b0f521e9c440820511aa0f941b2804b056202e405f80c1283e005c4668429085a5afc083834d1f06273413c828680970ad4025860f0bd205b432b809501be240c13e43e5828e0f94060897f08590f960a388d51dbe05b6307816c84f30fac4a9416da6961e9415a85e91bc2195c04a97ac828f005c0a38b79028e2204ae1816d093e29d447b87cd256629ec13c86071d325ff479b8b65224a0f948fb4a7b8b72588470e4a7594ea051c0b6849f04f20acc303959324ce492485a4a75828e570c53a962128d229ec64b8edf931e382a53dc999263e382a53ac16d093e051c44096211e410f9681a8fb884f3127cbee41478f92051c1ce81e126f20abc0b6849f32a2453a0a3c7c9073a07849f3816d093e005c1a78a750f023ca40a3850125e63f6c8f7830d2329051e3c0867d0cfe127c0a382791dbe382c15983e4828f4f9c37a86c102ae051c9324a758f924f9c33e867f02da127c00b911b14ea3ccc28292f31b5e0acc9078a7914f63d1631896b29e674f9c0b6834f1e535fd409d849f241e284c5398a7914d628ac53b985b203d29d60b6849f010229d415997dc94eb65ac9078a7487cb483ccb8914e82db05b400b8b79085a05b400b849b08520f9423f8f451255) (ReplayFast.packedGroup 6 0x190c24a904b07421c5253aca75203300fc10280390226183c022800b00125d24afe99331c1529d678e8039007e081408d860f008a0a2c53a84950e4a40645e78ac5176a54da80cc047007e41ea53ac045007e00e40238a75262d1c565da87149e3b011c78e5017990a1a1a808cc85057d4016007802102a53ff69f88c848e2b2f845ef8ac50e2a2f727f1c90b1f393f861ad95289fbb1864a4f4fb79f6e4a027e9d225242a116c9104fc188c256627dcc34f31293ede7db974b24593ede23184611e953ed630c841529091d0601d8e668b1f00ec94d874122ca163c8124741a04a591c3a04e018262462249dc577097224ec2cf87ad2e413166157901086e7316470083729b872cd46e14fb3a21a389c12d90188c4f189c3a94f99867a08d24fdd43f13f650126e1cec51b86096c780465f891a197ca6e4f9383ea029c0d241a780ba069a78ad4db0d4240ea722c457229a0c3c8834e119e2a39122acc55904c209247084f6b8f823daa7c1c0471ec93df6302842b10353dbe2c1878a9e333c64a99953e9e333eec78c819d23f53dae3e18c049ecb17fc1e54f618b96173c8404d339a66321230ec605190905ae30e90f080bf017c0b54f4db26a42327a0c4eb079d3abe3a88eae81330cdc04c81f0999b548c666866d1991381e24a95f28ed3142414c868b1c0d1d9e3b3876922e13c8e8b4876522d53c7664296d09dbf526c2ca4ecf93525622593d50d164d1e5e4048523064e061a38ec7970e393a1e4af8777138538b649983fa8f231e44129895294eb29d421449539d0e254a4cec99d1c593af69d6872280ef163403b88ce8a7314e42c64eb98c9a19e24d1c3352b6e57b2490d73b12410f3676f87b486df18241e6427b8b96268a04cc09906de09ec1434ead8ada1482755c0e91ff517aec9c85eb246e17c491a45eb8bd617b491c4e4b861e392a74acead064e37aa722d16d1d52091c8744ded88ae37b233cc5f10cf24bfc9714dfd9d2a37f41898e44908b5af470247258e4a18d44224ea3a4e6466418791f29d3f14dc9514e7b91da3e72291cecf1e3906363d687a50a45051e0a3818c9ccf60c494693629c9b393470283131d59386eb938eaa8ec31a943b04df9a27e0c3c882413983de04e44a6497783e625da42cc8590672640a685d1e522f20c547da4cd78f7a16c2149c29321f9236e86888db1bf208f47094bc19e823f840cd91f497573a7c12390e293d347c4937830f232d267675e97129337342c13082491c35263623084571fa5254e73d8e6f08be372225ec01b097a4c0a385d4e50e1523f65f08bdd158a2eb45e047378f020042328cddb1f0638ea2e9d2b30101133e267809b2745133e01d8651099e1cdc2e987750e521cbc3018017085227d44ce47378136598c26786030dee1944267809b002e57144c6460789be134c8ae44cf91fa026c267874b28624f9c30344cf81361d2c32887c50e6e5e2424d85d32862254c26748fd807610b2077c08d01dd23be38889e88e97026c3434651a6aa026cab7868712fa00443ba87c922aa00ec328833d2862382a386c603242d1bd61d183a5241919f62cb859b0b3a335a12bc257050323bc9a8418da1163a8a066c03f02a5026e5d594b71756063406680170eea19f47fe8c850ef6180c37a809b0e1a23f4a858c79059a0a041ce46f58eea19f47fe8364836f399c89340cd975652dc0c68bab0ef632140668bab031a1dec3a58017031a180c5d5867d06ca1c3404d803b190a1dec9aa839d03c606dc1e786f52a1600244cd41b7975619f40c68017125e06dc34e8f229ccf3e44186910a9bff08846424bab831a2eacc0394c698f3532c9c982b49757400c0c649858f721daa2acce67048e430a04ac095130a2e045d5855917452e468ed85948fa7398c8fe8261224d1a0e0a4878c8cff03e475c4607810237ea0c6c18d0021121e8ad84d922d5063600b8b91031a19f433f87c511da3abc960890912ae1cf43e98787190a1a0c7a685890afa23dc1ce841109d608840f081e50d9e31e4afa84870c0d31e615a93792ba506360c68c79300d06365c883d510d63efc642860532420f0447b93550f9a0e7444095c310e607940c68e7f1c392e46c038b910cfe321447b9393079e00246ff98a91ebf00ec94d4dff972219fc33e8f64988709541308dd69723601c64294cb0442510c15a4b7983762e42066c605002e1cc43948dff18862de406689f52b96126cabd44dda40247e426e8fba9cd73e4c8f7473d92121cf431b8e6a812f025ca4f48cb8f0248a217ac2f511953d0eb2c93d702ae5332769c6e50eea1dec7694cef8a9a15946774981a9ce023a3f1d59f0fc502564c0809493674b3c4d94eaf8f8e6032313c69d0c4d343e2d38d0e924f005c4934217842e3aba79ec1ff20bd3cbe3e1946a9e57084c7954e6581823992790c1ff24613b7e3d390869ce71d4c99f49598bfa25624dcc1e11371248e301892280f70a5403d47858f8a1e12627c39932960e5a606c7c102e90bce1b082f293cb207458f87c913c929a648681c292eb052c0a4802488330bf420c82fa833f067c79e4813981a313c1718a688cbf3fecc8195168a2f145c0f844238cbe1ed2008c01700221a1ca3a88130f921a0cab7947f084602049f2978912ea0d94214842d09365fcc23f8e73146e40dc8024e73a24e3b7c81249758022)) (q (ReplayFast.packedGroup 6 0x173ca524d33a6aa5542677c687092a026a646c2bf18260ad263dc74f2fdd220e0fd946e900f03640bf84311f26201c432887d08ea1e644414c6f808e13cc9eb4c53a9fa125a04bc451012e112a609c03b1826046c991950e9827195c5e7949b0d021874c874bcf954a580a3c3c61d0d0101fe03f819fa936026a03fccef00fe067ca18819f29461a1c3e48bcf19de323414a92b31b85067e6778a730cca31dc699873b18ea127c0fe87c318a6067c05082b12672313c609419f8a921cec63a819f0f0e2dacb1a86cb18f6153c63947878a921cec63a85630ad248746378c7b18e61f241cd874f03c252cc3c34c538e7631d43e181fd269a223c449889d113e53d46099469248a52dc6298b6b1fbe31ea0cfc1c5033e2daa699cc850c3a206ca678cef26aa127c7354cef840a5b449a587cf321e34cc642861d1ffa4b6c98b4c8d84fe3cc2645c7bb1fc52596b2b8216916f040445b8964982f1344a984b2194f20b7c60b44cdab3614bc2ee8e47099a5a6409849e98c0226424c7c2b32da1239e6458c710cd63232306c60d2c5d1fde23c95bc8ecf195429796a72436006c26689ef0b9e1dfcac94683a1f612cc24687ad31e5189e1f7991a80f3189c2d140538bf65d9431d8ebf2b85014603c95a100a2014c14c42af855e313a1a3d3c5068d151601281e70d165a2c2a2456b96421d9c791455785ca4d72243cb6511ce47ea1a6cf2722bd0b961a682e52fe90d3600b84872fea0ab401f80bb256623343d387a5069a544c7764487855a63ac2e5903d11ee4d54110938527d20acc00b803f131e5fd40dd81af036a02ec34192b327ce0174950957f0f4a3be49fd8e490936121c2b587f72e8a47da243d355093600ec2438b4313d233bc6794487890e155c1308eb68ad74d5424d803b1e523a8c36e8e691f0a15ac9b64ea389362d0c7518261262940f69228399189e587c3d39780a0775234b7788e2a06f0bbc71e436f89fa0dba727ce4f069a02fc98249e18c06278281ac70b099504660708118a06300ec20f45178a2e1ed2815c2050efe0e724bdc65512f5409eb15808e832306449bc46aba7821aaa7f1c6950cda01ea7ccc2c1263d3d063d687a7129e3e62534c0170402052c4ba80bb14d10eae3e6836307553b8e9b796e31dc52d4e7a084eb16a53f862b685189f932cfc30d823e974b13945d24fc7813660ca7e1c41b299d26e64cc8051001226e40da89c69f0b49cc3538c8524e93bbe750922f080e4a1a13cc279212932d6214847908592f1628e894b802e252c01e4b51802e3bba5a7cf8525912d36bb696d69697005c7f14b4981360afa469c77513a6234a32cc77d0eee1acc32c4b4584f6182c79c474d8f161e2413d860b0e992d0e1548caf194232c40ac8a7e931b3f244c68fc708b63f0a303c59b0b3232d226ad849077d121e26a8607090d0ee600b83b89683005c93c92a8903b1ec440e91552ddd2cfe01d89bc954b1814b688aa5099e5be2552c73b154a5b4424f45458a3e146c3d387ad0a8a27ba552c5fb0c065b441ea8010944f1c544e049eb8b9e172c4f595ec934b071478c83328e1b1e0438643a9875226923c9c7931789281ebb5911084b306ec12c433386662a924b6c4fb29f90cce5a6935516960ccc5a88a0712da2d0a503ca0711aa2d3a503c33316a22d3451388911186281a513c33316a24d545a581fb19ad281e36c8a06928b075ca2a48ad80d63f82418c1fb2aad1c06035836120f10cce1998b4126aa2d2c51381fb169a3e8444887fd2d2a2cfc3808b4f06c64ec2380d355169607ec1998fa1168222443fe9695167e22b41e8870129ca2d22199c333169e0d849aa8b4b0f8207ec2d8889111862d3431887230f3a60aca4d906e8e030d849aa8b4b03f65bc43188b4c8667289c9aa8b4b168a25143e286e911da275c59f87b502b60d5c37d87071692409c4188333044a1c044e28b4d04361f0c03293668e032d143e287b50e0e2d244eb8b3f06ae056c51386e926aa2d2caaa8549205622443fe88792e8654a4380813b00ca12849278504a0574d545a581fb0b55409e0ad81fb112a21ec400870102e6128409d85030a9216aa811c15b06a66462513d49b144e01ac9aa8b4b03f62d34c47889111261ff43f881ab03ae41840b8501f82ba53fa5e2c48f07c6625ca36848a968b2a949aa8b4b03f6068c3468b45169a2d3c318982a968f1f0ca0393c2968b2d1c5a24793891e0f8c3c94b47969a13443e18b430abe41841ad94912e86019459f836304352d165a38b4d0f8607ec0d1868d0f623e84449889f0d6218a4c488b5110a62d0a3c9c7a90f252cf601d821a92db289c2b287bd03fa4fac449889f12da2cf43358891105e41bc429989d0f322d1428380ed0da21ab431486d9169e1f34c0388f731362a941a78b3f178a62c439a48698caa21a20e1c20526aa00ec98b41278e2a081401d839d29364c146f081130c1e1e9c3e681c301be594c1b2834d263e172c088887317a902f6102803b002e1c5409388fb2f6a044c82081af017a017494d4127840a0e743e687a700761c5400a89bf024e04ac0708365069a50d498f98811ccd046601d81188bb307ec2ec8172a03306ec4bf4f1d8076046a53ac107137241fa38ac205328a3c7401f8045057e3c7401c803f1bc2081498291df0226046c3078045008e40641458a753266) (q (ReplayFast.packedGroup 6 0x18c401d81cd0e2e0d941a782950db20e049aa8679158a2d345ee46798212183c10280e1069e1c5c00b97b5017e02e446681f10d36063c33c469b840a583ca6f46798db21d7c04a970a839b02b438b8365069e0424a0b9469039a19e45438c0b142a1efc34d869f0db22d34542988313151a6e084801726aa1f249f38a85073a28b4b3c81e10d562a0c53f874f256e15f4477892b26ad19e6084941728d20734056871706ca0d3c1758b1300d607e433c8ccb26aa4f9c661972d170519e658980ad0e2e1d7c3dc86d907021d147888cb902d21a6cc4182091706203c33c8cab197d1a6e3af8b131986556ca7094e925664db44b58cae839b317c1758a6c815b22a4056869b039a0424a0b9469328623641758b8318be629c4fb48a98d36073434fca8b05d6332a34dc8d501590736a4d93e7015a07340849417296e1cc434d869f1f8e5fb234dc8f7296e005c4e28de7121622a44f4869a815b266c056469bb152567c15f40ad852a2f840e681090d36038401d86432f6a4c8ca3484950159073652881cd0d372a241758cc8839b294414a8be10d36042407081cd00765ed45c293230c1e51a4363897f2f9d294634d88d514a1298e084829517c62b141998bdd0c1e02840e44a51a82e0424ca1946911b20bac6658b131706317c0fc89f793ee15242b494fd198527de589813d2fb253c44fb8c4691b32a2c50a8a2d14da629c09e88d92fb253c453189f785da2aca46cc5490ad253f4542469b8d3604244cd87c529364f9c01d941711b223dc4fb8a5105d62e0c62f8b13188e01ac1bf903694a329b45168a6306fe0bbc819469b8d36266e66482eb29362a2234dc1090d361a7c00b91ea931728b433c880f20e62a0a084d4991316266c01d8a5116a204224c5c98b29364d545908bb506b60b845b14bb598365f1446a8c1e96c7526c0cb955a964330841708cca9337266c5da81092936620c92280bd1cc929465da80c10211266ea4d88d50cf1262e58982e115b519e60cb808102165d14c01410b832e04f40858b0a8ce75c54a25464d81023f6a1fac47907e915665b18de887532c841758a5084f300ec124d8350492098412390e084933a74c1a82491c3108762ac98351c160ea410e8673049219346e084e5008255dc13c4673843a15641d484d1306a382c6e880412aee09e47fe84e51bd1087610e8559b06a382c2ac8261048e08848664559b06a382c2ac82490442384a2acce0b044239e21d4d8351c1608742ac83a90c9a37446f493e904f241047a48e4a8c9b60d4705821104be09247618dc11bb241041728f490172393a1d4c21d306a0a5470583a90c9a37449cb80411c2255dc13c89a70eca3ae4712464d843a60d414a8e0b0bde09244c58dc110824e5c97e89a71c22563c70443a9843a60d414a8e0b0cf209246e093970082269cc758e112aee38242e686a708ae118413c864d0ce638544cd87650752024cb538e168cf30874c1a8e0b1ba20104abb832704f10876c1a82951c164dac1308247272e010486190e910e60874abb89a70b9a173c13c90970eca0c3c32690af1e92436c7bf867902aa118497b92f9133611f4ae782872d320bfa821c2a726911e360da95ab17620b2c4df878ca07b304ca39501393d621ca802c5fd0f025694bfe86531386531a7e0cfc1249a11549364ffd807e155c7f18153010206d44df426b8be6115c975826a9ff3137c7f74fed8bfe1864208863e9ce3486c23d8579092d1306023965283070d7c0c1448795222a3c3358a7e89070e5424142f580e25242082d67d30120afa06ec04126f60844082810726ba21cc11080c10b961734825842d03ca3a8c47d80df01c60374bd08e7111aa4d2ca4d93551c9e0d943d284c10b220bd42434fe38422010447d812b020a041c06e81e5294e410443985cb1d46393e46a934b06ca1e9c7274fdf84fe4d748f6462d8fe2224cc4745ed8dfe1c7a1d4c8a5113622842f686b7075218b436f45df8c36177a4fec70b13f93db62788f6c9f0f13f43794ea5833a3a927c0d8eb05753d2617280c12c3d2eae7a4940d1756458a7a4d37b001258447a491a5061a47fa7a4d3851fd91ece30082110e621eca79ed8a500de01c450a47b3a7a21eccc998658914f117c4534f039e064dd2796c1a3283e2ed26f6c5f31bd91da60dc80930a5e566c2668e470bba1da2453c2a70c96021c9a488a732452eb69359195061e47ba533cbad14ce0b8452d86af149d299e53386af15392eb680682df05d62eb2794c20103793c9e3ce963a9e473f1480984e1250537e66fc911e9817513454349f193e228aa4d7d205213d0e961d289ae85233e1c1488f80935726ac300842c975b2eb4605482b91861f0441986ff327e495a3c7c7bf10551c763c7871c8497092c7b84ef98076376a769d3dd09d60f3c005800d214d2dfe0dd855316fd3afe2a9929482ab0554928845b24fd05560aa925108ae48aa0aad26724a2117c7a480431d7e13e40dd855302a93afe9288feb08be3d24aca9287064e47f275bc10d083a26e4a774ea382324f820c8c01703211ede2f987b6897b003425e4dc384263b4a63dc5d71b85250e3e38c7a910715844414445821a250a073c0e7088925de0fb89768deb0e9c37a4e6984263cf21a2c03f068939261098f2c9c5340147144e0fb25a3fe2487c1ff121d04ce0998e0e9b87) (ReplayFast.packedGroup 6 0x201cc748a51004a014c4008d8a94a329442fd8c850d021f1439c8017121129461598767100e54224b1c4591b31228e2b6951c900f16742cc8597013600ec2488415092a4c1433e8cd112c6336a10ac215042607b469782c31a5920062318dac8ecf0acc6da8d751b16634469a84d91b42134401284591b321d9c6d247db91460f62159cb6705661f6c6aa8b551b691f6e5b382b30fb623bc642804b01365be23edcb670b3a165c3ed8801100e124466e82e114a23092400cb6705661f6c0868801092a597464296a890031f6c5b3884b10011f6e5b382b30fb636d25bec6552fad2d9e343949b1e612d8e26f84e51a992d561928d6c96a310041ec47db9ab60c946c142b185625ca481e4123b17a048c3ed4b218fba62f256fc031150f17ccaf44a578b3a166c026840307b510e622b843892b3507c11a49218922026a46bc06d0eba51640b848558842127a403d65d10033214c8747ff82aa49c23f6c189038106f696a81bc8ed700948934305a39a651c1828d7f1f4d10ce78b89592132047a07ec08901fa295c1758c2e81fb557407e8c2d0112295c56f8433182a05dcc478c2e82ef01b40fc889111261ff43f8817703ae1d72219cc1908662d543b593e718651dae07e8c2d0112295c56f81f912421ef42b293eb1122224c3fe87f100d64afcb629319020202846148c2303ae63fc0b7813b007910ce0448a57014e03f4616856715be07e409e843301fe074c46e87c3185d10ce56f808914ae159c0fc87f111264d3461740fd95be022452b820901fa10cc619858716aa306409e94fd18ae15244038c2a886703f40448a5701b22b7c60c8c2f0f7619acc4e8433116903f66118c190112295cb808c1515be01b4617876b186619ac07e8c29203e1ffc44f98668ed753f42a4820915be022452b858718ae2d54615813d1bee05fc3f693251f2503f6a7e85490112295c56f806d12421eec33580fd16aa37dc3f988b528421daa07ec66b29fa152449088c718561d0c3b5885501f91dae3dd88b511ae1ab43b586290da24c4207ec9210e0e022452b8adf00da07e440087f30eba03f40e981d7015214ac0b78bb7094204ec5e24a6da52e10a2490cc2f18622b7c1af9355185a022452b988f1126227c44888c3124230c4318878f0e471e743914997869e4912490c08905d6295a40bc1e72c110b3e3148278845b08b4167469b826a00922e3c10b16f90876bac80248173119401240898112087459f80b9017a020205cc0b9043a09e446a8089167e0d9419a8c31185e18c48808fce843b00ec05c8089040a0874a5f82d18a665fc210ec8d50c8602e46188c2f0c6200ec04482a906be125420a8c2d03f65bc494d841f185219ec7a0851e8113235405c8205043a022401d8601044264cc46f863d0226526cae18c1920960e8210ec0b911aa30c43188c2e811302e415488d518620d7c617803b044209e4b5f899729361bcc61986d923b245bc0448c151f0a2d3424a8c2c817308140708131328a02e2098d209007200fc08940b983da0b4401d990f040a038408980b9017e171c990949b06ca1a6c46688eb29a604c42c9821d092a2f5c841937b1d35087610280e1022602849908643043a0cf462993031d550b46490949b0de60384102803b0226643c1b2935d14da522416881a30132205a536c20501c2044c9ae833b066a08b411789df1cd2518c14a881692430814490803b26421254a4d820501c2044c05086f31fde298cba28a6d28d2171c528859517ae3fc43358c6919e62e641bf817d28ad29b63798fef14c61a1cbc88bf094c7050467a49218c8624847f54a51a936304ccab87871d1527de1bf938693e710c47e849cb852a19b472e49a58e0e1a8499483e31a1a058c4f9991a93373c3c4d248d9a8c623624b7c22f2aa50c4e817930f062625ba4c5cdeb1d4a374a4b5d3650972612a477c09b2cb90d4610a835091cb13847fc48d99eb63e5412d8dda91532bac13e475d83f2518234fc75d27691a26479941e8caf397c12390b688e75ee423997068497195c1258dda8caf09741228dd886fb0d9c8d383271f3e37742038fa886cf0c341878fee855f0a5481482a322d9095e32b8c1301361a220e6cd27099d04260859778815b0dfcaa14025804a00ec10d8109039a51a405641cd804a4912056c2af04ce095c0e68025015a52dc99a8361235d0abe15781cd004a04249fd8e8b09350abe01d8025015a1c5c08494b72646272c72b869f0db209848e593d12391095e0848025189e0df41b3803b04ae0abc15688a886fb0094c87941686cf00941b3837d0cf3643c04d437d815a1c5c08488a906fa19e413782b70c02239233cc0250cf122a60128109057609bc33cd4b7248a1b1a1bec03b004a04246278025055a5aa21b3c1cd004a643c24f41cd8e760096056871702120a5401d8365039a0384102802506ce0df47968bc90132325c7a8935514c50df60128367015a04240e680e1007651a4a4d97b515ea318c5b393552f8a3172012c03b02120734307820501c202b438b8365002e0a545ef8b1329365ed405f80b90d36332c5c188cd004a203ca698cbe86cf073414a867906ce526c5f143678cf202b43df8367007604240e6860f040a038438b8365002e526cbda80bf01721a6c58b86c7170e23344759355027a05f4a698cc7012a0df233cc745015a)))) (q (q (ReplayFast.packedGroup 6 0x166cc5c40518aae639c6da403588b62212014cd8b00a236d4c68802900a236b2014c0531b6a00a40198152805300a40338053006a357c2ab8d4f077e34fa01ac0531b6a00d40a9c4d51b6500a6028802907be019c6d08053098500a601480511b4200bc0298db50b36019426c8d311b1e36346a1810f020e1d8c01f8d6f137e0a540a989c114ea5ed4c3a8b4117f1136626c85e089ab17dc26a44d99b5a35d41dfc461004900a626c80511b1600a42f084611b5900a60148db502762d8c0298db31b6a17dc1df8843111215cc6d644d9827601446d080531b6a0f7c5b1803309b2130e0868d170986009226ccdb50bee00bc0298d391a6e135623084d50ae5130e69084611a490f7e6d0802f1a62043468c40519b16019c6d08db500a2347c01584d91a96130c1ef93f3174a369441f852f10924cbc52b84791b250f7e1ff8403080e364c1ef8db089b3347c01580531b6636846da855307fe100c2038d931b6218642778da509b204746cc88e908f2043c26f45539b6a4fcc2778da489cb00ac0198d1489bf3a7c4db43df88f23ed474f84970b6a079a028c0671b4204341ef83ff00a1130e0298db51b66352c6cc803309ca04721efc0671b6a0f7c26c84e51b4a13bc6a543df80a636cc6d08067021a005c01b8db50986352c01993f3023a36941ef8d98898700dc0dd855302990f7e3b487e2823b10e497a970480cf34d4017cda11b6a1784017803108ca63245b38db50bc2137c01780310be211941df884311122a1c6d68db50bc2019c26f802f0be211943b3811d004a35c21e1c599230e2f6a08ec7a10b32073c0ee87950b2e14bc1598cbd18e6124c65f8525150500be1e18d8b00ce36d4a67859f005e34ec1928fba805f36d40178d8b00ce533c1e1856d0b3e0f7c6d684df0bc2014c6da859b0b2e1d8c2338a8711122294194811d1aa657d445389430985167e27998788adb13ac5da43c39b1600bc26f85e100ce36d41e18d97319a21c44438a871b36083ca6783df8ada351a1e1cd8b005e137c2f080671b6a166c2cb808516aa167c1e183df0ce232dc2338dad0b36165c2be8b7c8ce3533c28d851931be07a43d68543041e352a1efc0850e1e19c21e1c59b27ee52f41e18da907be3472387d51d0f4e24ea338c0531286019ca6785e1014216742cd870f259e328c66c867105722f9a387c59b0926239c3878a9315022a643358a9695271e840e781dd0f2a166c549852519712a4e0538ba10cd62e7a387c57b0406371cb4b459f8b3a16642cd85970b3e181c67d8cd5092633f4549866b014e33fc9f38b9a8b3f02145c394cf0a3614640f187a70e1e167c10798df1a76351418f83e11a82584c69e4b55a99e213c3ee8889319a2a1c5aa8da70652083c6a44b878b32165c647991b1a124b5c5964b7d9a0619ac68048a7996612e465d44c390ba32b222fc59d0b2e19f425c8cd0805f137c6da85e108be019c01784c290bb16642cd8597196e12e465e402f805e083cc6a94cf1abd00be22f859d0a16217444485730fba63346d3802f1ac215742798d4d114e361a017c59d0a1621843f4845f005e0a9419495971a9a065c63744df80ce36d426884df16fa6344c7b98791b192df62f080671b6a2df42688b87176b362c2ae820f31c92e1e26884e51a9604b45c3846500620ecc2f8859d176a16cc36e92c71b3214bc90d89ee976b13442f8859d0b32165c65e973f1b32142c43087e9258e565c3af95b8970f0a9c6c24b7d96fa362c0188da508ca63225bec4d1078636925b3c0251ae52a562cd8597196d0f862ce859b07c10f7e1ef8d9089bf36d403384df09a2638cc3c8d8a8aeb021c2ce859908ba62ec2ba406780a6019c6d945e180a636ca033c067083610742f04a8788ce15ca2f0ca951b61019e6c58067082a364c1ff8031150e20fc42480670842295c68f40679b620ffc6c5803100ce17825aacd591ac23b4c6ae4a959a3e29461308d748bc3364c1e2c7db150d0ace2ce85990b36328c65284b91941019e15983ff1b6a17dc2f0806700a636d42ce859931a236cc6cc852f08ca11e465240679b6a17dc2f0803100a616742cc8067108636cc6cc888908ca15cc23c8dad0a5e3292159c3ff1b6a00c49f98da4842b0ffc1ec8a571b52108468e4053856634d40298da1078a195410a43c59b6a29446c585f7078a0ffc2f08d9894a3368430283c500a64bb420d840f07fe364c302962f0b3a166c52883d907b601346914a518c0a213442d98db2c0635aa261c0251add0f161e28d8b0566130c4f38d348eff1dfc34349e788b222f60128d748987130c6cc45758b32165c22e85749147009469f456d86523562261cda10caa014c10acaa50d09014e6da82b31aea014c6d084c30caa02142b698ab001653340079433042a1814b178b7d114641cc2cd8597152a03e468f456d8c0a58bc2ce85970136124424a930513ce15b210acda1010a1954302962f042a22f404d8491092a4c142b6c67d0ada147a45ec8bd299e34a41948d2a8987014c6da82b31b42130c02983c59b6a35d4c558a510789130e302962f0b3a16642cb809b0922103c24a93051bc2279c66d867d273e2f4c739988b098624ac6688ce119bd294645e94cf31be094c69d48079e3a026a029c0531b411d9e22c98d325ea58c2029cc851afa014c6d8825f1ae9014e1598d750ece) (ReplayFast.packedGroup 6 0x21469a85990b36165c1078cb719f6119422195a51b65083e6d081bf08f211ec21980290ee213ec09d80851a6a1b440e787950b2e5344c8d87a70e1a36cc2328b11188a5e0c66241bf80521dc427d83f5027634d4042859d0b2e06fc1bd820f194e119401494d132361af4c88420f82760fd401484fb0ee20dec6d081bf259e10cc368859d039e1e54a68991b0a361af4add81ef041e0a2c15e8bc317d65e0c563437b9b4206fc21e8e9f096616d42d9837b1c8e486c28b44b38052021469a859d0b2e329c232815382a636ca22dc6552fa90dee0148da11d3e4b3c21e837b010a34d4368879b0b3a07540e787950b6a16cc2bd857903ce0fe46778db308ca32845bd8c5b19520e1e1c39740886700a43b884fb08664b840dfcda1010a34d42ce85990b36335433e8ccf194615ec1da81bf18f910ce014877109f6368404283b30b32166c23c952d08b611742198607076a339222ec59b0b2e32dc1da8ce688670ffc3b884792a5a14d4221853708f613ec2da85b30af2124c59889d702ca53bc219445b8052368427d84b300521dc46d084792a5a021469a859b0b2e123c2488cb7077e13521facda1010a34d4014859b0b2e4aacb2583f508ba116c3b887d1228a002c25984c308f2123ca968cb709ab11946d944c39d3e113c9679478896700a43b8859d0b3612cc9708c7c896700a43b885990b36165c23c952d190e1844644445b9b4200a4955964b07ea16642cd84b30986559426c845b190d130e01492ab2c96117426144b380523684955964b07ea11748a2800b0d8613549c1871309e612cc1fa80291b424aacb25845d228a002c26a84f3206a65bc26f850b8b3a165c65344f380524aac3618da12c960fd422e84d52fe64e0a26fc0851a6a11942318db889ab16642cd85972aca136423c848f09bd1176014859d0b32166c2cb84fb09ea55949708cfb19aa123c64343f58052592c9558da1010a0ecc69a83f509aa13d4400845c89ab1354014808507663684b2586c325564514004800b007213cc384850b0dee1d443e290591fce11ec227450b8052180c2fe8dbb080e3492279c3ff0d86562413d9485023d13560148085076636841fa83ff1a6a119426a44dfaa5a33ea26cc59d0b32166c9708cd489ab00a4b2592ab08ba13d4261c4c300164512261c6c325564e0c3898169098611e428f44c3892e12ce22780751fcd11762ce85992aca181c652845b88f254b21fac3ff0d864aac27d8771228a00e41ec811f25c20fd21ecc95f2b1239c474343c58e5a257c3fd89d31259049669a8085006210041e240af9b3202bc6d9408587b2362c0928d351b4200a430483ff078e13dc268959106de352c68f8dad1b6215d42028d99010a364a226c5990b2e3424c868d0687bf029c54d43d9805204941ff8d8b07b20f7c30483c7299e35447b2959109ee002c007844d0e621cb439386e31fce19742f395650c36086c5d882b8889b04941ff8d8b1eca003c00580290c120f1c27b8d51299e0f641ef859b0b2e18ecc9486190c3611447f099492aca44845d882b910462fd21efc6090caa0f1cc9095af13c10f660148d8b0c1204941ff836f1a6a2264a6783c709a20f641ef857508ba228a1efcd471b020c8c6ac43d99ac235341918d86879f17f432a80532b261cb446943c98c3660ca152c7a512d502be2ce850b2586228443087e90f42073c0ee87950bea0a94057852525d10efe3c0874a837f16742cd8495091e2e2c65180a7151904966c58da1024a00a42ce85990b36165c30483bf079215241ec83df079e323c63f8c89139e641c0c5891d120206fc1f7913c879f1524b488029081e0f3a1efc3bf2d2216742cc859b040606fc0c583df081e123ca02956d19a90f7e01486090b32166c64383c71aa2607c43643d9877e1524b4880290b32166c04283d9040606fc996818b091e321c6a8851a87b30efc04285492d2200a41e7c609079e146cc458f6c879f15242cc859b0b2e644c67d43c9824a36841df80290c1236b427b889915ee103c005800f079e0f249f383d9091e15ec22643d9824a57bc79443c98b32166c2cb83c92e6a161c01e851b19f50f26014859d0b32166c1ec86ef2bb21afc7f095eb09660f221ecc59d0b32166cc8d83d90792162a1ecc029031665045e943cf80522bdc00684f7324e160478f43bf8052182469a962f077e103c20d83cf09a213c41ec8d151a363474c63810e87b3352c6c9806780ce213c5908da4879f352c1e783231b090f3e9c98d5e8793123c66a43bf8052182444c83c70796354400783bf1a9606746d643bf80522264304859d0b32166c2cb8b6d16ea2dc45b9870f07de0214774420f808a13ec2da920882a7180cad34125824a054c01d8d1882a704940148d6f04a64fa46ab412590be00a2087c3d900ce348a00cc6bb024a0062029c65513c21eaa028c401006b1f6cb37402f8ca6270a014c02f1a6a00d46d080291b6a054c6a58a511a3e1834c6f40359b4200a475b805109a200d468f40519b4201440878107137e00a402183c9002e0f3c75f8259092212542e680b7035e19f42278544806b054c6d080510052014c6da859d0b32166c6d98d750d4e083c6d286b7006a46346c9420f89e6167c2488cd282a73684014884b1b6100d60148da100a636d42078085041e61e42688d991b5a00d46d940678b3a)) (q (ReplayFast.packedGroup 6 0x165c01a80a3191e021469a8cbd08c6014c03c804c814716642cb80e7006a2e8c2ce8cdb1b4234d424883df1979014e6d085990b2e167401a8cdb08f2166c67d802907fe36b4276991b089a014c0574079806a039c01485990b2e32f4b1f8124809b02bc01ac03500ea34d46a5819b1b0900d603c80e71b42021469a80290f4216742cd859717022e745c6895d08ca00d45188491174e2ae45ba83b5172613b440c8b61115e2ea4375991b28ee189c23c8a7a806b34d4042859701ce2e04232859d171a256c2cd8b9d00f201d46d0803107660e8c01480f10146127c0a983ff077e0f8c2978d4f1b563654c808123006a01346dd84211a4901e603c827f0b3a165c0d08ca70b2e01e413f81a11986039c5c0802902ae06fc656885d0a7e581c0c69343031d06fe2cb80e716222e0414a8075027e34fa0abc59700f209fc0d08da101ce2c445c080750052110c23c8869031e54d40ab99051959055e2cd8597196e276c014885d0dda055c0f48eac834300a4092886909bd01e60738da1010a00a42cd859703aa06fc24881a117022e745ba895d0666049426f83b5088611ec1e786031726083cbea8dc300f1068603a8d35034207bc0128d77033a34fa0f7c0851a6a118c6c341bf81ce01d40428d350b3a165c5c68ca7163206fc231813f1a9907560ea81ee84af00ec7e441ef81ce368469a8597093e06c404d84df031e2e020eac0e71a6a02142cb8465004a2e040ea819d1aed075601280751a7d068603a8d35033606846a641bf80ea02141d9859d0b2e117c2808cd083632ecc5ee418f80ea34d46a7819d1b71039e03a81c50052039c3c08603010a34d42cc8597031e32f422c95931b31063e01480e70afe232a073c0750b2e02bc2bf80e7195a2c440a18d4a81cf021426a8d34815f021469a85990b2e135465e40759b42021469a80290b3a165c03a80e706f602bc22c8465024a36743e886030f0235e42ca8b271b02063c24b8c6504ae0da46b3418f86f6039c03a80af024a00a469a808508b211946ce87812bde16541958da1031e0a2c248874a831f005c301958517a60fbc34140af8052063c360837b27060cac07380751b4216742cb8ca7036202bca0881e903d606fc2468513248106fe36093830f625dd2057c0e70b2e0cac03a81b1285231741bd8cad027600a4368879b03aa073c3ca8cc7070e00a40c786c106f662840d880e70b2e16746539383065601d46d0942f0f5e02bc0f7848c815f00a40c786c106f64e0c073859d0b2e329c4ed832b031606c403a8085076634d428a83ef07e20f8cb8c8ddf124631d4a7785fd015e3ef20d8c0e70b2e16746538029031e1b041bd93831b4206fc2ca81ef03620f6428a8e0e87b300a40c786c106f64e0c073859d0b2e329c19581bf0b2a6284663854900ea06c428a81691a1a12349558c1b3206330c62e8c8b1d8261845ee41ef83de1204c4586f2837f0cac1bd807531f5063e1bd832b01ce01d409d8d350052165c54a8cad07b20fd43c087770a8e07a42cb89db0b3a329c28d83f107c6063c63a8045037d0fd609d807501ce0cac2cb837b195a0f644ed859d194e2a5469a80292bd6165435f87570d0662841f783e30bce31d430181be87b3511c2cb8c5d00521b443cd81d5039e1e54b038e31198e0e1e1c38b8086f70cac07380750052166c2cb84fb09ea049429f85410f5a07a49b28cb68657039c03a80290b32165c19584fb024a32f2195c32b0b32165c073859d19b601d46d0849102a632f2195c5990b2e039c6758085191e07661da8cbc837f02bc6af40e7805225b40734125810a34d422c84631b35039e03a8da10b3a1664073848f092a054c65281250b3a16643088ca482a7021469a802908b211942318d9d077e366a073c075010a34d44b1859901ce31cc30880e70b32054c63940e79b4204ec073861102a701d4092c0810656602a073c0250b3a16640e781d903ba3294587849311ae2a0a03ac0e7037e04940148075280a0202073c12502a6137c2ce8597194e04940a984df1b4211e40738a950b2e539462240e79b4211e423d812502a6137c54a813b010a0ecc014859706f64e4429d80e713b60f6438389c32a7200e465a893c87b3165c66280290da2073c3ca978316210dee6d08479024a054c26f8a95027600a43688599039e1e542cb85193236146c3d681e90a863424bc18b2c837f04940a984df0276368401485990b2e13d40df837b07b211e428c851b0f5a07a42a18cbc87b33684092815309be00a427a813b037e142c1bdc59d0b320dec23c8ca5054b24ec3d382a486f714647d1851a837f36842ce859b152a328c247849318e22a042cd8025039e07640ee88d71619054e092802902a613d40148da10caa083c3018085076616642cd85972faa21a464287751dee005c23d85a3037e1cec67d41bfb026055a0a9c0291b4219541078603024a054c3609383272214ec29e80170b4611ecbd497fd00164f9c7a141538052368432a820f024a06fc0a982bd924221a2107c6030ef61a020a9c0851b4200a409281bf08f6054c14586550c06083c3ba80170b450a2e2cd859708ba3222107c45b005106fe32a86031dee1a020a9c6550052180cbea80170f8e1dd40e387b4824b368401484fb037e11ec23c820f091e054c0148da10b661acc6c9812507b236c2107c1bf0052) (q (ReplayFast.packedGroup 6 0x83e1248b6b042a1c5c0128b83155e18bc3218071041d09265578b8326aa2e041248a2d02460852124c21517062abc38b8025051617045c096d71122230c124878e85172abc10a88b5112a5b5c2e08b80842b2e1410a88d514590856151828b17061f0c10a8b848547601c5c2428ba6aa2e02124cb8506c2520c3914215869e0d8c5578b5d00d65b1a078cc13283d02be20a8642802302bc38b80f10022026c3218631042a127c44087cf04120e7c30e8c850f0e206c11089f506ca1bc419c8fce842b03c400887170136190c3189520815f03c4008809b0e2e190c33286310f7e0bac9f38215015e083a10ac01127ce1c5c078809b0c86199431882eb042a01ac0378f3d13e207d405386ad116a1fcc07f80d101b22c0435094691e02514c16a4215802203c404d87170c8618c410a40af81e201ac0378f3d13e24c3456c40118e2e03c4124832d0c8602bc0084249a8621d0210ac2eb041f00ec71b4131810207fc09841ef89a23f5c07a41ed874200920eec7a90f6246ca0edd91b0d825c5a0ecc59329f9075627f86c51bc503be02c80ee839f1eb43838e2c80c308841ff8249023e0a6c3128061263e5b3cc8f89a705a905b672d8ea7064205b20dfc2bf133506863da87530cb9067636c8b4c832719fc7c7418f8a92262c3b18dd5033a3fba0c6c025222d055e7e08fd282a7403c4a44125813627d4c2a898282470bac3e0806b06c22514a2d411da00e236c129823d08c2387a087c253048e3d5a086c27f070a4cc47b440e783ce5d52072c2c103da23ca057c7750ef63ad2051cf5b1f2e0a8c7dd40018002120a042c0010ec101e6000880480eb000440a40679f123e3422b8f9680b7085c9b94053a7f60392028c2cb1e5501367f18556806b12040f840299f8a3c8c4728fe8800b1f0450581fb02b60d6437f882b112216b42a48005149a4f9c199813d02e65cac3fc86d1105a2c7cb7a970e800b16b42a4832f0a9e29140ed88bf1475000e2fe8f38800300140298db300a236b46d08001009a00a4001803509a213ec2768d4b00b600cc23c811d1b3100d60148da1000201340018067006a016e000804d1b42105430c8e810f3d00d603380511b5a00a4026872d00b6270c3bb872700a636cc6d08035000218642fe859908f2366400b84570ea6181c6608593078606ec5e2406780a236b4014804d0e5a016c4e1877700a636cc6d080010b3a166493d80750a6216d422b92cd0902329202dcda100a236b4000804d082a00a4b46847f00b6125c3cf98270b6a1b042768bed3049014e0288dad009a401401440518002368445e803508aa11846cc87f71b650136028804d1b62096c6af40519a3e00046d08035006e043476340018002364a002c0291b161824002404d806a00a400cc0412aed001600080351b2636846c5840f25b5000e2fe86192bad00060028da51b4200a4360800300a200641e8811f00ce013403c80530a92577403a80011b65014e028806709ca000c00c83d1023e043c424883f010a17bc1de80531a9502160018db080f3014403384e5000600641e8811f021e212441f84d1077a17bc6d8404d8052013401a405180a200d401b800500523694ac08d4a80a3019c0018005006a36946d08db108022d44028884d09a2138442d80750002636c6d984451ad5013601f9580800700641e880290006013436080791b4600bc01d842480f300a402686c100f20214017c01711fe00bc2ea86172b86083c958402f91fe17f4ae6802f0bcd02160018db280f3000c6d9804d006a00a404280791182063434397a3005216742cc85970922125433e8cdb163212e4a17819280f300d4014859d0b32165c04d80c11242125433e8cdb163212e40c9404d8006006400280351b12367c6d5804d1a3a295c426885b00f202146cb98db056235a2042c03500520af4ade4079800a013468e8d73048e0f246b1404d800a367c01485fd006a4e5c49b8d5d1ac608f46b94003807618a400c8da100f2362c2688da1000600142f9808508c201341db883f1092085442e848f056502162688003000a00a404284e5077a20fc4248a571a3a13b46904085805213ec27a8da680f3019c68f8003000217cc52b8849107e222c23080051b4a01d601a8dad099a3662033c0191b15013601a80a10f4216740e781dd0f2a165c63a8c6d004a124c63b8a7328921ac2001c0191b16100c68f40018b3a166c2f984570872000c96183db107e000200cc0290c12001401a929709e23692002c0350052128400295950c1236846d6885f25b6352cb1783ff09ae019c68f40059b1600d4014800509b6134c6d08d4b16fe36b2002c005107e212402640058b32166c03a98bd003212c425780050b7e0ef41ff8403006a36846a58d1f1af600fc97289b9042d01d643787d5009b295c1f08b51006a368468f8d651b6210847ac40359a6a02146d08075015e364c01a8d4b09b662f4028886f0fba36c43ea884314ae0f8445c8d1f1aca36cc21083c8806b00a46d0804d00f200d42da80a31b4902be0148da1009a01e401a85b5014636940148da1006a013423c8079087a16cc2da8e9f03ce0fe44998e07077e0ffc03a80851a6a352c6d98465317d028e2978e471c0101e6a7e803480a713846d6404d9b3234d44f38084806b02142cc8597006a028c64781d90b32165c01a8ceb0b32) (ReplayFast.packedGroup 6 0xa545e581a3283e099c41c949b180d02d614a8bc70d5e301203ece8f20ed013ec29958d1b89009e01382791f561d02013d8070f9a4acc001873102a23d7cc54899930a5000e3e6803b004e000c13c8213009e068c47b8f37256a3eac4de839d03c207941028a3727f6545c33089c900fa179c4f5865e80fb09e495a81a30e0a108c32f404f91ee009c027869d000609e495a8f370f9a4acc01d9355073a4d2c0f2848b093e026c03e82bf31da10a203ec00304f24ad401d8076809f000c13c80270472002411a93fb1076013c3e692b3256a00ec9aa934b093e567c15f8077844210a2027cc13013662ac24f8c850e75000e46a8017004e00ec3e68025019e18e431b804f00061ec434c890103461a8404d92b300ee1cc449286c31ef602042ef810f00fa092c11088df1e1501de00181a311aa005c0678639004e240404d91bf0f9a4acc350804f2e02009401d80b506c64df403b94a91fda0474749407782d601da05ac0cf000618e4aef40778f9a4acc04d803b084a0884c7682be8007033c31b80170f9a02d40018076816b013c067802511aa009c01d87cd2592121479981e51fda0e7c267930911be3a4a03bc04f019e18dc31c88d5002e009c3e6807706c61cac4e2883b024a06843aa8a372b56002cc61937b057101de013804f019e626431c9701004a005c01d87cd26c20e7c0f2848b1fda0eac39c883b26fa52dc484823f0b42110c46f80770b220752027c0cf0c6e18e4013970111aa005c01d87cd083602d49b0839f0436079404d94b701f22d3c001804f047e01f446f938521aa00a42848bd702da121a001c7271fce000a07cc0b50076033c10d94b711aa026c3e69361083618e40139701004a005c3d88699120211ec35095df0e7a1b0c2ca8f7b0102177c1258918816b033c20d8639004e5c0401288d5002e00ec3e683630e620acc07c890108f65fb479b92b3023a1e4405a97f5172104769c288df172204d207cc0cf05661cc439583630836105431b8639004e5c0446a801700761f344e288e30ea63fec9be92b30b220254851938517561f9c014848705be03f2067c8d5328a082424f994503ca005c013803b019e26c414086011fba18fa067c8d5004e00ec1b1883b26fa0ea4bf88601044211ca05ac11d0169009e3e6934b26aa033c1b181cd0076009c834827881e300ec1e9402781e200ec01383d281e3033c3e6836331520054ab892b313321cc40138dae819f009c01d87cd27be1cec24d8280809f1f3400b83ab0e72577c9be83dd04e62422013c1cd01e200ec3e682b126f600340278e2127fa55c40138bab00fb195c122825d1c3d009e710937b0016237c31b8639044201f401389151ca61cac012883d12a5009e9c288df004e02e46de40279c424dec01388df0422021c70c8245019e02e46ea40cf87fe0a545f287270e620d444ab8e231fce0b0c1358e54810f0c541938e3c80fb38849bd800b270a18dc31c8211048e097403e80cf1bea27144e18f7321520c5485c407d84ba091c710937b004e4e1446f822107fe0a5403e85f302421cc404381871d6203e47bc4121852a3b6c8588f0701f1021e2f98247052a021c40490d71dce03e607c8f52810f0a545d2884710821fa497e832d0f6e576c17587652be23b7203ec2470eda0092027c2b126f6009c006800b00121f340a892b3270a237c0e68639044208441ff80f100761c5c3079469057a4ff4b4e89272ae21ec43d788f30d6a0e643988bab0d9e063c26884bb097e01f422982cb047a013c12390ca809f1bd47098e6d1cfa39bc71f8dc9041a184c02785f10c96048404387de859717cc1de883f05960cbc706820d06b20c5474683471d050d661068e431c820d1e32583a4865f17cc1de88470fd20a54123832d22920bacaf88ee0865b42b418a90d685973fbc45d87651f75063e01d8f7b1fde08f40c782cb2776091c6f242cb855222ec5328a2f14de1d8cc00418f9ef63fbc01d82eb15e20aa462688bb18ce2e54035818f30010af6158815128d24dec00498a9156624d41d542b18442073401d827905620af4855905c857b088401d860b297221cca348009126a2acc47042b1844200ec822423d8ab63dda0e6c0f100761f340e692b3300e0d8c15882bd2a120b2c4cc965731520afca1f82050e2a289c083904b004a3d94749410f821e375c11e8dd88597601c15e8731056200ec16597f1132227ac73a432b98861562172c143028a2ab215ec2b100760b2cb8642b1839a03c4c0382b104f21f3446a82e504421f3415d82bd2df60092172d8eb05ca0af430589eb0bd10ac6c0382210f9a4acc01d89b10e561cc49bd938511be18044f490dd0f6a002400696092d3a0ac4982988b0d92305c04482e119023734baf42b180760ea424c8472839b00ec14a87cd039a4f7c158943d0502395c12f81511d2107360e682cb8f9a0af69aa839d040a12720e6c36300760a540e681510e625fc49be8991264627aca1e8dfc839b09e47d5970c81e300ec15e80f1039a50c4b8683c92fe1073607882bd00761f341cc8c850c3a0884b8689912fe103c60e6980706c603c215ec7cd1f360acc9ef873b09350ace1b180f1039b235404d40f1a8ea068c4be93a304f208d483580f103990ac69ef873b09390a8e36a83fd0c420d1a145d26d0eca49ba124c15d2e3d08563bb877d0f69))))) (q (q (q (ReplayFast.packedGroup 6 0x1144de424b807e011411242458f9a26ea11ec6e306a108d64b48641089240b2112cc8d1691018e11a8039008a5aa4031823d11ee190a031c005007e018c11241edabea07b211ec235300e06660cc8036846b00140238c85044b0114002803f057d0876afb92ab2701068623d81a084273efc34c869d12490836398864283ff070c24f41098212083a0f5c8cf004907a607b94ce83bf00143de835b03d2077c0bb81eb06c6292c36c8635169907ae1ff943d0f7a05dc0f596fd044a2924b6a863304ca22420f5c3ff287a1ef4b628a4283bf0ffc0ef41e987fe077c1ad80050f7a05dc51c835b07fe50f4b9e417782ee552a056d463015907565ff89a11809070e030990e81bb1ea4bf44061840a07540ef949b0076070c06e9355073a235496f8061055a1ea4a0f8497017e4dec060803b31d60d942e682792d7e0cd43e9837316c901860ef81d5038600ec05f937b014201820efc1d526ba08140ea930b26aa4c5a0eac205328a190c3a041cda5660bb495241c98e4a45820dcc3111bb506ceb5f94010915067e012914e831f00148a74119a7ce1bcc5ea40f98e96304c01d8f1d1102570cc9690170d0e18144c7992112e61e1c77486890b6e276408c80f91ef9063605380a9066505f61728b0282db518cbbe414f8de6405204fc31b06323fba01bc037000a445a01bd90f0e76005c0a78e59013e471cb17849f093646e433c91d3031a5d6422b8461006e47048e7847d01261f8c47481b303720a647d891af138e1a2c4668ed5061a45d20a7c17d033e05b488b8025033e05f4020814f2372115c0c7417d80ca107a0a7c14f02fa4742031c063100d067e88b925b238e053c8e88fc3029e47440cf91d323720724031911713d2091c85941c9829e47440cf91d31e1a445c97786770049067e0a791d1033e3f0c8e3419fa22e199410e418fa382024c0ef417d801e471a0b6d39723a504e64758114826b448c88f8457225904962bb82a4824342ecbbc400f801e1cec007841b1dd6127a017d3050a39003e20d8643083617fc007873110360014a0c400f801e106ca67884b057d003e20d800f02722742007c135083617fc1e5800f024a23fc1e3802f0c86558c48486552f1210da017c121083617fc40d8135078e00bc7f783cb001e049447f800d299e61acc909929086e558438482fd32bd04d620d85ff0796003c09288ff0012533c42586192b0618ec2f3870713ea238c3e5816d0d0d048620d85ff0796003c09288ff078e00bc00494cf1036212c090986b13a264843439929026a560c383956102db323424f4135801a10dcab087091e110486090841b299e04d481241398836190c20d85ff0796003c09288ff0016533c42587c50e5627144fa88e313da1d443a798550c323bfc7fd95c68243106c2ff83c7005e206c090813513a20ca418b91d4826b106c2ff83cb001e049447f83c7005e002ca67884b000a24ac30d8fff191a571c757849e824b106c2ff83cb001e175c2ee84b5110218547a741218652106c2ff83c7005e459208ed1530ffe009208cc09504f207fc75140f9ad7e402a07bc06328ea103c956897b08364d5407b849b1cfe3434075931f04f103deb6880638cf2026c46a809b040a32142078c1300c631e41e080f704420ad406081071382140c4fe8dae81ef067ca63406380c6643c07b40df93a624cc2144063823203e407b8c1300764d5430e8c85081e58cc76f902b09ee0f042758591325a570cac997fd139a2f4c11080df03d2018c16e895882335b4407b40f9a48a03dcb948c850182088464640f7a6aa026c3a583bf01ee2a945e7877f024a1c24383810f27ce03e2087c3d510aa086a07cc09b0d0a1954bb1874b0ef225f43bf849b002e133c73f963316a610640f58fa5078204e207bc7370e95010e02180cb018e23bcb3e40f18ec647c2068c1fd116d033e3538154805f00bc3728880816b08043f640ad81023fba002c003019e0a5405682eb141602b40678ff506ba4d5414a82eb148e18c43df81a303f6001451c80b5149a4f9c3e48333027a56fc52187130f6a49043a88a452cf228ea05ac0cf26aa0a5405682eb148e3fd41ae80b4819f00ec10d803b040a4d5405681a3052a0d3ca4d80cf283e038408c94890c1e0d94a6f89a70122026447c80a1067608bc73481f1066605ec0688c010c6236bc9e8948e81a30a540688ad315aa15a41c68ee50351034606881c9181103463188b4d0da236ba067c0ad2d92526c1a79355052a0b845dc8bbd177e02d6318819c815b000c14a8c0526aa02b45e380b5296e49146038333052a2ffc0fb87c1086a2b4205ac0ad00060d92056d35500060a540568c0506ba033c0a880d1016a03c2068c0cf02a2000c14a8c0506ba52dc922803b180e0ccc1c68e50819f000c14a80ad180a0d749aa8279016a52dc922803b180e0ccc1c690fe816b0a545ff83351ea2325c6039769066502b614a80ad06662f2c59e93e7052a301c0018c050db2009414a8ad1069e4f9c6038c050702585cb7f40ad852a2b4414a80ad1492000c7fa836100d63fd414a93552e5a2ffa056c2952dfe0a545e58ad1000630141b087c1016a028414a8ad103e616c4448888f0ffa4c9405640b5852a033c5dd8ad1000630143e081f3179605f41c8803b040a044c06880e301ee2fa42d880b517ee22344328672819f) (ReplayFast.packedGroup 6 0x161c6038c050dae04645e387130c3e1bcc92a411983f2050c9dc40ef97a201fc46394fd0b76042452484990232035c5dd80ef04d63fea08cc5bb0212292403681f900fe1f3c4368bef17be0ed40028329020218a43f787fd10a210241e894e5178e5274142834f29623012077c5bb02122924036807f17be231c3e7886d17de080c2d28d0d25c20f445e38fcb10ae200c1a9949c815b01c40358bd12816292203fc07f180e0ccc0778119024a0d8c60286d9101e2fec83986f3015904965e38125004e3012092c0ef00fe301c199978d101e2fbc0928bfa82331cec077cbff01de2fbc199807f180e04f4be28c05327a0d6c0738fb1132a086a077c33300fe301c44188910ffa21dc811856f30222f1a03fc33300fe020409e80051f2101fea4d807e81cf0d8c013407f86b61f24073833300fe0dfc5e5875101de046438981d4823329241ad80e717fe1f24199807f06fe2f2c3a880ef180a04f40f9894717f615442f1809102c503be38386e91f3a62440ee87b480ff29245ff813d00fe2fec4d687e51ed6202c38395630ffa0d8c1c98bc680ff01fc25c92e103a9039ebc48333027a02040778bc706a605b43e380e728160182077cbef0f8e0ccc389812106fe2f2c39d875106c61ed4602881d0db615e4056815325c1039e19980cd800a292406580911d65030639d8bfe816f4f9c6034091831a02945ef408d86260ad418f82bc8107548c158405f8402062c36580350381013600283f6807f38e413082551c0900d60268017035e00fc02f8035018241fc4668027234100d60dd94fd006a017c0da803b009a005c01f849b093e020c2148f63068a4822041c04d093e126c02f803f010600d40da81af0076005c207808d06ca23340f8894d01da05245368e290b964a82046c08306ca06bc0da81a710be00d419c80b6810700d40da81af0076020c0488429011a217c3818709034e16e405bc55700760c2a048c04d037603ba046c03b006a020c214885f0f9a1cd2041c05f009a005c0d781b5007e0d140f380cd241255fc240993b07fa039c3e6873527ce650201ac05f009a005c0d781b5007e023439580832a721a2c20a8035102d020e04687330e62013442585570376020c27f83eb17aa1ae46df931d2d822162041c08d0e62155c01f8082811b0d9401f805f002e01344d493e7037653f42ab81af036a23349f181f10106524c4fc4083a28a2f5202fc083036a017c02680b7012602340dd8f1b0c86583c5a74083836a277c02f867b0176001405b85570122024c009803b009a005c0dd803f2ab21cc408c93a30c7218dc5a59009070a15ac5fe8c0317c61534851405f816e06d44ef801b009a005c0dd81650106556424d8ec104262c241f1990b00bd020e0da808d002600fc1b2808304f105960dd804d016e53f424f4119816e03beaac849e809b005c01f81b503760464a49816511f6244402680ef1c3a2794ca18336867f49ac83b832523dd0cde8a78a9f2d422a820b2c0ef036a06bc00b81f132860d9419d833f02ca0cdc790855717a903be0da81af00764fa407781f132860d9419d97f081df04649f481b5007606eca498017007e24444a688fb01de4a6a08cd943007e45140da9209009a04621acc49b2fe6127a1a3d527065f4eb42d6432d9b8a25c4c29432980da1d743fa840c86431d64331415389da054a10fc009043d0c5e3c69374861318049d44021804212f217ec5e518f5042624a8108842308443a642ed96d226f2172c21116890b762fe865885973924c2b42c3807e29d215ec30906423d7215acfef234e0c1c18942b3831a292c0558a34856333345f042a58b8204220d2c5652f91059e3de979682c7224444787fd264a05cc0e881a4827326641258964822b038c01d83e3284e509421294150229042e01d80e3284a058c0b38138805f00bc58b8b1302162b143368687004a0e2c896429d871e07dc2b4866d13961e64800410b805e2c5c14e820f26aa2c44085990f11aa0d3cbb48b14853b042c05ec0c1248a00ec05e829c8217042c9aa8b11142a2c4ca3480c915b5042e57a802f162e4d5458885af041e2854589802532862c5431886d90e35021636887bb0c52042c04242819fbe046a085c6fb0e6904263e7806127bd01fe3838946805f52dc1a787c9162600949f3949b26aa0e7410798a71622078c8a7849b093e00bc58a86312de22c34bed9328805f4f9ca4d807f26aa00ba03fc20f142a01fc57a8b130dd22c2c040810b1f760e24562946915b64d54a458b1080ff4d5403f402fa7ce24a4140802f099e52da03fd3e716262c443e1820f00fe1ba43558b0a80ff24a4140820f054a0ffc03f8ac507060422152d3551622083c1ff892911da0a9403f8ac507061cfc1ff807f158a2c4c2a4902b288a2852152c92926aa0a063e28e7b06ed073e0cf81cf299e2cfa0e7c025083a00dc8b082631c6500be9aa819f01ee067c9f8860525b60f2c00482811aa2073c3d387a90ef6570cc90849f086e00bc1fd41cf833e003c30283c707960024140849f092e038c15286e92212073c70742a5804a42d48b042999e32083a140c6051036533c012985284d711e424b8e9f087a16d42d990c084cb018401b40f9ac6603e212ec49d229d092e022803f057e092c0238c848497011401f82bf0072097412580450bf6264411f425d8072)) (q (ReplayFast.packedGroup 6 0x53f4026878b02d600ec39593850f9a005c0b9849f093618dc20a81171e6e04fc178809505fa1d4c48089c4827f080409f41179fce11ec08b4173b00e53f40b5863900c2127a0b8c0350b8905ae9c2843f1c3a601c0958363328617140b0c02702bb013415f4147801e063cc03804d04421f349a599430087010c15f413f82960ee209bc8f102d504960768b4e82431b8407288e2822b04542fe873127523d7a085c5fd0e624ea4106993307d218f430b9767002e042c9e88ecf05ba49044bf81610a01045610687310bfa08849c2957706ca00349d4863d2ece64cc3d993d11d9e0fa430b924124f9042e08587311d9e1cc42c493d0821717f4398863d04021cc430d827b06ca055ca49962b2aa608c401a8ecc82131a4c455942c81f74f9c2c640e3a59e034624d8124817b4b1c8a3407ba7f608ea03cc07b26aa0aa4ca1806d017a01e40688b8f02ba623c44887fd115903469aa99430552069c03d8079027a01b4154988f1122224c3fe87f10356075c035817080f3020403c82a8817b650c040807b26aa0aa405e8079972604f403c40bd80f64d541549943034e1f3403687c3017a000c035955d02ee2dbc06880fd134a2e2498c87eb10ca5a041e89039311503463e680e301ae0b8c34a806b01a218a4a5640e386c60ec45af40cd8a9254ba05ec07b32860204154803b00da000c03580791c56066c146407bb28602f454880811e2601ec7dd40bd817a1d44ca18a2f0f9a02047898fbb07122904a3480fd000655740c0836314ca48ecc4940bdb28629bc51780811e26601204dc13d173101ee1c68a2e80f3000c07d406d821201e4036807b151e33d41ae8b23017a373404d806b0e9e01349ab82830a9230346784079821233d41ae80e300da2e54676817f00f62a3c0fa8b231b9a026c035804d06ca0334090837f18ce57dca34952f02a603f41ca80d700f205749708ce8821301b403d8a8f00062c8c6e6808101f701ac77c40e399da01b45ca8cf7071a038c67887bd1b9a26b2071c06d03b1033603f806d172a01ec54780a5052a02046e6813e817b01b453186f3010237347f7406d819a08049f38cf7017a320403d8a8f0f7a4914ca18b23069e33d4036883128ba557cb9e8ce9014204ec62692e1279a1bcc9798902817b2c8c05e80cdb10633c205ec0bd19a64914ca18cf527ce33dc1a7807b151e07e466b88930fe222443fe820101b201ac17980fb027602840e293cd0a9240fc63340bd816e01ec54781f927ce4acc922994319ee1e9c1a78cf514c615943eb974f130e2d34626838119d205a463383e30a42325c09b82ce81171ef42b2808a80f7038c05e807f019a030401d807b02120a0203dc29501c60334060803b016e2c8c0448cf103f64f9c1408cf71e9a12443de856527d6334c8b4888d0d2e036c2c5882700f60b1c63382672b9d038eaae80cd0b822e5405b8cf10ace2c8c0f980cd0112005c01b810b19d2038c669869701b616ac446886508ee0f44a728c4d1b9a5d0a085cb23172a07cc044815d021633d41b18dcd189a05cca7984b682172c8c0ae8b95016e33c42b38dcd0bb1038e248810b02290336aae82648073038c103825913aa00e4c21409b810237347d8404da6aa060c026809b019901360c1804d190a051c24f861d103639aa026c1830099051e6ff943081ef051c71a40cd819a03dc0c7414f8ebe053a0d3c9770f46479a0c1c0c100c106060408f131f610596314842a816f060405b803b02c9060605b802f00d6235453f40b7805e00ec05b8025229e51f40848a7f168601ac247816d8c8638da05bccaf28fa32b46588025005e048c0fd982b016e29fa0b2c7cd004a4acc2e380811bb5016641d823300b206ca0b1c0c10135057e06c869301a1055e10080b5006a4dda0a4c0051bb6389c18a83111c7652e46f8413f81963aca092d14f02ae0092087c32f0e4103e630c9836819b133c060d90f29361a1c64280f7293603e40608c8501ee0884bee40c1a936400a05bc695011102468098009190501fe05b8ad100fe04fc268819701020494066407f95a201fc0a480b7032e0494524809100fe0d3c5f78bdf15a200140608197019607cc2d385671e763d1c2d5810f112613ec3f88f251bed049603f8ad1024a05261af8c04824b3ee403fc07f016e065c1528a490122032c0028efc80ff2ffc05b8bdf0ace01fc5fb8ad102ba04f4b7340b7816e03bc60240b7866602dc5ff88c706662fec05b8bff0b0e301c3e787b900fe2fdc56886fd0306232443d82492dc102de05b87c115a201fc5fb8bdf0b0a22444618182823307ec9f5932713ed02b60af8df680ff2b4403f8a4901de30140568bff03f60014b6b88930fe20d8403580e1a9b2516a03fc0ad17fe01fc0708bd100c258d40ef8c0681c303bc05681d5007603bc60280ad17fe01fc00b81692dae2234432812502322fa43398bbb01c208b4487411989220462092c03b0c1e2eec339878317d1046641083e30d9a5c62077c03b01ce086a056c07f0f9e21b407785bb0f26231c5f48bdf17f610c408c87070c3e04940a4873503b652e495a8417015a06020a4c07f0f9e21b45f78587180e046436e80ef118e1e4c383861f17f62f7c5f484310b76105421081db015a3a32092c5bb29ca1054c3b411980fe03bc4638bfb0f9e2f7c3c98be90862502c524886d17de) (q (ReplayFast.packedGroup 6 0x6074163810b308209e2085d3e70562005c026952f1a66085419c97c681bb003c0ff8025017e487c08e84072629005e00b838727ce0ac4b1587c9009a0064bed967d056e03740b5401782164f9c15887c9269e078c00b438faf7208ba1c5c11f085208be05f800e802f0454bed836528ee102c373851f1266005a085c38727ce0ac4b158713222205a411787c9021609cc1668311248227bc28e4387a7ce032a007c00f07ed04860079368802f005c0904043801e010a1c1c00f3071091600b824481c7003c0714079801e01e21acc00f06b10976007825c8567003c15941a1802e06821bdc0171fa90dde00b83c48363003c0d84105801e04121b9c01721e9025e00b809686df003c533436d801e155a1b4c01720750b7600b82dc86a7003c4fd4345801e25da19bc01712e90076007801c865f003c4094329801e1f8a18fc00f16690c5600797f48627003c3d14311802e24ba186c00f12f10c2e0078aa085fb003c54f42f3801e3c4a178c01712490b9600b890c85ab005c48542d1802e2412163c00f2b3d0b0e00b8900857b003c5f942b5801e5942158c00f2ba1071e00b81c6818f003c06340cb801e032a155c00f09390aa60078a18854b003c510428d801e2932145c00f148d0a1e0078a0a850b003c5254283801e29c2140c00f147509ee0078a1084e3003c514426d801e293a135c00f14c109960078a5284b3003c52d4249801e2952120c00f142d08c60078a24845b003c5094229801e2a5a109c00f153908360078a84840f003c5444205801e2962101c00f141907ce0078a5e83df003c50f41e7801e286a0efc00f141d07760078a2283b7003c55141d9801e28ca0eac00f141107460078a5c8387003c24d41b5801e28fa0d9c00f151506be0078a1c81a3003c068405f8afe017a0d5ce6323fa096c82941a7a3fa098c7314199834e02da0c7c3a3103e2b7a0bec323061a37ca070d6d711261fc40704067810205f47dd406180ce01845839895006e0d7c64d4067a6aa02fc1fb400f80ce003c0c7417388ca1daa09ac5dd050d04c681382e6823752ec1724119803e2b4a089c429017d041e026873a81ef0134a5b40c181821d2a05fc1c30006041c1b2810701ee0bac05f410781ee0bac00283a9248a28aca5b8a7d0e7629dca3485af14d503de14a807f00060ea4a348c55020e4fec0858c9d02261cec92280f71929044e3218279009a4d5415d82b7093a01042ab9577012217a2085d4b7269e013415d81e5056e0b5402095772ff5041e14a807f075251a462a80030c8609e464d827113fe041c0858c9d27ce4d545bb8fe5192a2c1c1b28119067a4904648410b852a01fc1d4946918aa0e0414a807f075251a462a82670006326c089810b106d044e3a28a7928ce0db45bb81d1310632543808b06821729e414a807f075251a462a82670006326c44a810b16ee15c4012410bb1063254b6b8b06820f1ceca5b9245192a327407bc5af16ed02fe14a8a3d06c60ea4a348a6b017e0e041bf8a7d27ce28aa05fc64300761f4a033c1c3017e019c007803b297e4c8c10282d0817f03dc0834067801e019c01d80f70859019e03380bf26f5041e01d800f085903de007807c80cf00ec03340af8dae1552033c00f023501564ee8506807f00d482a400f91aa015410281ab001e00ec13c81c30922643c1b28335067602bc083907f13be0b0c085949b2f6a02fc01f802500ce269c6e24067804a567411495770d8e09b201fc03f10e655dc2e692f701ee019c0898ef3240d044e74a82612521019e09a8067061a443a07bc15501ee04d47228df881ef098408b84571cc20d9c721403f933a00fc230845701ee3a7c089815504aa0984422411382e60552085c00500aa02bc9ae8279321e23541b2833b05860cd46e240af8076070c02a82790c1e003c822408984c2254a02ac1270262081401d80551bc2183c29999330226412c9828089015e26a40d5800f29ca65b408a8f5f26f64e140068faf07420094a62820e80ab003c0cc8055021617449e84055815e02240cc94e511be041c4d48205001e00ec864990f02e2015483f833b2535066646f8365206102263218491015e26a4c998ecf035e041c97b808929ca04c61b28198811304c410281ab001e07bc044806d016e0b8415541af9d9e64cc10281ab001e00ec6f081130c1e412c29983a1004a02dc8508e33236e09049c2902483570134c8741a7828600ba0cdc2950cde12aa0c1c66b005d003e0078181807608847334177805e04f41074173a042096c71740f18e0e076a01fc03f2a8103160aa9258809719ac8b140398072487c0bb804b018a217c0b980f123ed012e026816310be51fc02540c5a3ea217c0b94039a43e13e49c99633002e1d7c0c084f9008e4fb40dd85cd0b2a164c5bc9409007213bc97887a525ee03120bbc177243d06068a782bf000905de110836f067d05ce765828a80fb08848a7803b00f905aea3d87b482c3092c10b413f9e1e518a014d24509a2020401b8029013e023c27197bb09b900a626897c300521cec26894b73145049ec0380958f9a4d2c04a41179a160d9c08b40f59f020ada04ac363012a10fc0a381270d7203d42828078824f025421f8902822f469c1938f9e812b1f342e99807012a05ac80c9385087e0eac0b04095b00e10fc0a38e9902e2049c1b184ff0d72) (ReplayFast.packedGroup 6 0x17c40a8827f26f6002c00494370122237c026940d0c5203e47c48ddb1d663dc456f8465107e211c421884110921fa444d92fd1f7610ec82187650b86191c324864b1f1a03cc058986d2c4e26bc10680b71ede06ca079cf8d1d6618a407c916501e6064c7da89af1f161b7cb1e87bf021103e6c298209007618041ff80f90c7d082601d911883eb4f9c1c14191866a06420f0c019056d05eebd782c282eb3414bcf8c6a827f0cbc01b4019827e00641568175019a4d549fd81c3175905d609f80cd055a63ac2e78174827f00641b6813f1cee237c048827882d7007c38c83d51675050e2f99301112d04fe00c836d286d04f61f983ed04b9041e359811b00466282080c5391f4903d62ea85cd133d02b62b380ac81e31b6c33a408f811e0c0a072c16b2f4d036e7ec95b2818f024c06340d785464ad2053c533120d02860cb835b027a029c050838906fe036c03e80d700460d947d8839b03c2087462e8c5f0246318206bc1f900d6035a06dc1f900d61cec1b2802301af31243638be302b651a40b78ccb18421fe406b88d0814f0e34050c06b0076398a03cd67f166264540f8406787a2209202bd6231f421e7475e40498dfa143c0eb8106808b0adc02080c68047005c07b8f9d024e21aa00bc7c50dd21b9c03c8017004603dc3c483690e9e0b5430c800301e213241a688c5311215740df40238076399c373887300820114024801727ce03dc7db8298802f008c05393e705c2005c21096e3021602849f386e9002e02047dd95790f02032c09f40178dc21b9c17080e505861ec401180a10eee1e0437487c5002e084c3c286a301be4e4c82b40178dc21b9c17082c300461e0437493e70baa196c02b811500ce0acc94b8017058e53b2033c6e701421e0437493e701023eec086946280af03d410d4023814e02843bb86e927ce1f1444c8f9b05a21ed44e1870700ce0b7c01180572f81029e001914e814301e4050814327ce1ba404080031f21028637086e705c20394161868d0a9201e437493e70da21d7c05082f303aa080c12082a506fe036c13d8003014e07bc1a285ab0f86517c4468875104e2194a408ded08e9029e12093e70dd20bcc0408579005e26cc4f981ae81434f9c37480810dc21b9c17082c300f202842bc802f0202051405381270e760824c398ebb1f36005c17841018dc21b9c07282c30a9201e49f38abb154e2ac455b82e3292e521c2188aab10ce20a40a9887f04ce1a7c9bc817b0a52128c9708ab481431b8437382e101ca15249f380a115722aec55381fd1e5e16aa050c6e10dce0b8407282c301422c6456e80c9163502860fa837f00f2051437086e705c24f9c374808101ca1a343c085490da21d7c06c80a115c62ccc09385ab11222234449800310ee209c43287f109d252041648475020237b41278ff28143036403c81450dc21b9c17093e70dd20204072868d0a920bdc57087c30006593c4c496250142098a17bc1f506fe03643bb807905c6522c57c82f71162040457687eb06c6209c1cd935303c252d217bc0790a920b8434681f506fe0b8c06c81450da21d7c17b80ff0fde1fac3f98877104e219445a84e926a60b2423a8ded049e1ab217bc0a7005d098e12782631f620d8ca0093b285eb000ca5742f1a52e0b1c01d8f3485c31ddc77d42df87fe38b401142d98f820d1a169cfad04b10b3e08a821a829f13440a742b3809a0aea141c0f7057d04963508124848f00d418a422981ee4d5a10fc04d17550146028931e8393190c0e441a1834220f210bc27f1999028e14a80a284270ddcac442078386453a0eccf3f243e101c6e5411786fa3dd408b419d83ee07d414541078c5a259a07bc10700f9030623d8426814b0acc1078be1014a081a03ec07d01ee030203ec07d000a003a03ec07d02c606f203ec21303b200ec0ce807d2f71084e0b1822e83b3058cc94804d296e1eaa0dec003001d06760b181fe811f023c4c08063043e085a0bad46905a6597c62740cd80060334170935505be084c0ba803b02ca09e417e80fd069e0d9419a819d03b25da41bf830b1ea20a0a0cec0fd02ea09e40018365066a00ec0b280cd05be0b849f38c9706160e041414175800603f41b2935505fa05d408a8629009a0d3c06682e105be084c0ec82a506261f0416c813d061656fcafb9065045105d607e804d00060014c99820102ea237c9c281bd057505d60028003040264cc07e804d056e4b542998f5e81fb033416f80cd05c2000c17e82a506c200da066d355019a403412c40cda6aa000c17e80fd05d62b8c1b7803b01fa0bac571806b1cc6000c17e83610f82067418593e7296e0f94026813d06fe05d40668c10833b00ec07e82eb15c601ac731800305fa0d840fe97c50db20e041f28c11248a4acc0ab92a50a920cd42d682cf2ed903f600182fd03a2080c318836101fa4f9c0ce830a81fb000c17e81d10406091c13681fb06c218c43e0800504e20bc418594b7269e01340f081e3027a494cadf80fd040a0bdc17a80be85ef41949cf95f729920c42123c631163a091c41942f184e2080c00197c505f901e637480788227047c089419185f20bec00a960082d70bc48d841659cc609848fe406580ca19ac0e181650d5104761ae86310f1e1e7417b410b809a55e40824017802e042c0208baf27ce0b1c0c8410b822a013400b93e70196)))) (q (q (ReplayFast.packedGroup 6 0x2ce2af802e8147037405185490a964f9c55b874f0451028e36d84d101463d547f740a389a21b6c06e87c10b52224443b84e909ce128407d83b3118603442d3807d005e070c9f381d501022aec5548105131a04040c38fa501661df42c680a305620654b4281311e2a2a9a082c0411fd103ee9f3864c81bb05142b184d10e2e1b6c0cb80811fde1bcc0fb93ab111e4c94448935b10ee139c25085a701ba18c40cb807d15f654bc01883ae81e751a456b40dd8db6158c0fb835d021d03461aa85ec818f0d8c01b40c1862224d44b740b584de0272058c74f0afa08a2003c3a7014a110400392c30fc220fc40884a907790296256883f077a129c25287de808b134402240a38032032a04ec1e10575025e03181c881270f9c8bb407b8d2a0b8c2b4962480f3018c03f4067acfa07d2031c27f00c61a1c8f6805905420a5477e8067224e458c1478c5921dd019e14a94c280c703dc03193e704fe019c0588dcd052a458c337817680cf09fca5c829500c604ec6e2806727ce09fc03c901b203a013408a82af051222cc833822b1be2599c1278ff680f30a54031806727ce09fc1919113009a032c787406786320c7480e4063a7ce09fc03180672cae0204bc280b101ee088c1808e8880cf018c14a8fb100ce1dbc7ad406781ee09fc03382952c523acc74b8f89002e018c7d893e722c61194017835f0149019e03182951ced018e13f806300ce0a548c88fba80cf013413f80631f760a548b182a701460a445d78eb280c74f9c00980b10101017602e9355193101762d3822e80b300649ae4021a7ce018c628815b00ba620c6888d13229e016464f8d0f132e623cab4889102761ff4417902319f2019c03c8c6b05de0cc488586fb00420be203cc0b5192e03cc15e4067a7ce34140ba81cd29ad018e02e988327ce344402c8c9f1a1e265c0fc806b2d8a341468997f319c6019ca72405da7ce650c0ed4059b1060ffc00740459b9a3fbc0a781411a25010e0ff8058806301e49f380312b2a0ca40218041085a0e3a018c079006215f400b94bb0efa4f9c02180410eee1e043688045089e0174031807b042a1bec2a48ed11e7601fc19980a50362067431893ae80f7068c8a74063a726041cb218137018248fc18f8f3a80bb1e043be8777008200c42be93e7008a0afc02e8106808b006c04e95e72cb258ac14982bb1e760ccc5e0804532c9017647880cd229d01169c9921f08ca067a018d5f50f02005c02e94bb0b1200c402282ba8063005c02e94bb0b1213dc27d84d10b9a191cafa80410f021d7c065806306663cec90f8bc1006211940a140638f02043202ec04300ba1bb407d405d808601043bb877d01f61b941888933012d014eafa8052808b024c02240438b76010602e804100c609e2020d355038611e402093e701a21e0402182b7020a198416e838a80c700ec16740418082018c0e14041a7ce0104068821508f201ec30b810926aa0372020c041018d03763c082bb1d2e0372084c0d10efa57d42be810681bb07fcb21842880f7182c9f3877d01a21acc3c093db2732111c022964301ba52da02ec77d0eee253c02e857d0b0613dc0e1847903fe3feca1c8cb500f30454a5b4045808a0aea02ec77d0eee253c06882150f02005ca5d81090236490c02e81ff03864f9c03c807b06823c0c0828cb480f703443be8777129e005c9f3807902361e0403d8f03057e0b1c11c407b80ba070c23c80d10eee005c3be870b079901e600b877d2486046c3bb894f042a1e041c282b7296e004c19e9389000a236202ec0172976034410a877d2cfe1ddc4a785790b6a57d4225807900ba0d0c03d40d188f6034490d41098c122bdc0e3800b0341037608a806303fe070c57e8cb480c71df42c185b52826041a009c24727d2004c031808081a315e40e1406389f613f402680dd09fa034427a84fb0026163c026869b08f2013434d80632cae05340948a0281bb07ac8a740d18076045427e81130b1d004e08c810909f653f41118109007613ec27e8115009a048400980d101ba0f9c53440138242088c305810909f613f401a804d00261cbc39486e31fce4f6c0b5833707da0fcc09e82ab03d505ae04e82ba8027088c27d93e726be56ccb988451002629a2090c109007613f408a838a82330464002858e823300d41414109a7ce1bcc39792b28207575408140b7816e048400c8e9681cf08644de40b7a29e2cfc9c981e922c60f5438c80e71dfa073c05b81cf07aa039c0f49163007613e400f8b3703ba19ac0b593e7035a2af2073c1e922c600ec1b68019023209fc1c38216816f119c8af4083a6aa02c407b80b7069e00148b19535021201fc8a780e7010605cc33586d9036a07f485e8bd906b223f20b9d16301ce020ca9a807f051a048c56a410982e64d74002800f021244dc05b80b101ee00148b180e7229e05cc0a881c30106003c084819301ee17ac1ff916308f2459477e952b22c2451c36c86d31996278c315864b031d064e002800f021205cc0a8930b071505ce05b800501ee3c3c090c24730a504260028e97229e106c8b2841d25263f3205bc005016d03ce1f1870a816f09dc8208e768163001407b878b02424f9c05895f7016e0ccc893837f050206345e440b7a2c63c3c1538e9702e6447a058cf051dea0c9c18783251d663bc4b0f8ec4801339dc7649165043e) (ReplayFast.packedGroup 6 0x190a02cc643104606f2024d5090489010605f807d004a07fc0ec403f80de01c4000403383fa02b2018cee31bdd00ae01f924520a900a60148189019500a659e80cb00b2149c01a8157040203bc1c3836500520264989402986ca00ec02c8035000a025cc29832d164a56cc37981110852598427692e12665001e017807900c62b3c0028001000e02a42d3807d0052012c56a400780c600040fe891b00522b5491e866b02ce0b6c448888f157e21e4431846d08d610bc01583ff006211bc68683d107c62b2c002808b00aa214c0eb80d301aa17dc3ce86910d1e144499d8069000d00c6015800103fa00a456a81671126227c4468865247a169c3e18ac701b21a4cb40837507a20192015c029247a2b54335800103fa059c447886308d610bc236888d10ca0b6c55f85a700fa07fc5618f3b09120c34b5c8ac71d0a5a0420283d680534f9c2d38001031a032c79d8029005619ac3378ad506662b341d6856712aa2afc447886300462b4c019842f08d20ecc018857d1e8d00c603e8ac91f6e14bc020820a80570004065818d0b4e01f47a540298b4e0004065818d1e7607fc1ff81fd0f861534b3b888d111e224c43e88630fe2227c01483331226245c14a866f03364af417480ff08da17bc01587990d221a3c0e980d301aa02942954029800259dc4478863264a223443e818d0a9a5a142d380cb1e7607fc1ff87c302fe2374b3a80290cd619bc48f8ad512362afc0118ad3006610bc039846909b600c2019c66f0b4e0004065818d1e7607fc0e181fd1a1a04941e883e3019e012456540318cce19a40bf96771122230c3e1845700660ef4296883f0e8e17242de83270c561c72014c5a700fa00148b14001854a02cc0ea80a3035e05fc068802f26aa07bc1a2934d111e4c94000828701560e240d440018002453c06680a326aa01f404e95f5000202cc0ea8345005e034415281ef269a223443e81af28d2122413d944f04810006042823126aa01f401181dd0062000413d80292a5d00069aa81ff038602cc0ea8345005e034415281ef269a223443e88950f86028c0d783910e9250eca92842f0942032403a80010d4a080c092815480630214118802303ba4d540f781ff038602cc0ea834501a20a949a6888d106a028c0d780af005209ec1bf94eb0c9e031a014c08504624d540f780290f9207fc0e180b300fa1d44afb86ed006213dc0bd8321296e0c4408580de815f0214118935500fa034405981d52a5e480c1bf827a810b0a94017935503de02cc0ea807d01a2028c3af866b053a16441b582871b6e09eca3480af010900a605181af055200a41188743054a1eec05981d502fe0c4c8794029a6aa008c01481ee81a3028c0d780b303aa15440684085814606bc3a180b306260a943e181d512624a6444684a100ea03240ee80030f9a60b472e808528e1032637f86fd03be4b840f340c783be5fcc0f340a38146034415280dd04621eec06482030d2a02cc0ea94f91122223444988c3104e227c2d7827b032a1d6c1bc8267019a03ac08e9307058a077c0ee824d018d03ae15282030d2a033411382c481bb4d540f780b10552008c014c02903b9032601780c90462037413d80b303aa4d541a281ef054a159c9a680b1111e0aa4992893e81bb0654a5040c9819203469aa81ee819302cc0ea94690b5e09ea059d943054a4d540f787c303ba4f9c11886d9005e19ac2b280b3035e1d0c9ec898481674d540f793e7046200bc2b282a50cd6077436c8029055201f4b98857f251e4f8c318928a815f1a5410140a380c60a1a014c6db09a21c5c01480a3015e02cc25084cb01ba03440758b29311e224446180c881d71b6c05180af0166128438b84d10052132c06e829681a303440f340dd860e4f9c37991a681a31bf438f88c910f614349f381cb2c2a08c2059c0af0f82034405981fd01e6623c9f586f90a962cba059c2a5015e1c5c2d384d100fa1b6c9f386f30165034644888c301a202bc05186db1652265cb3840d1815e00a436d871701d6134409d9635006e1bcc8c193931db102be05180dd0db60c4c55a835d2179028e06e86db015e028c0ea8abb311e224446180d125c22aa2051d3e7014502be05193e7014600a406e86db09a2075455d988f1122230c0688aa90e2602bc97986d501d70d3c064c6310e4102be3e485a700fa1d44a9795f70f6a03240a9909b2d3e1a840cc81c30196063479d40a38e2e1b6c2d384d10de602bc079889111860344051835924d502be07d84d10e2e1bcc014813b01ba1b6c11881d50202224444788931186227444f80d1014605a410080af031613140f880eb054a169c13485f904f60a1c502801903865f72075c0dd03aa00a409d80eb005e1dcc134828704f60dec9e640af854a134480781af01e202ba080c2310ac21f042d440fb8f821b6c97080a306aa17b4464889501e608c42b085a881e707f4c4797231671028e0ef8aef15e61584134920b15d203cc560402989a21b6c38b80a30de6169c03e8029054a02ce080823080531b6c05981fd0b5a224446180d101f62bbc43b84e709424b8407d81fd0166134438b80a30de61b6c0148b2881e7032407940fb81f61b6c268871701461bcc2d3807d0203060c94440fb8db602cc0fe85ad112221dc27384a111860344268871701461bcc57992e1165600a616c834f0051)) (q (ReplayFast.packedGroup 6 0x6e00d8363009d006e0498083172e18c46e6400b82c61d0400c800b25664f9c50282011e521e943d4809d007a006c05785dd01b604cc481401b82c6002c04e805f2bea1d0400c820124324acc3d48f67328600ec0508097044228040db802501120312005c7410032058c0c0801b016202740f6805302c6006c04e80230e820d9413c833501763d44a1b8055001655da029c16300364d3c0f1809d0162008c0c08741003200bc04783650182032c02987970049032e0b1801b013a023c017934f03c6008c3a08365018209e419a94368037060401d8429010e006cb058278810f0d8c95a82788037058c3a0803b030200bc214801904f2021cad9860b059632d400d80c987421b1a043c03b04f20d9419a94372d66098475080871bc902d69a082210b965b4a04dcb970db25ec436d809a802302d4008402180420042029c053002103060608010818f0a7c0084015802a5b3205dc2c101e902de16080cc81670b0407e40af858222a2056c2c11ec102ae6498010815300547de40a7a3c20042052c0e90021028ea6d80108143537c0084099858208da04bc2d70021024e00a9028811f09cc008408b859a0042042c0152049020e00a8f5a80fb00546f84079802a375a039c2c1046501be00a8e0280d300548274055858209f2023c0ed0021006e7dd852302ed005607b80470036005401d821900aa08fc0148234808f01e400dc047004a005401d821904a6095400d8013048e386c7268c4b005611944da4047802a006c00984708053186c034401b810a0454014825304aa006a014c085022a005401d821900523ecc12d81b88053005410c8961022a41c200dc015007605e200ac073005600ec10c89bd00e600ac00d806f016e0054014804680df00140669469008f064413c401b809a01cc10c801b0c12217c045401b80e6006c023914500fa020a00dc073005600ec10c807d000a006a00ac07300de00ac00a8278811706fc27b807480fb08640ae401b8ca2096c9f74015acce005400d8073066a5634026809d016a0dc4bce823b1fb207d4088407380760864039807d002604540d58323288101f60398219010a01f40028644810b00ec10c83bb101a614a03ec12b02e24042039c0730076086407b821b2cfa0274137806f011e09da03cc03b01cd01ce066807300f20454322407980e602140958013134601f403c4085819a01cc10c985304f2595400a966680fb00ec12140798076086482b4075aa16008caea407384320334037827680e326a401c89b080df00ec10c823f137a3f24034c5fd275200e431f4067817e003e9aa800e80ab094401b402d805a0092025c2470449002608a802b270a0022019c03b044226aa017d46900210086686906301250046066805500224d540118021188201cc61e8ae70f8600bc76b8b5b2a7a0d3c1b196c7181d0086017802115c619ac9aa807d019a458a010c0cd00224d5403e805500d6008402581f901de4d540668c390f7a00cc0b38b571122224ca9e87fd0fe20d3c17a93192d8a075c6138c3702de63fc09d894a80434d5403c4011802200849aa8c3a804300bc008806700aa30fc572806b019a0082033c5a700fa004461f80cd009600ba010ced700422d6202ac00126aa0964034802f002207cc011826b26aa09640e880cd0cd6214c4a8856500aa1e743cc88910da206944178127215609b40ad835700cd0046008802e80af01a4b6b88913056230c391401180de01d431880cd002200041b080f722c619ac039935527ce0b4c03885671e4e4ef2008c0cd00de01d4318801122c619ac0399355296e0b4c1a7806900ad01e6066800e80df1c5c06680850c6201e4045808526aa01bc570825906c2373c61a97f3329e00da037c085012e01a431880cd00dd025e034808b010a1efc318800106c22c7496c826d2fe60812045c0850c624d54066808b00d2025c0918b470491025e000815f15b9022e570825902b23092042d355019a07445718c3903fa0d840704079807605b203ac1d100d62b8a039c26b00d62b9a038c27100d62a9a034c1fd03f60002017d35518363074132802f0246307c034820f024e61dc050406f86ba015a034c265183a620cca18c1b005e048c60f4067861e0cc2032c0f700724e140338065056e2cf2033d3e727a10196032814b270a00e418189a92c9216e40c4936104021e9c01d821b04de09d40534065a70a00e476782b51d8256c410d8161060500e601d8038809300ac0048afe8073012401c80030056019457f86e30d821b0c182955d2b91019601c821b000618e407b802b00ca09dc18a89410e5a005c37186c30d66040c15b80bb03760c5c1a985db024a038a032c21b0072650c07b82b9000604e4040823d0469012601c821b000603dc13b8351056d00e631c93410c6e18e407b803931d6000c01588730012002c396801f005e453c0d094f68073000c0158727001100ae0a380390056012407b8065057e0c24208841b0e760e641cb829f0f4e1ea40f181e50696122c09f820680cb00ac01c85ff0032104c00c80651f0e59941734065803203dc03340398442045401c82471bf500e60158221050500ae024841b0056054408a833e80570124abe841b00565edc003402b8092106cabe83b30072018c01594b7241e0a32024d4cf1f06012402cc1151bf501262ff80590092) (q (ReplayFast.packedGroup 5 0x884026803b0006190c88c905b05365f04777830f016e0044776802c802f003c00a82210076013400180090c86045c08f80f9012202dc0518011014a281c26340158076000c0048643002e02a400a89390fb209e200bc03b001e000c00486430045003e00180090c86005c01d8221001d005e00180090c862cfa007d7c11dde0c6c01b400d8012003a005d3550081000e004800d00064fa4009801d136254242fe825727b5000e004800d002e006c02e8061000600743148115005200ec00f93552a7a002c063401d8006002413c935530ee010c12e401b801a000c004801b005626c4a8485fd27b6186401d98368037000c00d803b0041003600480670006007401d800d270a00861109118801b000c006401d800603e4110800d807e00ec03e400b955a08b403d8b0480130024005800d296e00e49e8400d801a0024005806502720034004800b270a0c0a006c00b001200e4006835d06b62cdc00082eb00910036004800b00e200e4a5b9245009202cc017800d0612031a006cfb1007200ac046806905fe561c04d400980160254005801d0c024dec8488309001264cc4d480b7001a029c01782ff06e60d9200ec04b00b2002a00dc0030109002e00d92450016006c10081633286092c04e8035057e0d94110934104f20cec2e593c715d6014200dc03b0016006c3e6801d07aa4fa44cc8030803b61dc3e6801310d6266447a8278803709e400d800b13320204b2b80250e7626f41258139044202d49b893e900b600742148e990daa1eb406b8bcd296e0082012d65701022664b0580731f3210a438883c109824dca00dc00b02c6092c009827f029a09e409686231cce00641109341006617ac214809923262f34017846f0742006c012875f22c602f477e401b81921f4a005c03b04f2002ca5b801b300e0e5c1cc81112b66078c3d38b3f01ca0d244c995768037002c01b809f034d002e0b1800b00364f9cca1809d0de600f405b82012742614ca1b8019140a3d9c09a8054807b002c00d994327ce1bcc95987a90f4a0804c4180a1007a006479495ef038900f60b1809d011e4f9c1128daf01860dec05582e5025e070402392f72bd5006e00d80b70036002c01d82792c1601dcc298dc500ea0cd4056401b8016058c00d803d013a000c01d802f06ca09e40b28335011601143e4811b06ce5acc8d38261064e3772022c6f3030a3d14022806c807b006c005800300760d9413c832b066a2e5c6e68631291d008e1768364803700bc005801b0076088401180870851008e0b1800b005e006c01187c906ca02741088279066a0cf40458215286d008e005802f00361bcc13c8091286d) (ReplayFast.packedGroup 3 0x4d5400380630006002c000801100120014318836100ad000e01d80150006001403e800d000a005c03e8091001e09e2008c8f70021000e0358002800f018c00940038006001a00bc003029100560018b3c8027000c03f400580060012008c003004d003e0018150801b000c820400b80060a2a004c2850007002c0068009017e03dc0018643007600fc0378ea9003208846e880b91cf1002e004800d0006190c01d800f00320884005400f80060024321800d04f202dc017826104be00dc0c8800f002600ec03c817d0355003e00480670012005400780170032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34636 : (runProg 6 (evenMask 217) (s34636,get4 s34636 0) p34636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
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
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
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
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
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
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h40 h44 h76 h84 h88 h90 h94 h96 h102 h108 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34636 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,Z7180,(R u1 Z3 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4718,(R (R (R Z7726 u44 44) u94 94) u108 108),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1821,Z5413,Z1821,Z1821⟩,⟨(R u113 Z2571 113),Z6760,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3738,Z7282,(R (R Z193 u76 76) u84 84)⟩,⟨Z1077,(R Z4870 u102 102),(R (R Z7844 u44 44) u108 108),Z1077⟩,⟨Z2010,(R Z5771 u120 120),Z2010,Z2010⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6851 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R Z378 u40 40),Z4028,(R Z7489 u88 88),(R Z378 u40 40)⟩,⟨Z1287,(R Z5013 u76 76),Z1287,Z1287⟩,⟨(R Z2184 u108 108),(R Z5857 u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3037 63),(R Z6956 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4300,(R Z7585 u94 94),(R u15 Z634 15)⟩,⟨(R u26 Z1507 26),(R Z5161 u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2384,(R Z6503 u94 94),Z2384,Z2384⟩,⟨Z3220,(R Z7068 u88 88),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3530,(R Z7207 u88 88),(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4748 u76 76) u120 120),(R Z7750 u40 40),(R (R Z914 u84 84) u90 90)⟩,⟨Z1863,(R Z5480 u102 102),Z1863,Z1863⟩,⟨(R u113 Z2634 113),Z6778,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z247,Z3810,(R (R (R Z7315 u44 44) u88 88) u108 108),Z247⟩,⟨Z1093,(R Z4902 u120 120),Z1093,Z1093⟩,⟨Z2083,(R Z5789 u102 102),Z2083,Z2083⟩,⟨(R u127 Z2852 127),(R (R Z6877 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4060 u76 76),(R (R Z7513 u88 88) u94 94),(R u1 Z414 1)⟩,⟨(R u26 Z1304 26),(R Z5038 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2241,Z6015,Z2241,Z2241⟩,⟨(R Z3095 u44 44),(R Z6994 u40 40),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z691,Z4366,(R (R Z7623 u44 44) u108 108),Z691⟩,⟨Z1659,Z5182,Z1659,Z1659⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6635 u40 40) u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3244 63),Z7098,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,Z7225,(R u65 Z67 65)⟩,⟨(R u20 Z973 20),Z4792,(R Z7778 u40 40),(R u20 Z973 20)⟩,⟨Z1897,(R Z5507 u120 120),Z1897,Z1897⟩,⟨(R Z2697 u84 84),Z6809,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z287,Z3859,(R (R (R Z7348 u44 44) u94 94) u108 108),Z287⟩,⟨Z1129,(R Z4939 u76 76),Z1129,Z1129⟩,⟨Z2116,(R Z5810 u102 102),Z2116,Z2116⟩,⟨(R u113 Z2946 113),Z6901,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4116 u76 76),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u26 Z473 26)⟩,⟨Z1382,Z5078,Z1382,Z1382⟩,⟨Z2343,Z6123,Z2343,Z2343⟩,⟨Z3124,(R Z7020 u40 40),Z3124,Z3124⟩⟩,⟨⟨(R Z720 u94 94),Z4492,(R (R Z7662 u44 44) u108 108),(R Z720 u94 94)⟩,⟨Z1753,(R Z5343 u102 102),Z1753,Z1753⟩,⟨(R u49 Z2515 49),Z6715,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),(R Z7127 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,Z7253,(R u65 Z130 65)⟩,⟨(R u20 Z989 20),Z4812,(R Z7819 u40 40),(R u20 Z989 20)⟩,⟨Z1941,(R Z5678 u102 102),Z1941,Z1941⟩,⟨(R u113 Z2745 113),(R Z6831 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3885,(R (R Z7389 u44 44) u108 108),(R u79 Z334 79)⟩,⟨(R u20 Z1189 20),(R Z4962 u76 76),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2154,Z5834,Z2154,Z2154⟩,⟨Z2992,(R (R Z6927 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z550 79),(R Z4178 u120 120),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u79 Z550 79)⟩,⟨(R u20 Z1414 20),Z5123,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2360,Z6219,Z2360,Z2360⟩,⟨Z3182,(R Z7042 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z742 79),(R Z4616 u102 102),(R Z7694 u94 94),(R u79 Z742 79)⟩,⟨Z1791,(R Z5388 u102 102),Z1791,Z1791⟩,⟨(R u113 Z2536 113),(R Z6737 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R Z7156 u40 40),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,Z7185,(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4733 u76 76),(R Z7731 u94 94),(R u96 (R u79 Z794 79) 96)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5417,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2575 113),Z6764,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3746,(R (R Z7286 u44 44) u108 108),(R u1 Z212 1)⟩,⟨Z1081,(R Z4874 u102 102),(R (R Z7848 u44 44) u108 108),Z1081⟩,⟨Z2027,Z5775,Z2027,Z2027⟩,⟨(R Z2804 u102 102),Z6860,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z386,(R Z4038 u120 120),(R Z7495 u88 88),Z386⟩,⟨(R u26 Z1292 26),(R Z5019 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2188 u108 108),Z5864,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3051 127),Z6974,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4308,(R (R Z7600 u44 44) u108 108),(R u79 Z647 79)⟩,⟨(R u26 Z1517 26),Z5165,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2393,Z6547,Z2393,Z2393⟩,⟨(R Z3227 u94 94),(R Z7085 u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,(R Z7212 u88 88),(R u1 Z37 1)⟩,⟨(R u20 Z925 20),Z4753,(R (R Z7759 u44 44) u108 108),(R u20 Z925 20)⟩,⟨(R Z1868 u108 108),Z5488,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2647,(R Z6794 u88 88),Z2647,Z2647⟩⟩,⟨⟨Z263,Z3823,Z7320,Z263⟩,⟨Z1098,(R Z4908 u76 76),Z1098,Z1098⟩,⟨Z2093,(R Z5795 u102 102),Z2093,Z2093⟩,⟨(R Z2880 u40 40),Z6881,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4086 u76 76) u102 102),(R (R Z7518 u88 88) u94 94),(R u65 Z437 65)⟩,⟨(R u26 Z1308 26),(R (R Z5044 u76 76) u120 120),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2317,Z6031,Z2317,Z2317⟩,⟨Z3101,Z6999,Z3101,Z3101⟩⟩,⟨⟨Z695,Z4444,Z7629,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5188,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6663,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3250 127),Z7104,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R (R Z7233 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u20 Z977 20),(R Z4796 u120 120),(R (R (R Z7798 u40 40) u44 44) u108 108),(R u20 Z977 20)⟩,⟨Z1917,(R Z5624 u102 102),Z1917,Z1917⟩,⟨(R u49 Z2701 49),(R (R Z6813 u44 44) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3863,(R Z7355 u40 40),(R Z296 u102 102)⟩,⟨Z1154,(R Z4945 u76 76),Z1154,Z1154⟩,⟨Z2130,(R (R Z5814 u102 102) u120 120),Z2130,Z2130⟩,⟨(R u113 Z2955 113),Z6905,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z492,Z4130,(R Z7542 u88 88),Z492⟩,⟨(R Z1390 u95 95),Z5082,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2348,Z6147,Z2348,Z2348⟩,⟨(R u63 Z3140 63),(R (R Z7028 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4508,(R Z7670 u40 40),(R u15 Z726 15)⟩,⟨(R Z1760 u102 102),(R Z5354 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2524 49),Z6721,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7135,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3684,(R (R Z7260 u44 44) u108 108),(R u20 Z153 20)⟩,⟨Z1025,Z4836,(R (R (R Z7825 u40 40) u44 44) u108 108),Z1025⟩,⟨(R Z1946 u40 40),Z5692,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2765,(R Z6837 u94 94),Z2765,Z2765⟩⟩,⟨⟨(R u79 Z343 79),Z3980,Z7395,(R u79 Z343 79)⟩,⟨Z1198,(R Z4979 u76 76),Z1198,Z1198⟩,⟨(R Z2162 u44 44),(R Z5840 u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3003,(R Z6932 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z557 79),Z4254,(R Z7562 u88 88),(R u79 Z557 79)⟩,⟨Z1452,Z5136,Z1452,Z1452⟩,⟨Z2364,Z6327,Z2364,Z2364⟩,⟨Z3197,(R Z7046 u40 40),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z747 79),(R Z4640 u120 120),(R (R (R Z7707 u44 44) u94 94) u108 108),(R u79 Z747 79)⟩,⟨Z1799,(R Z5394 u120 120),Z1799,Z1799⟩,⟨Z2541,Z6745,Z2541,Z2541⟩,⟨Z3380,(R (R Z7163 u44 44) u108 108),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R Z7191 u94 94),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4739 u76 76),(R (R Z7736 u44 44) u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1847,(R Z5451 u120 120),Z1847,Z1847⟩,⟨(R u49 Z2597 49),(R Z6768 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,Z7290,(R u65 Z226 65)⟩,⟨Z1085,Z4888,Z7852,Z1085⟩,⟨Z2063,(R Z5780 u120 120),Z2063,Z2063⟩,⟨(R u63 Z2811 63),(R Z6866 u40 40),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z397,Z4048,(R Z7500 u88 88),Z397⟩,⟨(R u26 Z1296 26),(R (R Z5025 u76 76) u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2215,Z5871,Z2215,Z2215⟩,⟨(R u127 Z3062 127),Z6980,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4322,Z7609,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5173,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2398 u102 102),Z6579,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3233 63),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R Z7216 u94 94),(R u1 Z42 1)⟩,⟨Z963,Z4764,Z7763,Z963⟩,⟨Z1873,Z5492,Z1873,Z1873⟩,⟨(R u20 Z2665 20),(R (R Z6799 u40 40) u88 88),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z271,Z3829,Z7335,Z271⟩,⟨Z1112,(R Z4913 u76 76),Z1112,Z1112⟩,⟨Z2105,(R Z5800 u102 102),Z2105,Z2105⟩,⟨(R Z2884 u40 40),Z6885,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4100 u76 76),(R Z7523 u88 88),(R u65 Z447 65)⟩,⟨Z1364,(R Z5049 u76 76),Z1364,Z1364⟩,⟨Z2327,Z6063,Z2327,Z2327⟩,⟨Z3112,(R (R Z7011 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨Z704,(R Z4458 u120 120),(R Z7640 u94 94),Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5192,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6679 u44 44) u108 108),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),(R (R Z7113 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R (R Z7241 u40 40) u94 94),(R u65 Z115 65)⟩,⟨(R u20 Z981 20),Z4803,(R (R Z7809 u44 44) u108 108),(R u20 Z981 20)⟩,⟨(R Z1922 u102 102),Z5652,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2727 113),(R Z6818 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z300,Z3875,(R Z7370 u40 40),Z300⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z4949 u76 76) u120 120),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2136,Z5819,Z2136,Z2136⟩,⟨Z2965,(R Z6910 u40 40),Z2965,Z2965⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4144,(R (R Z7548 u40 40) u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 (R u20 Z1396 20) 26),Z5087,(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨Z2352,Z6167,Z2352,Z2352⟩,⟨(R u127 Z3154 127),Z7033,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4580 u120 120),(R (R Z7679 u44 44) u108 108),(R u15 Z731 15)⟩,⟨Z1765,(R Z5379 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2528 113),Z6728,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,(R (R Z7147 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3701,Z7269,(R u20 Z161 20)⟩,⟨Z1052,(R Z4846 u120 120),(R Z7830 u40 40),Z1052⟩,⟨Z1989,(R Z5755 u102 102),Z1989,Z1989⟩,⟨Z2773,(R Z6841 u40 40),Z2773,Z2773⟩⟩,⟨⟨Z353,Z4000,(R Z7409 u88 88),Z353⟩,⟨(R u26 Z1238 26),(R Z4989 u76 76),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2170,(R Z5847 u120 120),Z2170,Z2170⟩,⟨(R Z3013 u90 90),(R Z6946 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4278 u102 102),(R Z7566 u88 88),(R Z587 u44 44)⟩,⟨Z1491,Z5151,Z1491,Z1491⟩,⟨Z2368,(R Z6371 u88 88),Z2368,Z2368⟩,⟨Z3201,(R Z7054 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4672,(R (R Z7714 u40 40) u94 94),(R (R u79 Z757 79) u95 95)⟩,⟨Z1809,Z5401,Z1809,Z1809⟩,⟨(R u49 Z2546 49),(R Z6750 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,Z7168,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3510,(R Z7202 u88 88),(R u65 Z27 65)⟩,⟨Z864,(R Z4744 u76 76),Z7744,Z864⟩,⟨Z1854,(R Z5474 u102 102),Z1854,Z1854⟩,⟨(R u113 Z2623 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3764,(R Z7308 u88 88),(R u65 Z237 65)⟩,⟨Z1089,Z4893,Z1089,Z1089⟩,⟨(R (R Z2079 u102 102) u120 120),Z5785,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u127 Z2846 127),Z6873,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4052 u76 76),(R Z7509 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1300 26),(R Z5032 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2236 u108 108),Z5991,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,(R (R (R Z6987 u44 44) u94 94) u108 108),Z3086,Z3086⟩⟩,⟨⟨Z680,Z4350,(R Z7615 u40 40),Z680⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),Z5177,(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6611 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7094 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R Z7220 u40 40),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),Z4786,Z7768,(R Z967 u84 84)⟩,⟨Z1892,(R Z5503 u120 120),Z1892,Z1892⟩,⟨Z2687,(R Z6804 u88 88),Z2687,Z2687⟩⟩,⟨⟨Z276,Z3847,Z7342,Z276⟩,⟨(R Z1125 u88 88),(R Z4917 u76 76),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2110,(R (R Z5804 u102 102) u120 120),Z2110,Z2110⟩,⟨(R u49 Z2921 49),(R Z6894 u40 40),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,(R Z4108 u76 76),(R Z7527 u88 88),Z455⟩,⟨Z1371,(R (R Z5055 u76 76) u120 120),Z1371,Z1371⟩,⟨Z2331,Z6095,Z2331,Z2331⟩,⟨(R Z3120 u108 108),(R Z7016 u40 40),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z712,Z4468,(R (R Z7647 u44 44) u108 108),Z712⟩,⟨Z1734,Z5323,Z1734,Z1734⟩,⟨(R Z2503 u108 108),Z6695,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3265 63),(R (R Z7121 u40 40) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R Z7246 u94 94),(R u65 Z126 65)⟩,⟨(R u20 Z985 20),Z4807,Z7815,(R u20 Z985 20)⟩,⟨Z1931,Z5671,Z1931,Z1931⟩,⟨(R u113 Z2738 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,(R (R (R Z7378 u40 40) u44 44) u108 108),(R u15 Z309 15)⟩,⟨(R u20 Z1183 20),(R Z4956 u76 76),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2144,Z5827,Z2144,Z2144⟩,⟨(R u26 Z2978 26),Z6916,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z512,Z4172,(R (R (R Z7552 u44 44) u88 88) u108 108),Z512⟩,⟨Z1404,Z5100,Z1404,Z1404⟩,⟨Z2356,Z6203,Z2356,Z2356⟩,⟨(R u127 Z3165 127),Z7038,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4604 u102 102),Z7686,(R u15 Z737 15)⟩,⟨Z1786,(R Z5384 u102 102),Z1786,Z1786⟩,⟨(R u113 Z2532 113),Z6732,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3322,Z7151,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3719,(R Z7275 u40 40),(R Z189 u76 76)⟩,⟨Z1072,(R Z4865 u120 120),(R (R Z7836 u44 44) u108 108),Z1072⟩,⟨Z2004,(R Z5759 u102 102),Z2004,Z2004⟩,⟨Z2778,Z6845,Z2778,Z2778⟩⟩,⟨⟨Z365,(R Z4014 u102 102),(R Z7441 u94 94),Z365⟩,⟨(R Z1282 u90 90),(R Z4998 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2180,Z5852,Z2180,Z2180⟩,⟨(R Z3017 u90 90),(R Z6951 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z591 u44 44),Z4292,(R Z7578 u94 94),(R Z591 u44 44)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5156,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2377,Z6419,Z2377,Z2377⟩,⟨Z3211,Z7060,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z763 15),(R Z4700 u120 120),(R (R (R Z7718 u44 44) u94 94) u108 108),(R u15 Z763 15)⟩,⟨Z1814,Z5407,Z1814,Z1814⟩,⟨(R u49 Z2551 49),Z6754,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3432,Z7175,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3439,(R Z7181 u40 40),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),Z4720,(R Z7728 u94 94),(R u79 Z788 79)⟩,⟨Z1822,Z5414,Z1822,Z1822⟩,⟨(R u113 Z2572 113),Z6761,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z194,Z3739,(R (R Z7283 u44 44) u108 108),Z194⟩,⟨Z1078,(R Z4871 u102 102),(R (R Z7845 u44 44) u108 108),Z1078⟩,⟨Z2015,Z5772,Z2015,Z2015⟩,⟨(R Z2801 u120 120),Z6855,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z379 u40 40),Z4032,(R (R Z7490 u88 88) u94 94),(R Z379 u40 40)⟩,⟨(R u26 Z1289 26),(R Z5014 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2185 u108 108),Z5859,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3045 127),(R Z6957 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z643,(R Z4302 u120 120),(R Z7587 u94 94),Z643⟩,⟨Z1508,(R (R Z5162 u102 102) u120 120),Z1508,Z1508⟩,⟨Z2386,(R (R Z6507 u40 40) u94 94),Z2386,Z2386⟩,⟨Z3224,(R Z7082 u88 88),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R (R Z7208 u40 40) u88 88),(R u65 Z32 65)⟩,⟨(R Z915 u90 90),(R Z4749 u76 76),(R Z7751 u40 40),(R Z915 u90 90)⟩,⟨(R Z1865 u108 108),Z5481,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2635 113),Z6781,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z251,Z3813,(R Z7316 u88 88),Z251⟩,⟨Z1094,Z4903,Z1094,Z1094⟩,⟨Z2084,(R Z5790 u102 102),Z2084,Z2084⟩,⟨(R Z2855 u120 120),Z6878,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4062 u76 76),(R (R Z7514 u88 88) u94 94),(R u1 Z415 1)⟩,⟨(R u26 Z1305 26),(R (R Z5039 u76 76) u120 120),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2295,Z6019,Z2295,Z2295⟩,⟨(R Z3096 u44 44),(R (R Z6996 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z692,Z4424,(R (R Z7624 u44 44) u108 108),Z692⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5183,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6647 u40 40),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),(R Z7100 u40 40),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,Z7226,(R u65 Z68 65)⟩,⟨(R u20 Z974 20),Z4793,(R Z7779 u40 40),(R u20 Z974 20)⟩,⟨Z1911,(R Z5618 u102 102),Z1911,Z1911⟩,⟨(R (R Z2698 u84 84) u120 120),Z6810,(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩⟩,⟨⟨Z290,Z3860,(R Z7350 u94 94),Z290⟩,⟨Z1130,(R Z4942 u76 76),Z1130,Z1130⟩,⟨Z2121,(R (R Z5811 u102 102) u120 120),Z2121,Z2121⟩,⟨(R u113 Z2947 113),Z6902,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4120 u76 76),(R Z7538 u88 88),(R u26 Z475 26)⟩,⟨Z1387,(R Z5079 u102 102),Z1387,Z1387⟩,⟨Z2344,Z6131,Z2344,Z2344⟩,⟨(R u63 Z3127 63),(R Z7021 u40 40),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4496,Z7663,(R Z721 u94 94)⟩,⟨Z1754,Z5344,Z1754,Z1754⟩,⟨(R u49 Z2518 49),(R Z6717 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),Z7129,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z139,Z3672,Z7254,Z139⟩,⟨(R u20 Z990 20),(R Z4829 u102 102),(R Z7820 u40 40),(R u20 Z990 20)⟩,⟨Z1942,(R Z5679 u102 102),Z1942,Z1942⟩,⟨Z2750,(R (R (R Z6834 u44 44) u94 94) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z335 79),Z3915,(R (R Z7390 u44 44) u108 108),(R u79 Z335 79)⟩,⟨Z1192,(R (R Z4963 u76 76) u120 120),Z1192,Z1192⟩,⟨Z2155,Z5837,Z2155,Z2155⟩,⟨Z2994,Z6929,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z551 79),(R Z4180 u120 120),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u79 Z551 79)⟩,⟨(R u96 Z1427 96),(R Z5124 u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2361,Z6271,Z2361,Z2361⟩,⟨Z3194,Z7043,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z743 79),(R Z4617 u102 102),(R Z7695 u94 94),(R u79 Z743 79)⟩,⟨Z1796,(R Z5389 u102 102),Z1796,Z1796⟩,⟨(R u113 Z2537 113),Z6738,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,(R Z7157 u40 40),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,Z7186,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4735 u76 76),(R Z7732 u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5440 u120 120),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2576 113),(R Z6765 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3756,Z7287,(R u1 Z213 1)⟩,⟨Z1082,(R Z4875 u102 102),Z7849,Z1082⟩,⟨Z2028,(R Z5776 u120 120),Z2028,Z2028⟩,⟨(R (R Z2805 u102 102) u120 120),Z6861,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z390,(R Z4040 u120 120),(R (R (R Z7496 u44 44) u88 88) u108 108),Z390⟩,⟨(R u26 Z1293 26),(R (R Z5022 u76 76) u102 102),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2189,Z5865,Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R Z6975 u40 40),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4310,Z7601,(R u79 Z648 79)⟩,⟨(R u26 Z1518 26),Z5166,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R Z2395 u102 102),(R (R Z6551 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R Z3228 u94 94),(R Z7086 u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R Z7213 u88 88),(R u1 Z39 1)⟩,⟨(R u20 Z926 20),Z4758,(R (R Z7760 u44 44) u108 108),(R u20 Z926 20)⟩,⟨(R Z1869 u108 108),Z5489,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2652,(R (R Z6795 u88 88) u94 94),Z2652,Z2652⟩⟩,⟨⟨Z267,Z3826,(R Z7321 u94 94),Z267⟩,⟨Z1102,(R Z4909 u76 76),Z1102,Z1102⟩,⟨Z2095,(R Z5797 u102 102),Z2095,Z2095⟩,⟨Z2881,Z6882,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4088 u76 76) u102 102),(R (R Z7519 u88 88) u94 94),(R u65 Z440 65)⟩,⟨(R u26 Z1311 26),(R Z5046 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2318,Z6035,Z2318,Z2318⟩,⟨Z3106,Z7000,Z3106,Z3106⟩⟩,⟨⟨Z696,Z4448,Z7631,Z696⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5189,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6667,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),Z7106,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z87,Z3644,Z7235,Z87⟩,⟨(R u20 Z978 20),Z4797,(R Z7799 u40 40),(R u20 Z978 20)⟩,⟨(R Z1918 u102 102),Z5628,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2706 49),Z6815,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3866,(R (R Z7357 u44 44) u108 108),(R Z297 u102 102)⟩,⟨Z1167,(R Z4946 u76 76),Z1167,Z1167⟩,⟨Z2133,(R (R Z5815 u102 102) u120 120),Z2133,Z2133⟩,⟨(R u113 Z2956 113),(R Z6906 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z503,Z4138,(R Z7544 u88 88),Z503⟩,⟨(R Z1392 u95 95),Z5084,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2349,(R (R Z6151 u44 44) u108 108),Z2349,Z2349⟩,⟨(R u127 Z3151 127),(R (R Z7029 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4510,(R Z7672 u40 40),(R u15 Z727 15)⟩,⟨(R Z1761 u102 102),(R Z5360 u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2525 113),(R Z6724 u40 40),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),Z7136,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3686,Z7264,(R u20 Z158 20)⟩,⟨Z1046,Z4839,(R (R (R Z7826 u40 40) u44 44) u108 108),Z1046⟩,⟨(R Z1948 u40 40),Z5707,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2767,(R Z6838 u94 94),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z344 79),Z3986,Z7396,(R u79 Z344 79)⟩,⟨(R u20 Z1201 20),(R Z4984 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2167,Z5843,Z2167,Z2167⟩,⟨Z3005,(R Z6935 u94 94),Z3005,Z3005⟩⟩,⟨⟨(R Z562 u76 76),Z4262,(R Z7563 u88 88),(R Z562 u76 76)⟩,⟨Z1470,(R Z5148 u102 102),Z1470,Z1470⟩,⟨Z2365,(R (R Z6331 u44 44) u108 108),Z2365,Z2365⟩,⟨Z3198,(R (R Z7048 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z748 79),Z4648,(R Z7708 u94 94),(R u79 Z748 79)⟩,⟨Z1800,Z5395,Z1800,Z1800⟩,⟨(R u49 Z2542 49),Z6746,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3392,(R (R Z7164 u44 44) u108 108),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R (R Z7197 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4741 u76 76),Z7740,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1848,(R Z5464 u102 102),Z1848,Z1848⟩,⟨(R u49 Z2610 49),Z6769,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,Z7291,(R u65 Z227 65)⟩,⟨Z1086,Z4889,Z1086,Z1086⟩,⟨Z2065,Z5781,Z2065,Z2065⟩,⟨(R u63 Z2814 63),(R Z6867 u40 40),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4049 u76 76),(R (R Z7501 u88 88) u94 94),(R Z400 u88 88)⟩,⟨(R u26 Z1297 26),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2229,(R Z5872 u120 120),Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R Z6982 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4332,(R Z7612 u40 40),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5174,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2399 u102 102),(R (R Z6583 u44 44) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3234 63),(R Z7091 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,Z7217,(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R Z4765 u120 120),Z7764,(R Z964 u84 84)⟩,⟨Z1879,Z5493,Z1879,Z1879⟩,⟨(R u20 Z2666 20),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨Z272,Z3830,(R (R Z7338 u44 44) u108 108),Z272⟩,⟨Z1121,(R Z4914 u76 76),Z1121,Z1121⟩,⟨Z2107,(R Z5801 u102 102),Z2107,Z2107⟩,⟨(R Z2885 u40 40),(R Z6887 u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4102 u76 76),(R (R Z7524 u40 40) u88 88),(R u65 Z449 65)⟩,⟨Z1366,(R (R Z5051 u76 76) u120 120),Z1366,Z1366⟩,⟨Z2328,(R Z6073 u40 40),Z2328,Z2328⟩,⟨Z3115,Z7012,Z3115,Z3115⟩⟩,⟨⟨Z706,(R Z4460 u120 120),(R Z7642 u94 94),Z706⟩,⟨Z1712,Z5317,Z1712,Z1712⟩,⟨Z2494,(R (R Z6683 u44 44) u108 108),Z2494,Z2494⟩,⟨(R u127 Z3260 127),Z7117,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,(R (R (R Z7243 u44 44) u94 94) u108 108),(R u65 Z116 65)⟩,⟨(R u20 Z982 20),(R Z4804 u102 102),(R (R Z7810 u44 44) u108 108),(R u20 Z982 20)⟩,⟨Z1923,(R Z5663 u102 102),Z1923,Z1923⟩,⟨(R u113 Z2731 113),Z6819,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3876,(R (R Z7372 u44 44) u108 108),(R u15 Z302 15)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4950 u76 76),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2141,(R Z5820 u120 120),Z2141,Z2141⟩,⟨(R u26 Z2969 26),(R (R Z6912 u44 44) u108 108),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4156 u102 102),(R (R Z7549 u40 40) u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1397 26),(R Z5093 u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2353,Z6175,Z2353,Z2353⟩,⟨(R u127 Z3162 127),Z7034,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4592 u102 102),(R (R Z7680 u44 44) u108 108),(R u15 Z732 15)⟩,⟨Z1770,Z5380,Z1770,Z1770⟩,⟨(R u113 Z2529 113),Z6729,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,Z7148,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z174,Z3703,Z7270,Z174⟩,⟨Z1053,(R Z4859 u102 102),(R Z7831 u40 40),Z1053⟩,⟨Z1990,(R Z5756 u102 102),Z1990,Z1990⟩,⟨Z2775,Z6842,Z2775,Z2775⟩⟩,⟨⟨Z354,Z4002,(R (R Z7418 u44 44) u108 108),Z354⟩,⟨(R u26 Z1239 26),(R Z4990 u76 76),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2171,Z5849,Z2171,Z2171⟩,⟨(R Z3014 u90 90),(R Z6947 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4280 u102 102),(R Z7567 u94 94),(R Z588 u44 44)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5152,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2369,(R Z6379 u88 88),Z2369,Z2369⟩,⟨Z3203,Z7056,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z759 15),Z4692,(R (R Z7715 u40 40) u94 94),(R u15 Z759 15)⟩,⟨Z1810,Z5402,Z1810,Z1810⟩,⟨(R u49 Z2547 49),Z6751,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,Z7170,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3517,(R Z7203 u88 88),(R u65 Z28 65)⟩,⟨(R u26 (R u20 Z875 20) 26),(R Z4745 u76 76),Z7746,(R u26 (R u20 Z875 20) 26)⟩,⟨Z1856,(R Z5477 u102 102),Z1856,Z1856⟩,⟨(R u113 Z2624 113),Z6775,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3765,(R (R Z7309 u88 88) u94 94),(R u65 Z238 65)⟩,⟨Z1090,Z4894,Z1090,Z1090⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5786 u120 120),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u127 Z2847 127),(R (R Z6874 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4057 u76 76),(R Z7510 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1301 26),(R (R Z5033 u76 76) u120 120),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2237 u108 108),Z5995,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3092 u44 44),(R Z6989 u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z688,Z4354,(R Z7617 u40 40),Z688⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5178,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6615,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),Z7095,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R (R Z7222 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z969,Z4787,(R Z7769 u40 40),Z969⟩,⟨Z1893,Z5504,Z1893,Z1893⟩,⟨(R Z2694 u120 120),(R Z6805 u88 88),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z281,Z3848,(R Z7343 u94 94),Z281⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z4918 u76 76) u120 120),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2112,(R Z5806 u102 102),Z2112,Z2112⟩,⟨(R u49 Z2932 49),(R (R Z6896 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,(R (R Z4110 u76 76) u120 120),(R Z7528 u88 88),Z459⟩,⟨Z1375,(R Z5056 u76 76),Z1375,Z1375⟩,⟨Z2338,Z6103,Z2338,Z2338⟩,⟨(R Z3121 u108 108),(R (R (R Z7017 u40 40) u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z715,(R Z4480 u102 102),Z7648,Z715⟩,⟨Z1735,(R Z5324 u120 120),Z1735,Z1735⟩,⟨(R Z2505 u108 108),Z6703,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3266 63),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R Z7247 u94 94),(R u65 Z127 65)⟩,⟨(R u20 Z986 20),Z4809,Z7816,(R u20 Z986 20)⟩,⟨Z1932,(R Z5672 u102 102),Z1932,Z1932⟩,⟨(R u113 Z2739 113),Z6825,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3880,(R Z7380 u40 40),(R u15 Z320 15)⟩,⟨Z1185,(R (R Z4957 u76 76) u102 102),Z1185,Z1185⟩,⟨Z2145,Z5828,Z2145,Z2145⟩,⟨(R u26 Z2981 26),Z6920,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z518 15),Z4173,(R Z7553 u88 88),(R u15 Z518 15)⟩,⟨(R u26 (R u20 Z1408 20) 26),Z5101,(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨Z2357,(R Z6207 u40 40),Z2357,Z2357⟩,⟨(R u127 Z3166 127),(R Z7039 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4606 u102 102),(R Z7689 u94 94),(R u15 Z738 15)⟩,⟨Z1787,(R Z5385 u102 102),Z1787,Z1787⟩,⟨(R u113 Z2533 113),(R Z6734 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3323,(R (R (R Z7153 u40 40) u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3722,(R Z7276 u40 40),(R Z190 u84 84)⟩,⟨Z1074,Z4866,Z7837,Z1074⟩,⟨Z2006,(R Z5760 u102 102),Z2006,Z2006⟩,⟨Z2779,Z6846,Z2779,Z2779⟩⟩,⟨⟨(R Z375 u40 40),(R Z4016 u102 102),(R Z7442 u94 94),(R Z375 u40 40)⟩,⟨(R Z1283 u90 90),(R (R Z4999 u76 76) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2181,Z5853,Z2181,Z2181⟩,⟨Z3018,(R (R Z6952 u40 40) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z618,Z4294,(R (R Z7581 u40 40) u94 94),Z618⟩,⟨(R Z1499 u95 95),(R Z5157 u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2378,(R (R Z6431 u44 44) u108 108),Z2378,Z2378⟩,⟨Z3214,(R Z7061 u40 40),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z765 15),Z4708,(R (R (R Z7723 u44 44) u94 94) u108 108),(R u15 Z765 15)⟩,⟨Z1815,(R Z5409 u120 120),Z1815,Z1815⟩,⟨(R u113 Z2568 113),Z6756,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3433,Z7176,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R (R Z7183 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4726 u120 120),(R Z7729 u94 94),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1828,(R Z5415 u120 120),Z1828,Z1828⟩,⟨(R u113 Z2573 113),Z6762,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3742,(R (R Z7284 u44 44) u108 108),(R u1 Z200 1)⟩,⟨Z1079,(R Z4872 u102 102),(R (R Z7846 u44 44) u108 108),Z1079⟩,⟨Z2024,Z5773,Z2024,Z2024⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6856 u40 40),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z380,Z4034,(R Z7491 u88 88),Z380⟩,⟨(R u26 Z1290 26),(R Z5017 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2186 u108 108),Z5862,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3049 127),(R Z6958 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4304 u120 120),(R (R Z7592 u44 44) u108 108),(R u79 Z645 79)⟩,⟨Z1509,(R Z5163 u102 102),Z1509,Z1509⟩,⟨Z2387,(R (R (R Z6515 u44 44) u94 94) u108 108),Z2387,Z2387⟩,⟨(R Z3225 u94 94),(R Z7083 u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3533,(R (R (R Z7210 u44 44) u88 88) u108 108),(R u65 Z34 65)⟩,⟨Z917,(R Z4750 u76 76),(R Z7752 u40 40),Z917⟩,⟨(R Z1866 u108 108),Z5484,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2636 113),Z6790,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z261,Z3814,(R Z7317 u88 88),Z261⟩,⟨Z1095,(R Z4905 u76 76),Z1095,Z1095⟩,⟨Z2089,(R Z5791 u102 102),Z2089,Z2089⟩,⟨Z2860,Z6879,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z426 1),(R Z4072 u76 76),(R (R (R Z7515 u40 40) u88 88) u94 94),(R u1 Z426 1)⟩,⟨(R u26 Z1306 26),(R Z5040 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2300,Z6023,Z2300,Z2300⟩,⟨(R Z3097 u44 44),Z6997,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z693,(R Z4436 u102 102),(R (R Z7625 u44 44) u108 108),Z693⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5186,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6655 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),Z7101,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R Z7227 u94 94),(R u65 Z69 65)⟩,⟨(R u20 Z975 20),Z4794,(R (R Z7788 u44 44) u108 108),(R u20 Z975 20)⟩,⟨Z1912,(R Z5621 u102 102),Z1912,Z1912⟩,⟨(R (R Z2699 u84 84) u120 120),(R Z6811 u40 40),(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩⟩,⟨⟨Z294,Z3861,(R Z7351 u94 94),Z294⟩,⟨Z1151,(R (R Z4943 u76 76) u102 102),Z1151,Z1151⟩,⟨Z2122,(R Z5812 u102 102),Z2122,Z2122⟩,⟨(R u113 Z2952 113),(R Z6903 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u26 Z478 26),Z4126,(R (R Z7539 u40 40) u88 88),(R u26 Z478 26)⟩,⟨(R Z1388 u95 95),Z5080,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2345,Z6135,Z2345,Z2345⟩,⟨(R u63 Z3128 63),(R (R Z7022 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4498,Z7665,(R Z722 u94 94)⟩,⟨Z1758,Z5346,Z1758,Z1758⟩,⟨(R u49 Z2521 49),Z6718,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3291 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z141,Z3680,Z7255,Z141⟩,⟨(R u20 Z995 20),Z4831,(R (R (R Z7823 u40 40) u44 44) u108 108),(R u20 Z995 20)⟩,⟨Z1943,Z5683,Z1943,Z1943⟩,⟨Z2753,(R Z6835 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z340 79),(R Z3974 u76 76),(R (R Z7391 u44 44) u108 108),(R u79 Z340 79)⟩,⟨(R u20 Z1194 20),(R Z4964 u76 76),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2156,Z5838,Z2156,Z2156⟩,⟨Z2997,Z6930,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z555 79),Z4184,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u79 Z555 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5128,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2362,(R (R Z6275 u44 44) u108 108),Z2362,Z2362⟩,⟨Z3195,Z7044,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z744 79),(R Z4620 u102 102),(R Z7696 u94 94),(R u79 Z744 79)⟩,⟨Z1797,Z5390,Z1797,Z1797⟩,⟨(R u113 Z2538 113),(R (R Z6743 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3372,(R (R Z7158 u44 44) u108 108),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,Z7187,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4736 u76 76),Z7733,(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5441,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2577 113),Z6766,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,Z7288,(R u65 Z221 65)⟩,⟨Z1083,Z4877,Z7850,Z1083⟩,⟨Z2029,Z5778,Z2029,Z2029⟩,⟨Z2806,Z6862,Z2806,Z2806⟩⟩,⟨⟨Z392,Z4044,(R Z7498 u88 88),Z392⟩,⟨(R u26 Z1294 26),(R (R Z5023 u76 76) u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2212 u44 44),(R Z5869 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3057 127),(R (R Z6977 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4312,Z7604,(R u79 Z656 79)⟩,⟨(R u26 Z1519 26),Z5168,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2396 u102 102),Z6555,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R Z3229 u94 94),(R Z7087 u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R Z7214 u88 88),(R u1 Z40 1)⟩,⟨Z960,(R Z4759 u102 102),(R (R Z7761 u44 44) u108 108),Z960⟩,⟨(R Z1870 u108 108),Z5490,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u20 Z2656 20),(R Z6796 u88 88),(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨Z269,Z3827,Z7324,Z269⟩,⟨Z1108,(R Z4911 u76 76),Z1108,Z1108⟩,⟨Z2102,(R Z5798 u102 102),Z2102,Z2102⟩,⟨(R Z2882 u40 40),Z6883,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4092 u76 76),(R (R Z7520 u88 88) u94 94),(R u65 Z441 65)⟩,⟨(R u26 Z1314 26),(R Z5047 u76 76),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2319,Z6039,Z2319,Z2319⟩,⟨Z3108,(R Z7002 u40 40),Z3108,Z3108⟩⟩,⟨⟨Z697,Z4450,(R (R Z7636 u40 40) u94 94),Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5190 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2477 u44 44),(R (R Z6675 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3253 127),(R Z7107 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,Z7236,(R u1 Z92 1)⟩,⟨(R u20 Z979 20),Z4798,(R Z7801 u40 40),(R u20 Z979 20)⟩,⟨(R Z1919 u102 102),(R Z5635 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2707 49),Z6816,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3873,Z7359,(R Z298 u102 102)⟩,⟨Z1168,(R Z4947 u76 76),Z1168,Z1168⟩,⟨Z2134,(R Z5816 u102 102),Z2134,Z2134⟩,⟨(R u113 Z2958 113),Z6907,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4140,(R Z7545 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1393 u95 95),(R Z5085 u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2350,Z6155,Z2350,Z2350⟩,⟨(R u127 Z3152 127),(R (R Z7030 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4512,(R (R Z7673 u44 44) u108 108),(R u15 Z728 15)⟩,⟨Z1762,Z5361,Z1762,Z1762⟩,⟨(R u113 Z2526 113),(R (R Z6726 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7140 u44 44) u108 108),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨Z159,Z3697,(R (R Z7267 u44 44) u108 108),Z159⟩,⟨Z1048,(R Z4840 u102 102),(R Z7828 u40 40),Z1048⟩,⟨(R Z1950 u40 40),(R Z5753 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2768,Z6839,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z346 79),Z3988,(R (R Z7400 u88 88) u94 94),(R u79 Z346 79)⟩,⟨Z1235,(R Z4987 u76 76),Z1235,Z1235⟩,⟨Z2168,(R Z5844 u120 120),Z2168,Z2168⟩,⟨Z3008,(R Z6939 u40 40),Z3008,Z3008⟩⟩,⟨⟨Z579,Z4264,(R Z7564 u88 88),Z579⟩,⟨Z1471,Z5149,Z1471,Z1471⟩,⟨Z2366,(R (R Z6359 u88 88) u94 94),Z2366,Z2366⟩,⟨Z3199,Z7050,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z750 79),Z4652,(R Z7710 u94 94),(R u79 Z750 79)⟩,⟨Z1801,Z5398,Z1801,Z1801⟩,⟨(R u49 Z2543 49),Z6747,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3393,(R (R Z7165 u44 44) u108 108),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z7200,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4742 u76 76) u102 102),(R Z7741 u40 40),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1850,Z5466,Z1850,Z1850⟩,⟨(R u113 Z2621 113),Z6771,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R Z7296 u94 94),(R u65 Z232 65)⟩,⟨Z1087,Z4890,Z1087,Z1087⟩,⟨Z2074,(R Z5783 u120 120),Z2074,Z2074⟩,⟨(R u63 Z2815 63),(R Z6868 u40 40),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z401,(R Z4050 u76 76),(R (R Z7505 u40 40) u88 88),Z401⟩,⟨(R u26 Z1298 26),(R (R Z5027 u76 76) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2230,Z5959,Z2230,Z2230⟩,⟨Z3068,(R Z6984 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z660 79),(R Z4334 u102 102),(R (R (R Z7613 u40 40) u44 44) u108 108),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5175 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2400 u102 102),Z6595,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3235 63),(R Z7092 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z7218,(R u1 Z45 1)⟩,⟨(R Z965 u84 84),Z4766,Z7766,(R Z965 u84 84)⟩,⟨Z1880,Z5495,Z1880,Z1880⟩,⟨(R u20 Z2667 20),(R Z6802 u88 88),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨Z273,Z3831,Z7340,Z273⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4915 u76 76),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2108,(R Z5802 u102 102),Z2108,Z2108⟩,⟨Z2912,Z6891,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z450 65),(R Z4104 u76 76),(R Z7525 u88 88),(R u65 Z450 65)⟩,⟨Z1369,(R Z5052 u76 76),Z1369,Z1369⟩,⟨Z2329,(R (R Z6083 u44 44) u108 108),Z2329,Z2329⟩,⟨(R Z3118 u108 108),Z7014,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z708,Z4464,Z7644,Z708⟩,⟨Z1723,(R Z5318 u102 102),Z1723,Z1723⟩,⟨Z2495,(R (R Z6687 u44 44) u108 108),Z2495,Z2495⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7118 u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3658,(R Z7244 u94 94),(R u65 Z117 65)⟩,⟨(R u20 Z983 20),Z4805,(R (R Z7811 u44 44) u108 108),(R u20 Z983 20)⟩,⟨Z1929,(R Z5669 u120 120),Z1929,Z1929⟩,⟨(R u113 Z2732 113),Z6821,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3877,Z7374,(R u15 Z305 15)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4951 u76 76),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2142,Z5823,Z2142,Z2142⟩,⟨(R u26 Z2972 26),Z6914,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z510 u90 90),Z4160,(R (R Z7550 u40 40) u88 88),(R Z510 u90 90)⟩,⟨(R u26 Z1398 26),Z5095,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2354,(R Z6179 u88 88),Z2354,Z2354⟩,⟨(R u127 Z3163 127),Z7036,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4596 u102 102),(R (R Z7681 u44 44) u108 108),(R u15 Z734 15)⟩,⟨Z1771,(R Z5382 u102 102),Z1771,Z1771⟩,⟨(R u113 Z2530 113),Z6730,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,Z7149,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z180,Z3708,Z7271,Z180⟩,⟨Z1057,Z4861,(R Z7832 u40 40),Z1057⟩,⟨(R Z2001 u40 40),(R Z5757 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2776,(R (R Z6843 u44 44) u108 108),Z2776,Z2776⟩⟩,⟨⟨Z356,Z4004,(R (R Z7429 u44 44) u108 108),Z356⟩,⟨Z1273,(R (R Z4993 u76 76) u102 102),Z1273,Z1273⟩,⟨Z2172,(R Z5850 u120 120),Z2172,Z2172⟩,⟨(R Z3015 u90 90),(R (R Z6948 u88 88) u94 94),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z589 u44 44),Z4284,(R (R Z7573 u44 44) u108 108),(R Z589 u44 44)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5153,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2370,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2370,Z2370⟩,⟨Z3208,(R Z7057 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z760 15),Z4696,(R (R Z7716 u40 40) u94 94),(R u15 Z760 15)⟩,⟨Z1812,Z5404,Z1812,Z1812⟩,⟨(R u49 Z2548 49),Z6752,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3399,Z7171,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3524,(R (R Z7204 u88 88) u94 94),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4746 u76 76),Z7747,(R (R Z911 u84 84) u90 90)⟩,⟨Z1857,(R (R Z5478 u102 102) u120 120),Z1857,Z1857⟩,⟨(R u113 Z2632 113),Z6776,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,(R Z7310 u88 88),(R u65 Z239 65)⟩,⟨Z1091,(R Z4898 u120 120),Z1091,Z1091⟩,⟨(R Z2081 u120 120),(R Z5787 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 Z2849 127),(R (R Z6875 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z406,(R Z4058 u76 76),(R Z7511 u88 88),Z406⟩,⟨(R u26 Z1302 26),(R Z5034 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2238 u108 108),Z6007,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3093,(R Z6990 u94 94),Z3093,Z3093⟩⟩,⟨⟨Z689,(R Z4358 u120 120),(R (R Z7618 u44 44) u108 108),Z689⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z5179,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6623,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7096 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,Z7223,(R u65 Z65 65)⟩,⟨(R u20 Z971 20),Z4789,(R Z7776 u40 40),(R u20 Z971 20)⟩,⟨Z1894,Z5505,Z1894,Z1894⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z6807 u94 94),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨Z284,Z3854,(R Z7345 u94 94),Z284⟩,⟨(R Z1127 u94 94),(R Z4919 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2113,(R Z5807 u102 102),Z2113,Z2113⟩,⟨(R u113 Z2940 113),Z6897,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4112 u76 76) u120 120),(R Z7529 u88 88),(R u26 Z471 26)⟩,⟨Z1376,Z5073,Z1376,Z1376⟩,⟨Z2339,Z6107,Z2339,Z2339⟩,⟨(R Z3122 u108 108),(R Z7018 u40 40),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z718 u94 94),Z4484,Z7650,(R Z718 u94 94)⟩,⟨Z1736,Z5325,Z1736,Z1736⟩,⟨(R u49 Z2510 49),Z6713,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R Z7124 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3666,Z7249,(R u65 Z128 65)⟩,⟨(R u20 Z987 20),(R Z4810 u120 120),Z7817,(R u20 Z987 20)⟩,⟨Z1933,(R Z5676 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2743 113),Z6826,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3881,(R Z7381 u40 40),(R u79 Z328 79)⟩,⟨Z1186,(R Z4958 u76 76),Z1186,Z1186⟩,⟨Z2146,(R Z5832 u120 120),Z2146,Z2146⟩,⟨(R u26 Z2984 26),(R Z6921 u94 94),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z519 15),Z4174,(R Z7556 u88 88),(R u15 Z519 15)⟩,⟨(R u26 (R u20 Z1409 20) 26),(R Z5118 u102 102),(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨Z2358,Z6211,Z2358,Z2358⟩,⟨Z3175,Z7040,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z739 15),(R Z4608 u102 102),(R (R (R Z7692 u44 44) u94 94) u108 108),(R u15 Z739 15)⟩,⟨Z1788,(R Z5386 u102 102),Z1788,Z1788⟩,⟨(R u113 Z2534 113),Z6735,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R Z7154 u40 40),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3733,(R Z7277 u40 40),(R (R Z191 u76 76) u84 84)⟩,⟨Z1075,Z4867,Z7841,Z1075⟩,⟨Z2007,Z5762,Z2007,Z2007⟩,⟨Z2788,Z6847,Z2788,Z2788⟩⟩,⟨⟨(R Z376 u40 40),Z4020,(R Z7472 u40 40),(R Z376 u40 40)⟩,⟨(R Z1285 u90 90),(R Z5000 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2182,(R Z5854 u120 120),Z2182,Z2182⟩,⟨(R u63 Z3024 63),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4296,(R (R (R Z7583 u44 44) u94 94) u108 108),(R u15 Z621 15)⟩,⟨(R u26 Z1505 26),(R Z5158 u102 102),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2380,(R (R Z6475 u44 44) u108 108),Z2380,Z2380⟩,⟨Z3215,(R (R Z7063 u44 44) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z767 15),(R Z4712 u120 120),(R (R (R Z7724 u44 44) u94 94) u108 108),(R u15 Z767 15)⟩,⟨Z1817,Z5411,Z1817,Z1817⟩,⟨(R u113 Z2569 113),(R Z6757 u40 40),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3434,(R Z7177 u94 94),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3451,Z7184,(R u1 Z18 1)⟩,⟨(R u79 Z793 79),Z4732,(R Z7730 u94 94),(R u79 Z793 79)⟩,⟨Z1834,(R Z5416 u120 120),Z1834,Z1834⟩,⟨(R u113 Z2574 113),Z6763,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3745,(R (R Z7285 u44 44) u108 108),(R u1 Z201 1)⟩,⟨Z1080,(R (R Z4873 u102 102) u120 120),(R (R Z7847 u44 44) u108 108),Z1080⟩,⟨Z2025,Z5774,Z2025,Z2025⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z6858 u44 44) u108 108),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z383,Z4036,(R Z7493 u88 88),Z383⟩,⟨(R u26 Z1291 26),(R (R Z5018 u76 76) u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2187,(R Z5863 u120 120),Z2187,Z2187⟩,⟨(R u127 Z3050 127),Z6972,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4306,Z7596,(R u79 Z646 79)⟩,⟨Z1510,(R Z5164 u102 102),Z1510,Z1510⟩,⟨Z2390,(R Z6519 u94 94),Z2390,Z2390⟩,⟨(R Z3226 u94 94),(R (R Z7084 u88 88) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨Z35,Z3536,(R Z7211 u88 88),Z35⟩,⟨(R u20 Z922 20),Z4752,(R (R Z7754 u44 44) u108 108),(R u20 Z922 20)⟩,⟨Z1867,(R Z5485 u120 120),Z1867,Z1867⟩,⟨Z2645,(R Z6793 u88 88),Z2645,Z2645⟩⟩,⟨⟨Z262,Z3817,(R Z7319 u88 88),Z262⟩,⟨Z1096,(R Z4906 u76 76),Z1096,Z1096⟩,⟨Z2090,(R Z5792 u102 102),Z2090,Z2090⟩,⟨Z2872,Z6880,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z434 65),(R Z4076 u76 76),(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R u65 Z434 65)⟩,⟨(R u26 Z1307 26),(R Z5041 u76 76),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2312,Z6025,Z2312,Z2312⟩,⟨Z3099,Z6998,Z3099,Z3099⟩⟩,⟨⟨Z694,Z4440,(R (R Z7626 u44 44) u108 108),Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5187 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2454,Z6659,Z2454,Z2454⟩,⟨(R u127 Z3249 127),(R (R Z7102 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R Z7231 u40 40),(R u65 Z70 65)⟩,⟨(R u20 Z976 20),Z4795,Z7795,(R u20 Z976 20)⟩,⟨Z1913,(R (R Z5622 u102 102) u120 120),Z1913,Z1913⟩,⟨Z2700,Z6812,Z2700,Z2700⟩⟩,⟨⟨(R Z295 u102 102),Z3862,Z7354,(R Z295 u102 102)⟩,⟨Z1153,(R Z4944 u76 76),Z1153,Z1153⟩,⟨Z2125,(R Z5813 u102 102),Z2125,Z2125⟩,⟨(R u113 Z2953 113),Z6904,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z481,Z4128,(R (R (R Z7541 u44 44) u88 88) u108 108),Z481⟩,⟨(R Z1389 u95 95),Z5081,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2347,Z6139,Z2347,Z2347⟩,⟨(R u63 Z3136 63),(R (R Z7027 u44 44) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4502 u120 120),(R (R (R Z7668 u40 40) u44 44) u108 108),(R Z723 u94 94)⟩,⟨(R Z1759 u102 102),(R Z5349 u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2522 49),(R Z6720 u94 94),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3293 127),Z7133,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z146,Z3682,Z7256,Z146⟩,⟨Z1023,(R Z4835 u120 120),(R (R (R Z7824 u40 40) u44 44) u108 108),Z1023⟩,⟨Z1944,(R Z5690 u120 120),Z1944,Z1944⟩,⟨Z2756,(R Z6836 u94 94),Z2756,Z2756⟩⟩,⟨⟨(R u79 Z341 79),(R Z3976 u76 76),Z7392,(R u79 Z341 79)⟩,⟨(R u20 Z1195 20),(R Z4965 u76 76),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z2159 u44 44),Z5839,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3002,Z6931,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z556 79),Z4188,(R Z7561 u88 88),(R u79 Z556 79)⟩,⟨Z1447,(R Z5129 u102 102),Z1447,Z1447⟩,⟨Z2363,Z6319,Z2363,Z2363⟩,⟨Z3196,Z7045,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z746 79),Z4634,(R (R (R Z7700 u44 44) u94 94) u108 108),(R u79 Z746 79)⟩,⟨Z1798,Z5391,Z1798,Z1798⟩,⟨(R u113 Z2540 113),Z6744,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3375,Z7162,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R Z7188 u88 88),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4738 u76 76),(R Z7734 u40 40),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1845,Z5442,Z1845,Z1845⟩,⟨Z2593,Z6767,Z2593,Z2593⟩⟩,⟨⟨(R u65 Z225 65),Z3759,Z7289,(R u65 Z225 65)⟩,⟨Z1084,(R Z4886 u120 120),Z7851,Z1084⟩,⟨Z2061,Z5779,Z2061,Z2061⟩,⟨(R u63 Z2808 63),(R (R (R Z6864 u40 40) u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z394,Z4046,(R Z7499 u88 88),Z394⟩,⟨(R u26 Z1295 26),(R (R Z5024 u76 76) u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2214 u44 44),(R Z5870 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3061 127),Z6978,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4318,(R (R Z7607 u44 44) u108 108),(R u79 Z657 79)⟩,⟨Z1520,Z5172,Z1520,Z1520⟩,⟨Z2397,Z6563,Z2397,Z2397⟩,⟨(R u63 Z3232 63),(R (R Z7088 u40 40) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,Z7215,(R u1 Z41 1)⟩,⟨Z961,Z4761,(R (R Z7762 u44 44) u108 108),Z961⟩,⟨Z1871,(R Z5491 u120 120),Z1871,Z1871⟩,⟨Z2664,(R Z6798 u88 88),Z2664,Z2664⟩⟩,⟨⟨Z270,Z3828,Z7329,Z270⟩,⟨Z1109,(R (R Z4912 u76 76) u102 102),Z1109,Z1109⟩,⟨Z2104,(R (R Z5799 u102 102) u120 120),Z2104,Z2104⟩,⟨(R Z2883 u40 40),Z6884,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4098 u76 76),(R (R Z7521 u88 88) u94 94),(R u65 Z446 65)⟩,⟨Z1341,(R (R Z5048 u76 76) u120 120),Z1341,Z1341⟩,⟨Z2326,Z6043,Z2326,Z2326⟩,⟨Z3110,(R Z7009 u40 40),Z3110,Z3110⟩⟩,⟨⟨Z702,Z4454,(R (R (R Z7638 u44 44) u94 94) u108 108),Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5191 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2478 u40 40),(R (R Z6677 u44 44) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3254 127),(R Z7111 u40 40),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,Z7237,(R u1 Z104 1)⟩,⟨(R u20 Z980 20),Z4800,(R (R Z7808 u44 44) u108 108),(R u20 Z980 20)⟩,⟨(R Z1920 u102 102),(R Z5650 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2719 49),Z6817,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3874,Z7361,(R Z299 u102 102)⟩,⟨Z1174,(R Z4948 u76 76),Z1174,Z1174⟩,⟨Z2135,Z5817,Z2135,Z2135⟩,⟨Z2961,Z6909,Z2961,Z2961⟩⟩,⟨⟨(R Z507 u76 76),Z4142,(R (R (R (R Z7547 u40 40) u44 44) u88 88) u108 108),(R Z507 u76 76)⟩,⟨Z1394,Z5086,Z1394,Z1394⟩,⟨Z2351,Z6163,Z2351,Z2351⟩,⟨(R u127 Z3153 127),Z7032,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4574,(R (R Z7678 u44 44) u108 108),(R u15 Z730 15)⟩,⟨(R Z1763 u102 102),(R Z5373 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2527 113),Z6727,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7144,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3699,Z7268,(R u20 Z160 20)⟩,⟨Z1051,Z4842,(R Z7829 u40 40),Z1051⟩,⟨Z1977,(R Z5754 u102 102),Z1977,Z1977⟩,⟨Z2769,Z6840,Z2769,Z2769⟩⟩,⟨⟨Z349,Z3990,(R (R (R Z7406 u44 44) u88 88) u108 108),Z349⟩,⟨(R u26 Z1236 26),(R (R Z4988 u76 76) u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2169,Z5846,Z2169,Z2169⟩,⟨Z3012,Z6944,Z3012,Z3012⟩⟩,⟨⟨Z586,Z4266,(R Z7565 u88 88),Z586⟩,⟨Z1490,Z5150,Z1490,Z1490⟩,⟨Z2367,(R Z6363 u88 88),Z2367,Z2367⟩,⟨Z3200,Z7052,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z751 79),Z4668,(R (R (R (R Z7713 u40 40) u44 44) u94 94) u108 108),(R u79 Z751 79)⟩,⟨Z1808,(R Z5400 u120 120),Z1808,Z1808⟩,⟨(R u49 Z2544 49),Z6748,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3394,(R (R Z7166 u44 44) u108 108),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,Z7201,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4743 u76 76),(R (R Z7743 u44 44) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1851,(R Z5470 u120 120),Z1851,Z1851⟩,⟨(R u113 Z2622 113),Z6773,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,Z7304,(R u65 Z233 65)⟩,⟨Z1088,(R Z4891 u120 120),Z1088,Z1088⟩,⟨(R (R Z2077 u102 102) u120 120),Z5784,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u63 Z2826 63),Z6870,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4051 u76 76),(R (R (R Z7507 u44 44) u88 88) u108 108),(R Z403 u88 88)⟩,⟨(R u26 Z1299 26),(R (R Z5028 u76 76) u102 102),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2235,(R Z5975 u88 88),Z2235,Z2235⟩,⟨Z3071,(R (R Z6985 u40 40) u94 94),Z3071,Z3071⟩⟩,⟨⟨Z671,Z4346,(R Z7614 u40 40),Z671⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),Z5176,(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6607,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7093 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,Z7219,(R u65 Z62 65)⟩,⟨(R Z966 u84 84),Z4784,Z7767,(R Z966 u84 84)⟩,⟨Z1885,(R Z5496 u120 120),Z1885,Z1885⟩,⟨Z2681,(R Z6803 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z275,Z3832,Z7341,Z275⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z4916 u76 76),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2109,(R Z5803 u102 102),Z2109,Z2109⟩,⟨(R u49 Z2920 49),Z6893,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4106 u76 76),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u65 Z452 65)⟩,⟨Z1370,(R (R Z5054 u76 76) u120 120),Z1370,Z1370⟩,⟨Z2330,Z6087,Z2330,Z2330⟩,⟨Z3119,Z7015,Z3119,Z3119⟩⟩,⟨⟨Z710,Z4466,(R Z7645 u40 40),Z710⟩,⟨Z1733,Z5320,Z1733,Z1733⟩,⟨(R Z2502 u108 108),Z6693,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3264,(R Z7120 u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3660,(R Z7245 u94 94),(R u65 Z118 65)⟩,⟨(R u20 Z984 20),Z4806,Z7813,(R u20 Z984 20)⟩,⟨Z1930,Z5670,Z1930,Z1930⟩,⟨(R u113 Z2733 113),(R Z6822 u40 40),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3878,Z7376,(R u15 Z308 15)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4953 u76 76),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2143,Z5824,Z2143,Z2143⟩,⟨Z2977,Z6915,Z2977,Z2977⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4168,(R (R Z7551 u40 40) u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨(R u20 Z1402 20),(R Z5099 u120 120),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2355,Z6195,Z2355,Z2355⟩,⟨(R u127 Z3164 127),Z7037,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4600 u102 102),Z7683,(R u15 Z735 15)⟩,⟨Z1782,(R Z5383 u102 102),Z1782,Z1782⟩,⟨(R u113 Z2531 113),Z6731,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3321,Z7150,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3710,(R (R (R Z7273 u40 40) u44 44) u108 108),(R (R Z188 u76 76) u84 84)⟩,⟨Z1058,Z4864,(R (R Z7834 u44 44) u108 108),Z1058⟩,⟨(R Z2002 u40 40),(R (R Z5758 u102 102) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2777,Z6844,Z2777,Z2777⟩⟩,⟨⟨Z359,Z4012,(R (R Z7437 u40 40) u94 94),Z359⟩,⟨Z1280,(R Z4995 u76 76),Z1280,Z1280⟩,⟨Z2179,(R Z5851 u120 120),Z2179,Z2179⟩,⟨(R Z3016 u90 90),(R Z6949 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z590 u44 44),Z4290,Z7577,(R Z590 u44 44)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5154 u120 120),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2375,(R Z6387 u88 88),Z2375,Z2375⟩,⟨Z3209,Z7058,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z762 15),(R Z4698 u120 120),(R (R Z7717 u40 40) u94 94),(R u15 Z762 15)⟩,⟨Z1813,(R Z5405 u120 120),Z1813,Z1813⟩,⟨(R u49 Z2549 49),(R Z6753 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,(R Z7174 u88 88),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3525,(R Z7205 u88 88),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4747 u76 76),(R (R (R Z7749 u40 40) u44 44) u108 108),(R (R Z912 u84 84) u90 90)⟩,⟨Z1860,(R Z5479 u102 102),Z1860,Z1860⟩,⟨(R u113 Z2633 113),Z6777,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z244,Z3774,(R (R Z7313 u40 40) u88 88),Z244⟩,⟨Z1092,(R Z4901 u120 120),Z1092,Z1092⟩,⟨(R (R Z2082 u102 102) u120 120),Z5788,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u127 Z2850 127),(R (R Z6876 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4059 u76 76),(R (R Z7512 u88 88) u94 94),(R u1 Z411 1)⟩,⟨(R u26 Z1303 26),(R Z5037 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2240 u108 108),(R (R Z6011 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3094 u44 44),Z6993,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z690,Z4362,Z7622,Z690⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5180 u120 120),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6631 u40 40),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3242 63),Z7097,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,Z7224,(R u65 Z66 65)⟩,⟨(R u20 Z972 20),(R Z4790 u102 102),(R (R (R Z7777 u40 40) u44 44) u108 108),(R u20 Z972 20)⟩,⟨Z1896,(R Z5506 u120 120),Z1896,Z1896⟩,⟨(R (R Z2696 u84 84) u120 120),Z6808,(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩⟩,⟨⟨Z285,Z3858,(R (R Z7346 u40 40) u94 94),Z285⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z4937 u76 76),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2115,(R (R Z5808 u102 102) u120 120),Z2115,Z2115⟩,⟨(R u113 Z2943 113),Z6899,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z472,(R Z4114 u76 76),(R Z7530 u88 88),Z472⟩,⟨Z1377,Z5075,Z1377,Z1377⟩,⟨Z2342,(R Z6115 u88 88),Z2342,Z2342⟩,⟨(R Z3123 u108 108),(R Z7019 u40 40),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z719,Z4488,(R (R Z7655 u44 44) u108 108),Z719⟩,⟨Z1737,Z5326,Z1737,Z1737⟩,⟨(R u49 Z2511 49),Z6714,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R Z7125 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,(R (R Z7252 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u20 Z988 20),Z4811,(R (R (R Z7818 u40 40) u44 44) u108 108),(R u20 Z988 20)⟩,⟨Z1934,(R (R Z5677 u102 102) u120 120),Z1934,Z1934⟩,⟨(R u113 Z2744 113),Z6827,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3883,(R (R Z7388 u44 44) u108 108),(R u79 Z331 79)⟩,⟨(R u20 Z1188 20),(R Z4959 u76 76),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2153,Z5833,Z2153,Z2153⟩,⟨Z2986,Z6922,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z531 15),Z4176,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u15 Z531 15)⟩,⟨(R u26 Z1410 26),Z5120,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2359,(R (R Z6215 u44 44) u108 108),Z2359,Z2359⟩,⟨Z3177,Z7041,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4612 u102 102) u120 120),(R Z7693 u94 94),(R u15 Z741 15)⟩,⟨Z1789,(R (R Z5387 u102 102) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2535 113),Z6736,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,(R Z7155 u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3735,(R (R Z7278 u44 44) u108 108),(R (R Z192 u76 76) u84 84)⟩,⟨Z1076,(R Z4869 u102 102),(R (R Z7843 u44 44) u108 108),Z1076⟩,⟨Z2009,Z5764,Z2009,Z2009⟩,⟨Z2797,(R Z6849 u40 40),Z2797,Z2797⟩⟩,⟨⟨(R Z377 u40 40),Z4024,(R (R Z7481 u44 44) u108 108),(R Z377 u40 40)⟩,⟨(R Z1286 u90 90),(R (R Z5012 u76 76) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2183 u108 108),Z5856,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3025 63),(R Z6955 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4298,(R Z7584 u94 94),(R u15 Z622 15)⟩,⟨(R u26 Z1506 26),(R Z5160 u102 102),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2381,(R (R Z6476 u44 44) u108 108),Z2381,Z2381⟩,⟨Z3217,Z7065,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z786 79),Z4716,(R (R (R Z7725 u44 44) u94 94) u108 108),(R u79 Z786 79)⟩,⟨Z1818,(R Z5412 u120 120),Z1818,Z1818⟩,⟨(R u113 Z2570 113),(R (R Z6759 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3436,Z7178,Z3436,Z3436⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34636 ok34636)
