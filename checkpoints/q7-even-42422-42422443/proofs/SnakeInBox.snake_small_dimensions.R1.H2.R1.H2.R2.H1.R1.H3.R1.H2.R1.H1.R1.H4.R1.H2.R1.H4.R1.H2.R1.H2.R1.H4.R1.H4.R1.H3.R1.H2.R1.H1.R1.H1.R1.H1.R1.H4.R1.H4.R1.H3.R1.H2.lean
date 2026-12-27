import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s31268 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 1062950674377408560) (lf 57349)) (node (lf 22542605918217) (lf 981863891926204432) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510330785941) (lf 981884780365316150) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131093) (lf 9002893888271801679880) (lf 8121131093) (lf 8121131093))) (node (node (lf 11342585993) (lf 13086851100) (lf 134152767569976) (lf 11342585993)) (node (lf 62125695688721) (lf 1008919572671741976) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725718556749) (lf 136347764326476) (lf 68725718556749) (lf 68725718556749)) (node (lf 14020088513050675347548) (lf 9002920912068589207564) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5570453523) (lf 131952334995514) (lf 5570453523) (lf 5570453523)) (node (lf 2105529) (lf 963883575726948380) (lf 2105529) (lf 2105529)) (node (lf 16443580645) (lf 122609640030244) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 8117477200926966628372) (lf 3391773) (lf 3391773))) (node (node (lf 10478164982626875817996) (lf 963849490866077712) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 59928551710733) (lf 954855488301465640) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722662989) (lf 1099000919389798492) (lf 62129722662989) (lf 62129722662989)) (node (lf 3342667) (lf 1098987168514752548) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 89619861815312) (lf 14093533232) (lf 1597579)) (node (lf 57727649128457) (lf 123151744991256) (lf 57727649128457) (lf 57727649128457)) (node (lf 47834326425623) (lf 1008906380411404342) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 666609713886167052) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624369291) (lf 13087244316) (lf 8707908145663846449220) (lf 13624369291)) (node (lf 7852204083) (lf 136347764326424) (lf 7852204083) (lf 7852204083)) (node (lf 1843423) (lf 1008922873085821012) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 882786895388770324) (lf 2056431) (lf 2056431))) (node (node (lf 46731190542357) (lf 1008919577168183374) (lf 46731190542357) (lf 46731190542357)) (node (lf 97926681115943859833552900) (lf 1080983764853276700) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 778288) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 91262686642212) (lf 3162407) (lf 3162407))) (node (node (lf 1319055) (lf 9150341744470226436112) (lf 1319055) (lf 1319055)) (node (lf 8781650092016033906830) (lf 8043600166933097791534) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 7231790284410349322248) (lf 16175194319) (lf 16175194319)) (node (lf 3391835) (lf 1099005860212703268) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000343173) (lf 107213658325016) (lf 107764085456946) (lf 10000343173)) (node (lf 10994520702000933650442) (lf 95661404307480) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 104576584825608357357895706) (lf 1080983764853276730) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710259515496) (lf 1044912086343516172) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5301739535) (lf 819750800632234030) (lf 9003074068540780544074) (lf 5301739535)) (node (lf 135802102669491) (lf 927837185984806940) (lf 135802102669491) (lf 135802102669491)) (node (lf 876647) (lf 666607518017028104) (lf 876647) (lf 876647)) (node (lf 2105585) (lf 9002776801278559600660) (lf 2105585) (lf 2105585))) (node (node (lf 5838921751) (lf 1080987068958376032) (lf 5838921751) (lf 5838921751)) (node (lf 1630405) (lf 783718702461075496) (lf 1630405) (lf 1630405)) (node (lf 16712016103) (lf 14966882372) (lf 16712016103) (lf 16712016103)) (node (lf 3391797) (lf 1098971775351734308) (lf 3391797) (lf 3391797))) (node (node (lf 15100813457) (lf 8264961079325340647440) (lf 15100813457) (lf 15100813457)) (node (lf 102157552558725185994768402) (lf 1080959575597350958) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192107241) (lf 1098953083654012936) (lf 132507192107241) (lf 132507192107241)) (node (lf 3178857) (lf 108862791794726) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208417415) (lf 123156241842200) (lf 8707908135768241799218) (lf 11208417415)) (node (lf 61026184060971) (lf 113254932627480) (lf 61026184060971) (lf 61026184060971)) (node (lf 1810525) (lf 1080980466318344268) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 7231925394598193938444) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 26939175837705) (lf 954870335600754742) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825541145) (lf 100063880069148) (lf 3825541145) (lf 3825541145)) (node (lf 1990851) (lf 1099000913752653832) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 97866467393556) (lf 3326217) (lf 3326217))) (node (node (lf 10330428900450345582600) (lf 79169937670160) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 99740291179273090748661770) (lf 1116985074618155048) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255266891) (lf 14966997074) (lf 8255266891) (lf 8255266891)) (node (lf 3178821) (lf 1044932977064558628) (lf 3178821) (lf 3178821))) (node (node (lf 88859811120682653817520134) (lf 1116971880478769168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1744981) (lf 8265123225404600696878) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 1098953083654111240) (lf 16443662547) (lf 16443662547)) (node (lf 3252619) (lf 107763548586026) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 13153894448) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 9150666003643397701648) (lf 57727649128487) (lf 57727649128487)) (node (lf 134705007206597) (lf 100063880249398) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641205973) (lf 8707773004689676255240) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5033271307) (lf 117660831105052) (lf 108864805060676) (lf 5033271307)) (node (lf 1369155862660448272) (lf 1008922871206674456) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 105181121531399715726983244) (lf 8265105228598277226574) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1056863) (lf 134149814779916) (lf 1056863) (lf 1056863))) (node (node (lf 14161191059) (lf 136352529055802) (lf 14161191059) (lf 14161191059)) (node (lf 581699) (lf 113258019799068) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 134155384815652) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 115458653700116) (lf 3522845) (lf 3522845))) (node (node (lf 270359) (lf 1116971880478375952) (lf 270359) (lf 270359)) (node (lf 59929625468941) (lf 8855419032465845207080) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429788191944845590604) (lf 630578717843881992) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3408207) (lf 1062960569982205988) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1089541) (lf 954870333050617872) (lf 15570108464) (lf 1089541)) (node (lf 128105521160359) (lf 783718697226534936) (lf 128105521160359) (lf 128105521160359)) (node (lf 135804116066455) (lf 119852807847994) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 81373255860236) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944059559947) (lf 107213658472488) (lf 120959567364166) (lf 15944059559947)) (node (lf 3825508373) (lf 92364077334556) (lf 3825508373) (lf 3825508373)) (node (lf 1843297) (lf 9150593984532266614870) (lf 1843297) (lf 1843297)) (node (lf 1958111) (lf 990873288056274964) (lf 1958111) (lf 1958111))) (node (node (lf 5704491029) (lf 1117005970372755534) (lf 5704491029) (lf 5704491029)) (node (lf 1630279) (lf 1117015860944044060) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 134155384815664) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 11140382756) (lf 3162411) (lf 3162411))) (node (node (lf 1826971) (lf 783705505100316688) (lf 1826971) (lf 1826971)) (node (lf 16175079631) (lf 819750798014988334) (lf 16175079631) (lf 16175079631)) (node (lf 16040911055) (lf 8707529810309797806088) (lf 16040911055) (lf 16040911055)) (node (lf 3318163) (lf 882796790993518630) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 10939219992) (lf 108863597101106) (lf 13221666949)) (node (lf 11745452171) (lf 1008901980485435416) (lf 11745452171) (lf 11745452171)) (node (lf 138003542139083) (lf 123153624596538) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259417144) (lf 8560036924712169029644) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11745239183) (lf 963865988708352046) (lf 127558113624156) (lf 11745239183)) (node (lf 100617327796375) (lf 1008901980485435420) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892581) (lf 74773166424072) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 891794094777827348) (lf 3195139) (lf 3195139))) (node (node (lf 14429642887) (lf 123158389555296) (lf 14429642887) (lf 14429642887)) (node (lf 1908933) (lf 7896026211044618059816) (lf 1908933) (lf 1908933)) (node (lf 16712016101) (lf 13288333382) (lf 16712016101) (lf 16712016101)) (node (lf 3408183) (lf 108856349163556) (lf 3408183) (lf 3408183))) (node (node (lf 319523) (lf 79169937948688) (lf 319523) (lf 319523)) (node (lf 133605092925651) (lf 8265069182209072152622) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175177961) (lf 8117315064743311228936) (lf 16175177961) (lf 16175177961)) (node (lf 3178861) (lf 127554489745446) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13745036271623) (lf 8321785880) (lf 107764488110136) (lf 13745036271623)) (node (lf 91277957943850287122137102) (lf 131948912001048) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53332555816989) (lf 1008923970718318668) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615731) (lf 8707664920497642422284) (lf 8389615731) (lf 8389615731))) (node (node (lf 10035244966473436872716) (lf 1080963977066709046) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12416639145) (lf 131948912001052) (lf 12416639145) (lf 12416639145)) (node (lf 1876069) (lf 81370236190740) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 101165002326036) (lf 3408145) (lf 3408145))) (node (node (lf 3959660571) (lf 981863889643962384) (lf 3959660571) (lf 3959660571)) (node (lf 120410416439435) (lf 981877083783921704) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726091) (lf 1062964968028889170) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 990893079265738788) (lf 3293509) (lf 3293509))) (node (node (lf 100616656707719) (lf 8265069165716397735952) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327135158341) (lf 1008901982364893230) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 8560090965708674318344) (lf 16846315731) (lf 16846315731)) (node (lf 3449251) (lf 8707908131370195288106) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 10939293754) (lf 1098986069003108400) (lf 1335429)) (node (lf 31339370061861) (lf 95660598853656) (lf 31339370061861) (lf 31339370061861)) (node (lf 1098999269653364932) (lf 8855392018564662329398) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134706416615636) (lf 129751499767816) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 5033517067) (lf 123151745310748) (lf 9002920942854914785348) (lf 5033517067)) (node (lf 133602945163411) (lf 1008923970718318616) (lf 133602945163411) (lf 133602945163411)) (node (lf 15034196186) (lf 9150593980134220103758) (lf 15034196186) (lf 15034196186)) (node (lf 974959) (lf 8707908114877520871436) (lf 974959) (lf 974959))) (node (node (lf 14161240211) (lf 117660831105100) (lf 14161240211) (lf 14161240211)) (node (lf 1630403) (lf 1080980466318344220) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 882798991828877354) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 129752305074196) (lf 3473695) (lf 3473695))) (node (node (lf 221199) (lf 756683906128085008) (lf 221199) (lf 221199)) (node (lf 43435743043599) (lf 1008898683830009896) (lf 43435743043599) (lf 43435743043599)) (node (lf 131957302051044) (lf 76974940848136) (lf 131957302051044) (lf 131957302051044)) (node (lf 3195219) (lf 14764703780) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4630585349) (lf 1008913528579162128) (lf 1062970465587003440) (lf 4630585349)) (node (lf 127555698237606) (lf 927833887449874456) (lf 127555698237606) (lf 127555698237606)) (node (lf 1108007568553853078) (lf 8322121786) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781975) (lf 747674506507878412) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887797105876965343236) (lf 963877533915988008) (lf 9003002008747719229510) (lf 9887797105876965343236)) (node (lf 1387172460663029780) (lf 981877083783626780) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 12987084341976450695200) (lf 9150593986731289870426) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 747678905225494548) (lf 8658067553) (lf 8658067553))) (node (node (lf 116558232961156) (lf 116561319788628) (lf 116558232961156) (lf 116558232961156)) (node (lf 12027664488512300269574) (lf 136347764326428) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196226605860044900) (lf 14966734898) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359023) (lf 93461709930532) (lf 3359023) (lf 3359023))) (node (node (lf 1318945) (lf 8043564121643404345360) (lf 1318945) (lf 1318945)) (node (lf 1974417) (lf 981880382318657582) (lf 1974417) (lf 1974417)) (node (lf 1974385) (lf 801715503818375176) (lf 1974385) (lf 1974385)) (node (lf 3473761) (lf 1098969576328527910) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4764803079) (lf 13086851096) (lf 115460666966066) (lf 4764803079)) (node (lf 1400973) (lf 100059450884120) (lf 1400973) (lf 1400973)) (node (lf 120410684874907) (lf 954876376337989708) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775456441) (lf 882782497342357516) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11745222791) (lf 1080959575597105187) (lf 134155988795496) (lf 11745222791)) (node (lf 1107986675685277846) (lf 100060658843676) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1876131) (lf 891787499385962504) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 1044916484390125588) (lf 3285391) (lf 3285391))) (node (node (lf 31337759301641) (lf 131954482577520) (lf 31337759301641) (lf 31337759301641)) (node (lf 1663051) (lf 819747499480105000) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 1004418179181199434) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359035) (lf 127550328537124) (lf 3359035) (lf 3359035))) (node (node (lf 1400995) (lf 1080943082922786832) (lf 1400995) (lf 1400995)) (node (lf 133605361377491) (lf 8265096203806836424750) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 801715503818473480) (lf 1990771) (lf 1990771)) (node (lf 3375473) (lf 909820588183650346) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9740061028098481635332) (lf 107213658325020) (lf 108863999754296) (lf 9740061028098481635332)) (node (lf 131403384971407) (lf 116553870311448) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133398229021) (lf 1080983764853276748) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846315739) (lf 107761535320076) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956873) (lf 13086851130) (lf 9731956873) (lf 9731956873)) (node (lf 136351858475176) (lf 116553870311452) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047258149) (lf 14966489108) (lf 7047258149) (lf 7047258149)) (node (lf 3522833) (lf 107762072190996) (lf 3522833) (lf 3522833))) (node (node (lf 85232590957988797898440714) (lf 79173158895632) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1053955576127045770) (lf 92367298854952) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250187) (lf 15570108511) (lf 16846250187) (lf 16846250187)) (node (lf 3227975) (lf 909834881834975268) (lf 3227975) (lf 3227975))) (node (node (lf 6715398561535624495238) (lf 9150539902853831098384) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132995510293) (lf 100060658876470) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 101164197019656) (lf 2007157) (lf 2007157)) (node (lf 3219847) (lf 1044932977064558640) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 89619861569552) (lf 13556596784) (lf 1335431)) (node (lf 57728185999397) (lf 113254932381720) (lf 57728185999397) (lf 57728185999397)) (node (lf 9003002017000365523092) (lf 8265123229802647207990) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147495) (lf 8707908112678497615880) (lf 8121147495) (lf 8121147495))) (node (node (lf 13624254603) (lf 136347495194652) (lf 129755526299716) (lf 13624254603)) (node (lf 133052920774802) (lf 1117015860944044056) (lf 133052920774802) (lf 133052920774802)) (node (lf 794719) (lf 8265123246295321624660) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 765693303332306964) (lf 2105591) (lf 2105591))) (node (node (lf 1677893651) (lf 131954482479180) (lf 1677893651) (lf 1677893651)) (node (lf 11953940565911115702338) (lf 1008923970718318620) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15638257863) (lf 122608700391472) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 9003001981259928535060) (lf 3195173) (lf 3195173))) (node (node (lf 516111) (lf 7895963147455695224848) (lf 516111) (lf 516111)) (node (lf 16040714443) (lf 819750793585803310) (lf 16040714443) (lf 16040714443)) (node (lf 7584210991) (lf 6124985639985762959368) (lf 7584210991) (lf 7584210991)) (node (lf 3424597) (lf 1044956066809085988) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 89619862355984) (lf 1099008059235991600) (lf 2483200005)) (node (lf 127555698237576) (lf 1080956277062172696) (lf 127555698237576) (lf 127555698237576)) (node (lf 67626206978131) (lf 1117009263874179130) (lf 67626206978131) (lf 67626206978131)) (node (lf 2039929) (lf 882782497342259212) (lf 2039929) (lf 2039929))) (node (node (lf 79174300680324) (lf 1080971124227833896) (lf 129755928952906) (lf 79174300680324)) (node (lf 93696104730989123407855638) (lf 92367298560028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1153045214564941984) (lf 1080987064193646688) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018097) (lf 6567806583544469602324) (lf 17249018097) (lf 17249018097))) (node (node (lf 3691192343) (lf 1117010368419266646) (lf 3691192343) (lf 3691192343)) (node (lf 15503909063) (lf 7822203205952626606120) (lf 15503909063) (lf 15503909063)) (node (lf 13282196226605860044840) (lf 909834883244310596) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3244337) (lf 11408850980) (lf 3244337) (lf 3244337))) (node (node (lf 2214797329) (lf 783705508321542160) (lf 2214797329) (lf 2214797329)) (node (lf 63228026216531) (lf 95665833590830) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926084186161) (lf 9127100424) (lf 70926084186161) (lf 70926084186161)) (node (lf 3162467) (lf 8560118003799113007142) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10134560903) (lf 116553870237720) (lf 129754318340146) (lf 10134560903)) (node (lf 15839084684) (lf 1080963973643681816) (lf 15839084684) (lf 15839084684)) (node (lf 8191345281055680184474) (lf 1117005965339246668) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956185273) (lf 1044912086343614476) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187857) (lf 95668451377198) (lf 9003074085033454960744) (lf 1187857)) (node (lf 3825655849) (lf 981884780365135900) (lf 3825655849) (lf 3825655849)) (node (lf 1892515) (lf 14966390792) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 7231925398996240449556) (lf 3178761) (lf 3178761))) (node (node (lf 10330320810210796666888) (lf 756683904919994384) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 50033081278475) (lf 963862685005856808) (lf 50033081278475) (lf 50033081278475)) (node (lf 1925227) (lf 1004423676739420234) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 882803388063301668) (lf 3506491) (lf 3506491))) (node (node (lf 30239724216359) (lf 963849490866470928) (lf 30239724216359) (lf 30239724216359)) (node (lf 8043744303020015894674) (lf 8265105211006091182126) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255332435) (lf 9127198728) (lf 8255332435) (lf 8255332435)) (node (lf 3482023) (lf 97867943788586) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11342520455) (lf 107214597963804) (lf 115461069619256) (lf 11342520455)) (node (lf 130853629149326) (lf 131948912148504) (lf 130853629149326) (lf 130853629149326)) (node (lf 53332555767837) (lf 1117015860944044108) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419804) (lf 108861046964236) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 720655664502898824) (lf 117660831105082) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 516155) (lf 131948912148508) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 4228251684) (lf 7852564549) (lf 7852564549)) (node (lf 3473689) (lf 9002893894868871446548) (lf 3473689) (lf 3473689))) (node (node (lf 51129237020685) (lf 79168729743376) (lf 51129237020685) (lf 51129237020685)) (node (lf 59928551710789) (lf 7896161319033439420456) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 15839518828) (lf 1941613) (lf 1941613)) (node (lf 3162443) (lf 1062957271447273508) (lf 3162443) (lf 3162443))) (node (node (lf 8486322024707295297670) (lf 9150548910053085855760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12544308438262509879316) (lf 1116992771199549494) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727597867109) (lf 107761266884616) (lf 68727597867109) (lf 68727597867109)) (node (lf 3441021) (lf 909828284765110320) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 1098979471933243440) (lf 90117)) (node (lf 57727112241189) (lf 8855446040869469945872) (lf 57727112241189) (lf 57727112241189)) (node (lf 134704470319301) (lf 1008906378532192310) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389566549) (lf 108860778528776) (lf 8389566549) (lf 8389566549))) (node (node (lf 756683911430455428) (lf 113260637044764) (lf 8707854095871248138296) (lf 756683911430455428)) (node (lf 62125695639569) (lf 1080977167783411736) (lf 62125695639569) (lf 62125695639569)) (node (lf 51132995575837) (lf 8265096221399022469198) (lf 51132995575837) (lf 51132995575837)) (node (lf 14020102025498824900700) (lf 120955675049996) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10134659219) (lf 131948912074810) (lf 10134659219) (lf 10134659219)) (node (lf 17181376672) (lf 1008919572671741980) (lf 17181376672) (lf 17181376672)) (node (lf 15638241477) (lf 516132) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 8560199058696801173524) (lf 3440925) (lf 3440925))) (node (node (lf 10478164980977407000588) (lf 981863889643995152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 59929625468997) (lf 8265105207707556298792) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930637) (lf 1062977062656868447) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375437) (lf 13556596772) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335443) (lf 107212047859728) (lf 990907372917112880) (lf 1335443)) (node (lf 57728185999369) (lf 131948911755288) (lf 57728185999369) (lf 57728185999369)) (node (lf 12618104422856248672278) (lf 9150666024534118629430) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 6567707499954620760076) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624500363) (lf 783718705078321192) (lf 9003056050843736145988) (lf 13624500363)) (node (lf 3422855189) (lf 783718697226534940) (lf 3422855189) (lf 3422855189)) (node (lf 1827035) (lf 9150666041026793046100) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 891794094777729044) (lf 2056415) (lf 2056415))) (node (node (lf 1677893637) (lf 1008919579315667022) (lf 1677893637) (lf 1677893637)) (node (lf 15369674949) (lf 1117012562409111580) (lf 15369674949) (lf 15369674949)) (node (lf 16577781927) (lf 1826864) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 828753594659684388) (lf 3211559) (lf 3211559))) (node (node (lf 1826977) (lf 756683910557270032) (lf 1826977) (lf 1826977)) (node (lf 1843407) (lf 8264961095818015064110) (lf 1843407) (lf 1843407)) (node (lf 16175194287) (lf 81372987424776) (lf 16175194287) (lf 16175194287)) (node (lf 3490139) (lf 1099008059235991588) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221568645) (lf 95668450738200) (lf 8560172053591711318066) (lf 13221568645)) (node (lf 10994736881380318601250) (lf 95662612267032) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 121510733439179) (lf 1117012562409111610) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943288) (lf 1062926485121433612) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301985295) (lf 878301994572759086) (lf 120960372670546) (lf 5301985295)) (node (lf 101717107859607) (lf 954858784151683100) (lf 101717107859607) (lf 101717107859607)) (node (lf 942187) (lf 74773166325768) (lf 942187) (lf 942187)) (node (lf 2105569) (lf 801722100888240148) (lf 2105569) (lf 2105569))) (node (node (lf 12282159251) (lf 1117015863829921888) (lf 12282159251) (lf 12282159251)) (node (lf 1908935) (lf 819747495050919976) (lf 1908935) (lf 1908935)) (node (lf 136904835915945) (lf 1062957271447494724) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424565) (lf 97859890708516) (lf 3424565) (lf 3424565))) (node (node (lf 1843361) (lf 8855256889685120040976) (lf 1843361) (lf 1843361)) (node (lf 102158438002440724053245970) (lf 1116988373153185838) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194349) (lf 6789149491433807593480) (lf 16175194349) (lf 16175194349)) (node (lf 3211625) (lf 8117459196424061763622) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355901063) (lf 123158389325848) (lf 9003056040948131495986) (lf 13355901063)) (node (lf 26941189316623) (lf 116553870163992) (lf 26941189316623) (lf 26941189316623)) (node (lf 53332555817045) (lf 1117009263874179148) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410315186360) (lf 97865930522636) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 26940249612297) (lf 963877534855512118) (lf 26940249612297) (lf 26940249612297)) (node (lf 8120639529) (lf 5100748828) (lf 8120639529) (lf 8120639529)) (node (lf 1990819) (lf 1004410478438940684) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 8560090972305744085012) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 927820693310210064) (lf 1269787) (lf 1269787)) (node (lf 99740291233316286277107722) (lf 92367298707496) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7181262891) (lf 990907373118521426) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 1062947375842476068) (lf 3195205) (lf 3195205))) (node (node (lf 100617059377319) (lf 79173159321616) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132995625029) (lf 8855419035764380090414) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 6789203534629336137736) (lf 16443662515) (lf 16443662515)) (node (lf 3375481) (lf 120957688315946) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 990899676335603760) (lf 1106053)) (node (lf 31338833174537) (lf 1080943083728535568) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510330671253) (lf 8265069186607118663734) (lf 121510330671253) (lf 121510330671253)) (node (lf 136355885498596) (lf 115457848393736) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 2885804043) (lf 119859854393372) (lf 111063828348996) (lf 2885804043)) (node (lf 1466419) (lf 1080980466318344216) (lf 1466419) (lf 1466419)) (node (lf 123709890978005) (lf 8265123242996786741326) (lf 123709890978005) (lf 123709890978005)) (node (lf 1007735) (lf 8560280119092047478796) (lf 1007735) (lf 1007735))) (node (node (lf 12013723795) (lf 10939760698) (lf 12013723795) (lf 12013723795)) (node (lf 614467) (lf 963886874261880860) (lf 614467) (lf 614467)) (node (lf 1099008067021611204) (lf 11140849702) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3359007) (lf 9002956945263654748180) (lf 3359007) (lf 3359007))) (node (node (lf 270351) (lf 79173158928400) (lf 270351) (lf 270351)) (node (lf 12249052438445024641036) (lf 981877086065737768) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13429788193594314358860) (lf 6567671468958578475016) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3457359) (lf 1098989367538040868) (lf 3457359) (lf 3457359)))) (node (node (node (lf 872488965) (lf 963877532305375248) (lf 15838576688) (lf 872488965)) (node (lf 128104447402121) (lf 819747494782369816) (lf 128104447402121) (lf 128104447402121)) (node (lf 1108007568553951430) (lf 123151745384506) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130743) (lf 8559955859918876213260) (lf 16712130743) (lf 16712130743))) (node (node (lf 42332338626571) (lf 107213658619944) (lf 127556637229126) (lf 42332338626571)) (node (lf 7852204069) (lf 927833887449874460) (lf 7852204069) (lf 7852204069)) (node (lf 1585337444088922204) (lf 1008923972597448790) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1153058960071049438) (lf 1044916484390027284) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 10000416900) (lf 113262784905294) (lf 10000416900) (lf 10000416900)) (node (lf 56630687948871) (lf 123153624596508) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500754985) (lf 828760194346844210) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195179) (lf 990883183660941348) (lf 3195179) (lf 3195179))) (node (node (lf 1237135) (lf 7600842263873569800208) (lf 1237135) (lf 1237135)) (node (lf 15101190289) (lf 95662612365358) (lf 15101190289) (lf 15101190289)) (node (lf 16040911023) (lf 9002677715489687502856) (lf 16040911023) (lf 16040911023)) (node (lf 3375457) (lf 11140464678) (lf 3375457) (lf 3375457)))) (node (node (node (lf 882786900221427845) (lf 13086703640) (lf 9002902918560800620594) (lf 882786900221427845)) (node (lf 15772016811) (lf 1080959575597105176) (lf 15772016811) (lf 15772016811)) (node (lf 121510733373595) (lf 1117024657037197370) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710125199416) (lf 93467883945996) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13892722831) (lf 963865983540813870) (lf 129757136912476) (lf 13892722831)) (node (lf 135801968418983) (lf 1080959575597105180) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925349) (lf 122604673695752) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 909808493555744788) (lf 3219847) (lf 3219847))) (node (node (lf 14429905047) (lf 1117024659922944112) (lf 14429905047) (lf 14429905047)) (node (lf 1613961) (lf 8264961092519480180776) (lf 1613961) (lf 1613961)) (node (lf 136904835899561) (lf 14966898758) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424567) (lf 111055640854564) (lf 3424567) (lf 3424567))) (node (node (lf 352291) (lf 954842291477364752) (lf 352291) (lf 352291)) (node (lf 118211795902611) (lf 9150512897748741242926) (lf 118211795902611) (lf 118211795902611)) (node (lf 17248952557) (lf 8560036922513145774088) (lf 17248952557) (lf 17248952557)) (node (lf 3244397) (lf 129753513033766) (lf 3244397) (lf 3244397)))) (node (node (node (lf 22541129293829) (lf 8322048024) (lf 8117450199120411656248) (lf 22541129293829)) (node (lf 91277957943849737030778894) (lf 136347495383064) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51133398294605) (lf 1080981565829988428) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389615707) (lf 101164465455116) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035244966473436872712) (lf 1080971125167358006) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 16711622839) (lf 136347495383068) (lf 16711622839) (lf 16711622839)) (node (lf 7315726437) (lf 828743701672427540) (lf 7315726437) (lf 7315726437)) (node (lf 3440913) (lf 8117396136133673811988) (lf 3440913) (lf 3440913))) (node (node (lf 6107144219) (lf 1008885487810838544) (lf 6107144219) (lf 6107144219)) (node (lf 129207314768011) (lf 1008898681950797864) (lf 129207314768011) (lf 129207314768011)) (node (lf 15906726059) (lf 1099000918718709842) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 1044936275599491108) (lf 3342661) (lf 3342661))) (node (node (lf 127005875314855) (lf 927820696397660176) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734814781461) (lf 9150666020136072118318) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 8707664918298619166728) (lf 16846315699) (lf 16846315699)) (node (lf 3473785) (lf 828760191729549360) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597573) (lf 123156241842243) (lf 945864778902454320) (lf 1597573)) (node (lf 26940786647049) (lf 100059182235672) (lf 26940786647049) (lf 26940786647049)) (node (lf 990909030104334484) (lf 8265105215404137693238) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136355885383892) (lf 134149546344456) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 9597722763) (lf 123158389325852) (lf 115461874925636) (lf 9597722763)) (node (lf 100067571941522) (lf 1008926169741606936) (lf 100067571941522) (lf 100067571941522)) (node (lf 14832845012) (lf 1008919574550937678) (lf 14832845012) (lf 14832845012)) (node (lf 974943) (lf 9003056020057410568204) (lf 974943) (lf 974943))) (node (node (lf 14161436819) (lf 123156241842252) (lf 14161436819) (lf 14161436819)) (node (lf 1663171) (lf 1117009263874179100) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1004410480452206634) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 134150351650836) (lf 3490079) (lf 3490079))) (node (node (lf 778267) (lf 756683907336044560) (lf 778267) (lf 778267)) (node (lf 12322920488879339945998) (lf 9150666016837537234984) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1957999) (lf 8707493781512778776584) (lf 1957999) (lf 1957999)) (node (lf 3277139) (lf 15570108452) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1409392645) (lf 1080953530431176720) (lf 1098999263142838320) (lf 1409392645)) (node (lf 127554691580040) (lf 954855485616750616) (lf 127554691580040) (lf 127554691580040)) (node (lf 9076798001593970114710) (lf 1008919572671742010) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 76969035464716) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887797112474035109892) (lf 1008898686447255592) (lf 115462277578826) (lf 9887797112474035109892)) (node (lf 1499191) (lf 1008898681950502940) (lf 1499191) (lf 1499191)) (node (lf 1585337444088922144) (lf 1008926171620704346) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658034801) (lf 6567788569145960087572) (lf 8658034801) (lf 8658034801))) (node (node (lf 116558232961156) (lf 1008923975214694486) (lf 116558232961156) (lf 116558232961156)) (node (lf 12027736546106338197510) (lf 6715398561528040243240) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108807751488355205487820840) (lf 882806688410271800) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506479) (lf 801734195516096548) (lf 3506479) (lf 3506479))) (node (node (lf 2214830105) (lf 8264925050528321617936) (lf 2214830105) (lf 2214830105)) (node (lf 131956429406352) (lf 1008901980485533742) (lf 131956429406352) (lf 131956429406352)) (node (lf 62129856946225) (lf 828737101985251336) (lf 62129856946225) (lf 62129856946225)) (node (lf 3490145) (lf 7231925408891845099558) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2617434119) (lf 113262784528408) (lf 9002956961756329164850) (lf 2617434119)) (node (lf 1941675) (lf 100060658843672) (lf 1941675) (lf 1941675)) (node (lf 138003407855771) (lf 963883575726948428) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956283625) (lf 909804095509233676) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892706439) (lf 1080971124630487086) (lf 134156257230956) (lf 13892706439)) (node (lf 1107986675685179542) (lf 927841584031383580) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1925351) (lf 945830694914506760) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 1062930883168043028) (lf 3293443) (lf 3293443))) (node (node (lf 18143619751945) (lf 136350381604984) (lf 18143619751945) (lf 18143619751945)) (node (lf 50033081294923) (lf 92364077482024) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175145129) (lf 13556768842) (lf 16175145129) (lf 16175145129)) (node (lf 3391803) (lf 129749620228132) (lf 3391803) (lf 3391803))) (node (node (lf 1466531) (lf 1116971880478621712) (lf 1466531) (lf 1466531)) (node (lf 133605092909203) (lf 8855392014166615818286) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679251) (lf 828737101985349640) (lf 7852679251) (lf 7852679251)) (node (lf 3408241) (lf 11408900138) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9740061028098951421956) (lf 95668450738204) (lf 111063023042616) (lf 9740061028098951421956)) (node (lf 131403384938639) (lf 117653516156952) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718605853) (lf 1117012562409111628) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 8117450174931155845132) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731940489) (lf 113260637044794) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957909034) (lf 117653516156956) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7852630117) (lf 990873288258060308) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 8117450179329202356244) (lf 3375385) (lf 3375385))) (node (node (lf 14698111123) (lf 756683904920027152) (lf 14698111123) (lf 14698111123)) (node (lf 1053962173196812426) (lf 7822347321140702724136) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250155) (lf 15571083368) (lf 16846250155) (lf 16846250155)) (node (lf 3260743) (lf 13153894436) (lf 3260743) (lf 3260743))) (node (node (lf 8486322024707362447522) (lf 954842294161932304) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 64327672045589) (lf 954863182198292534) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867123) (lf 8560117987306438590472) (lf 68727597867123) (lf 68727597867123)) (node (lf 3375485) (lf 1062947375842476080) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597575) (lf 107212047613968) (lf 990902974870536240) (lf 1597575)) (node (lf 57727112224777) (lf 116553869918232) (lf 57727112224777) (lf 57727112224777)) (node (lf 1098999269653250196) (lf 8855419040162426601526) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147479) (lf 9003056017858387312648) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476787339) (lf 136350381572124) (lf 134153572876356) (lf 11476787339)) (node (lf 1089971177395601554) (lf 123153624596504) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778331) (lf 9150566961834990714964) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 81367081975828) (lf 2105583) (lf 2105583))) (node (node (lf 1946329107) (lf 136352529055820) (lf 1946329107) (lf 1946329107)) (node (lf 11953868503918561476612) (lf 1080981565829988380) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638257831) (lf 122608834625584) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 8707908119275567382548) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614215221262) (lf 8043537100045640073232) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893197967) (lf 819750794793762862) (lf 13893197967) (lf 13893197967)) (node (lf 7449731119) (lf 666607514862911496) (lf 7449731119) (lf 7449731119)) (node (lf 3490133) (lf 1062970465587003428) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 107212048400400) (lf 101167015591986) (lf 4630683653)) (node (lf 1400875) (lf 1116985074618007576) (lf 1400875) (lf 1400875)) (node (lf 67626206978123) (lf 116556554731578) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528440393833) (lf 909804095509135372) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1171471) (lf 1116999921246863400) (lf 134153975529546) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 819750793317302300) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 1117015861212676192) (lf 843877) (lf 843877)) (node (lf 17249018081) (lf 93468420816916) (lf 17249018081) (lf 17249018081))) (node (node (lf 5838675991) (lf 117660831416406) (lf 5838675991) (lf 5838675991)) (node (lf 14430036103) (lf 8264925063722461151272) (lf 14430036103) (lf 14430036103)) (node (lf 13282196226605860028456) (lf 1004413780731969604) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309873) (lf 990885382684229668) (lf 3309873) (lf 3309873))) (node (node (lf 6509830169) (lf 819734302119346192) (lf 6509830169) (lf 6509830169)) (node (lf 50033618214931) (lf 927837185985052718) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323242088) (lf 990866690986508296) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195235) (lf 107763280150566) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208302727) (lf 116561319460888) (lf 134152364916786) (lf 11208302727)) (node (lf 1433647) (lf 1116992771199516696) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675162) (lf 113258019799116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 1062926485121531916) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9346855575561) (lf 107214061666350) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655833) (lf 1008906378532012060) (lf 3825655833) (lf 3825655833)) (node (lf 1990891) (lf 990866691188293640) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 7305712375291212873748) (lf 3211529) (lf 3211529))) (node (node (lf 10330428900450345598996) (lf 783705503086870544) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 58829174300683) (lf 981877083783774248) (lf 58829174300683) (lf 58829174300683)) (node (lf 7315742795) (lf 1062960569982378058) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 891810587452260388) (lf 3522875) (lf 3522875))) (node (node (lf 30239321546759) (lf 981863889644388368) (lf 30239321546759) (lf 30239321546759)) (node (lf 8929188018558074372242) (lf 8855401021365870575662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7718199347) (lf 990866690986606600) (lf 7718199347) (lf 7718199347)) (node (lf 3506545) (lf 8560090984400371990570) (lf 3506545) (lf 3506545)))) (node (node (node (lf 92918464454789) (lf 10939219996) (lf 120958627840056) (lf 92918464454789)) (node (lf 130853629116558) (lf 136347495530520) (lf 130853629116558) (lf 130853629116558)) (node (lf 68725987057741) (lf 123153624596556) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020102025499227619436) (lf 111060070252556) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1204243) (lf 119859854393402) (lf 1204243) (lf 1204243)) (node (lf 516151) (lf 136347495530524) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 14965669924) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 108861583835156) (lf 3490073) (lf 3490073))) (node (node (lf 10477894764999764770828) (lf 79169937702928) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 42336231399437) (lf 8265096200508301541416) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930667) (lf 16375513183) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244363) (lf 1098986069003108388) (lf 3244363) (lf 3244363))) (node (node (lf 1384489) (lf 963849493416689680) (lf 1384489) (lf 1384489)) (node (lf 12544308434414017740820) (lf 927841584031563830) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 68727597867093) (lf 8117450172732132589576) (lf 68727597867093) (lf 68727597867093)) (node (lf 3473789) (lf 12348489776) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 891820483057057840) (lf 155653)) (node (lf 31339370061863) (lf 9150593946049359642640) (lf 31339370061863) (lf 31339370061863)) (node (lf 117112149942421) (lf 1080963973643862070) (lf 117112149942421) (lf 117112149942421)) (node (lf 112434676557187077582389332) (lf 8117459179931387346952) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1138699) (lf 116561319460892) (lf 9003002001051137835064) (lf 1138699)) (node (lf 1369121227842846736) (lf 113258019799064) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 68725718556701) (lf 8855392031758801862734) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 127552744914956) (lf 1056891) (lf 1056891))) (node (node (lf 10403094675) (lf 131954482479162) (lf 10403094675) (lf 10403094675)) (node (lf 1597507) (lf 1080977167783411740) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 778276) (lf 16443613413) (lf 16443613413)) (node (lf 3473693) (lf 8707773011286746021908) (lf 3473693) (lf 3473693))) (node (node (lf 10478164982626875768844) (lf 1008885487810871312) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 51132458639373) (lf 8855401018067335692328) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429734148749317144652) (lf 5460866824533992112136) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3391821) (lf 990902974870536228) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597587) (lf 107212048007184) (lf 1098993765584617520) (lf 1597587)) (node (lf 89464347826477860678582308) (lf 136347495137304) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12618104422856248573974) (lf 1080963974449463350) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130803) (lf 7231790286609372577804) (lf 16712130803) (lf 16712130803))) (node (node (lf 7453250302387237781643) (lf 878297596123529256) (lf 9003074065242245660740) (lf 7453250302387237781643)) (node (lf 7852154917) (lf 819747494782369820) (lf 7852154917) (lf 7852154917)) (node (lf 1827031) (lf 1080980467123880020) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 909808493555646484) (lf 2023663) (lf 2023663))) (node (node (lf 5704458261) (lf 1080977171206242382) (lf 5704458261) (lf 5704458261)) (node (lf 14295801989) (lf 119855089664028) (lf 14295801989) (lf 14295801989)) (node (lf 15503777959) (lf 120952655151152) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 882796790993436708) (lf 3309863) (lf 3309863))) (node (node (lf 1269911) (lf 6715398548333900709904) (lf 1269911) (lf 1269911)) (node (lf 1974479) (lf 8855256906177794457646) (lf 1974479) (lf 1974479)) (node (lf 16040943823) (lf 8117233999950018412552) (lf 16040943823) (lf 16040943823)) (node (lf 3244381) (lf 801731996492890150) (lf 3244381) (lf 3244381)))) (node (node (node (lf 10000375941) (lf 107214061027352) (lf 8707746006181656166450) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 927837185984806936) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 138003542139091) (lf 1080987063388209210) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259515448) (lf 1098955282677268492) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731956875) (lf 95668450836526) (lf 129756465823826) (lf 9731956875)) (node (lf 135802102669479) (lf 963865983540641820) (lf 135802102669479) (lf 135802102669479)) (node (lf 942115) (lf 122604673597448) (lf 942115) (lf 942115)) (node (lf 3162371) (lf 828743699055116308) (lf 3162371) (lf 3162371))) (node (node (lf 14429642899) (lf 1117015865977405536) (lf 14429642899) (lf 14429642899)) (node (lf 1630345) (lf 819747496258879528) (lf 1630345) (lf 1630345)) (node (lf 15638257833) (lf 1062972120760156228) (lf 15638257833) (lf 15638257833)) (node (lf 3506485) (lf 101158828245028) (lf 3506485) (lf 3506485))) (node (node (lf 1335331) (lf 9150404794865009737744) (lf 1335331) (lf 1335331)) (node (lf 102158438020455122562727954) (lf 95665833738286) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194345) (lf 7231871349203642138632) (lf 16175194345) (lf 16175194345)) (node (lf 3309929) (lf 8560199068592405823526) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13356032135) (lf 131954482479128) (lf 9003074055346641010738) (lf 13356032135)) (node (lf 61026049810471) (lf 119852807700504) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332555817037) (lf 116556554731596) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153058410180968632) (lf 8117369110137863028748) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10035172900632860393480) (lf 1008906383028650038) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8120639513) (lf 116553870163996) (lf 8120639513) (lf 8120639513)) (node (lf 1597603) (lf 9396019212) (lf 1597603) (lf 1597603)) (node (lf 3326221) (lf 8707664924895688933396) (lf 3326221) (lf 3326221))) (node (node (lf 1946378259) (lf 954842291477086224) (lf 1946378259) (lf 1946378259)) (node (lf 99740291233317385788735498) (lf 954855485617045544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040960235) (lf 1004423677276291154) (lf 16040960235) (lf 16040960235)) (node (lf 3227973) (lf 882806686598234148) (lf 3227973) (lf 3227973))) (node (node (lf 96218610196615) (lf 7822347307946563190800) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327672045651) (lf 8855446057362144362542) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 7231925392399170682888) (lf 16577880275) (lf 16577880275)) (node (lf 3408249) (lf 129753781469226) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1044942872669356080) (lf 1138821)) (node (lf 57728185999399) (lf 1116971880747565072) (lf 57728185999399) (lf 57728185999399)) (node (lf 134705007206549) (lf 7896161326730020814902) (lf 134705007206549) (lf 134705007206549)) (node (lf 136355885498580) (lf 120955406614536) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 2885902347) (lf 123151745048604) (lf 8117477227315245695044) (lf 2885902347)) (node (lf 3959873587) (lf 1117009263874179096) (lf 3959873587) (lf 3959873587)) (node (lf 123160135155924) (lf 9150566958536455831630) (lf 123160135155924) (lf 123160135155924)) (node (lf 1007727) (lf 8707854071681992327180) (lf 1007727) (lf 1007727))) (node (node (lf 14161207443) (lf 13087244346) (lf 14161207443) (lf 14161207443)) (node (lf 680003) (lf 981901273039798300) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 14966636582) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 120956211920916) (lf 3408159) (lf 3408159))) (node (node (lf 778273) (lf 6420223621556246741008) (lf 778273) (lf 778273)) (node (lf 12249124504285601153036) (lf 8855446054063609479208) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175177963) (lf 6789032397843495747592) (lf 16175177963) (lf 16175177963)) (node (lf 3490127) (lf 14093533220) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1409359877) (lf 981891930814890000) (lf 16375513136) (lf 1409359877)) (node (lf 128105521160329) (lf 92362869375000) (lf 128105521160329) (lf 128105521160329)) (node (lf 999917328870719638) (lf 131948912148538) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880279) (lf 8707529812508821061644) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944059559941) (lf 927848736896958504) (lf 129755660517446) (lf 15944059559941)) (node (lf 7852204053) (lf 954855485616750620) (lf 7852204053) (lf 7852204053)) (node (lf 1585320401457348640) (lf 1080981566635507798) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658067577) (lf 1062930883167944724) (lf 8658067577) (lf 8658067577))) (node (node (lf 116558232961156) (lf 963886881576763476) (lf 116558232961156) (lf 116558232961156)) (node (lf 47834057990151) (lf 1117024657037197340) (lf 47834057990151) (lf 47834057990151)) (node (lf 66527500738601) (lf 1004410480989077554) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309867) (lf 1044926379994693668) (lf 3309867) (lf 3309867))) (node (node (lf 1826959) (lf 7822203192758487072784) (lf 1826959) (lf 1826959)) (node (lf 1974497) (lf 954858784151781422) (lf 1974497) (lf 1974497)) (node (lf 16040714415) (lf 747672307484622856) (lf 16040714415) (lf 16040714415)) (node (lf 3408225) (lf 990883183661023270) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1105927) (lf 5100560408) (lf 111062620389426) (lf 1105927)) (node (lf 15771984011) (lf 1116988373152940056) (lf 15771984011) (lf 15771984011)) (node (lf 138003542139035) (lf 131949717749818) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775554793) (lf 801717702841729036) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745222795) (lf 1008901984982138926) (lf 134155183489116) (lf 11745222795)) (node (lf 828762948696850582) (lf 1116988373152940060) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1990885) (lf 1004400582565707784) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 9932505108) (lf 3227907) (lf 3227907))) (node (node (lf 963870385950048390) (lf 1117024662070427760) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1908873) (lf 8855256902879259574312) (lf 1908873) (lf 1908873)) (node (lf 15638241449) (lf 1044943972181205062) (lf 15638241449) (lf 15638241449)) (node (lf 3506487) (lf 393252) (lf 3506487) (lf 3506487))) (node (node (lf 417827) (lf 963849490866323472) (lf 417827) (lf 417827)) (node (lf 133605361361107) (lf 927837189072076846) (lf 133605361361107) (lf 133605361361107)) (node (lf 17248952553) (lf 8707610875103090622472) (lf 17248952553) (lf 17248952553)) (node (lf 3342701) (lf 134151559610406) (lf 3342701) (lf 3342701)))) (node (node (node (lf 22541666230281) (lf 13087244312) (lf 8560172056890246201400) (lf 22541666230281)) (node (lf 96218744414351) (lf 8321974296) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398294557) (lf 117656066375756) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615675) (lf 9002839847275296391180) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035244966473436856328) (lf 1116999922186387510) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 136901614297257) (lf 8321974300) (lf 136901614297257) (lf 136901614297257)) (node (lf 7852597349) (lf 909808494965243924) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 8707691946493453205524) (lf 3457297) (lf 3457297))) (node (node (lf 6107127819) (lf 1080943082922508304) (lf 6107127819) (lf 6107127819)) (node (lf 1053962173398212802) (lf 1080956277062467624) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943819) (lf 14764728412) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 1062950674377408548) (lf 3162439) (lf 3162439))) (node (node (lf 100617059360903) (lf 8265096187314162008080) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327135158293) (lf 1080959576402952238) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 9002812823478508863496) (lf 16309182643) (lf 16309182643)) (node (lf 3506553) (lf 882803388063301680) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138823) (lf 131952334995523) (lf 13288128560) (lf 1138823)) (node (lf 57727649128485) (lf 3892543512) (lf 57727649128485) (lf 57727649128485)) (node (lf 1098999269653364884) (lf 8855401025763917086774) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 8560280116893024223240) (lf 2023543) (lf 2023543))) (node (node (lf 10403029131) (lf 131952334995484) (lf 120959433146436) (lf 10403029131)) (node (lf 133053122240674) (lf 119855089664024) (lf 133053122240674) (lf 133053122240674)) (node (lf 15034196180) (lf 8265105231896812109908) (lf 15034196180) (lf 15034196180)) (node (lf 115457138689183988937637950) (lf 9003074034455920082956) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 7748434236364146507923) (lf 123158389325900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1728707) (lf 116556554731548) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 11409285162) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 8560280123490093989908) (lf 3522847) (lf 3522847))) (node (node (lf 188431) (lf 7600815242275805528080) (lf 188431) (lf 188431)) (node (lf 12322920488879339913230) (lf 1080956277868068904) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211047) (lf 9002641686692668473352) (lf 7584211047) (lf 7584211047)) (node (lf 3293523) (lf 15838576676) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2483134469) (lf 1080971122617221136) (lf 1062977062656868400) (lf 2483134469)) (node (lf 1044936279962468488) (lf 981877083783626776) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1794139) (lf 1008922871206674490) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 801717702841630732) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940491) (lf 1008913530189774888) (lf 120959835799626) (lf 9731940491)) (node (lf 93694038668630720082395158) (lf 1080956277062172700) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 17248821469) (lf 1117012562677792858) (lf 17248821469) (lf 17248821469)) (node (lf 8658034785) (lf 7231871355800711905300) (lf 8658034785) (lf 8658034785))) (node (node (lf 14228299908) (lf 1008923977362178134) (lf 14228299908) (lf 14228299908)) (node (lf 12027736550504384708614) (lf 783718698031890472) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960349040680) (lf 12348809272) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178801) (lf 882798990016725028) (lf 3178801) (lf 3178801))) (node (node (lf 2214830097) (lf 8855220860888101011472) (lf 2214830097) (lf 2214830097)) (node (lf 1728595) (lf 1080959575597203502) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 882780298319003656) (lf 62129856913457) (lf 62129856913457)) (node (lf 3514795) (lf 7231952430489609371686) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 116553869975576) (lf 120958225186866) (lf 4765048839)) (node (lf 15906201741) (lf 954863182198259736) (lf 15906201741) (lf 15906201741)) (node (lf 138003407790235) (lf 981897974504865868) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956283577) (lf 9395634188) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892968591) (lf 1116988376039227438) (lf 8707908158857985982556) (lf 13892968591)) (node (lf 1107986125593821334) (lf 954863182198259740) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990887) (lf 1004418174752014344) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 1098959680723877908) (lf 3318163) (lf 3318163))) (node (node (lf 31337759285257) (lf 136352529088632) (lf 31337759285257) (lf 31337759285257)) (node (lf 58829174317131) (lf 927833887450021928) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712016041) (lf 14966931530) (lf 16712016041) (lf 16712016041)) (node (lf 3440955) (lf 134148203610148) (lf 3440955) (lf 3440955))) (node (node (lf 10773348921001831055364) (lf 79173159174160) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605361344659) (lf 9150539919346505515054) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679219) (lf 882780298319101960) (lf 7852679219) (lf 7852679219)) (node (lf 3441009) (lf 1044928579018031146) (lf 3441009) (lf 3441009)))) (node (node (node (lf 92918464454791) (lf 107214061027356) (lf 8117477220718175928376) (lf 92918464454791)) (node (lf 96218677297294) (lf 119852807847960) (lf 96218677297294) (lf 96218677297294)) (node (lf 53332555767885) (lf 119855089664076) (lf 53332555767885) (lf 53332555767885)) (node (lf 138004951548122) (lf 8707745985290935238668) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 10805715085) (lf 113262784528442) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957909018) (lf 119852807847964) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315693637) (lf 1062930883168428052) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 8560172037099036901396) (lf 3408153) (lf 3408153))) (node (node (lf 14698111115) (lf 783705503086903312) (lf 14698111115) (lf 14698111115)) (node (lf 8634058124478159274122) (lf 8855364989270316662824) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 15838576703) (lf 15772246187) (lf 15772246187)) (node (lf 3293511) (lf 990899676335603748) (lf 3293511) (lf 3293511))) (node (node (lf 8486285992611741450374) (lf 8265105194513416765456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327135043605) (lf 1008906378532044854) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131123) (lf 9002839845076273135624) (lf 8121131123) (lf 8121131123)) (node (lf 3391869) (lf 1098976173398310960) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204363) (lf 878294295977984016) (lf 1044946171204288560) (lf 1204363)) (node (lf 31339370061833) (lf 117653515763736) (lf 31339370061833) (lf 31339370061833)) (node (lf 1761367) (lf 8855446061760190873654) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 9003074032256896827400) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624270987) (lf 136352529055772) (lf 8560280149878373056580) (lf 13624270987)) (node (lf 3825623077) (lf 1117024657037197336) (lf 3825623077) (lf 3825623077)) (node (lf 778327) (lf 8855446078252865290324) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 801722100888141844) (lf 2105567) (lf 2105567))) (node (node (lf 5704425491) (lf 10939760716) (lf 5704425491) (lf 5704425491)) (node (lf 11953940561512599404548) (lf 1117010363385823260) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 115455096930352) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 9003056024455457079316) (lf 3309861) (lf 3309861))) (node (node (lf 1319067) (lf 8264898028930557345808) (lf 1319067) (lf 1319067)) (node (lf 16040714439) (lf 7822239238048180518958) (lf 16040714439) (lf 16040714439)) (node (lf 16175194347) (lf 6567707497755597504520) (lf 16175194347) (lf 16175194347)) (node (lf 3359063) (lf 1098999263142838308) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 10938974232) (lf 8117396152626348228658) (lf 4630814725)) (node (lf 32438747488267) (lf 92367298560024) (lf 32438747488267) (lf 32438747488267)) (node (lf 51133398212635) (lf 1008923970718318650) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926621122665) (lf 9395535884) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1140973575) (lf 92369916493864) (lf 8707854105766852788298) (lf 1140973575)) (node (lf 101717107957927) (lf 95661404307484) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 1117024657305698416) (lf 876645) (lf 876645)) (node (lf 2105593) (lf 8560054943508725055508) (lf 2105593) (lf 2105593))) (node (node (lf 3691175955) (lf 1008926176385433690) (lf 3691175955) (lf 3691175955)) (node (lf 127008023109831) (lf 8855220874082240544808) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 1004418178778546244) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326257) (lf 1044928579017981988) (lf 3326257) (lf 3326257))) (node (node (lf 6509830161) (lf 7822239221555506102288) (lf 6509830161) (lf 6509830161)) (node (lf 63227757748243) (lf 954858784151928878) (lf 63227757748243) (lf 63227757748243)) (node (lf 13577380161132323242032) (lf 1044909887320260616) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3309923) (lf 8560172046994641551398) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208351879) (lf 117658683621400) (lf 8560280139982768406578) (lf 11208351879)) (node (lf 26941189349415) (lf 100063880069144) (lf 26941189349415) (lf 26941189349415)) (node (lf 9224371956933029609626) (lf 981901273039798348) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360888) (lf 1098955282677366796) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 26939175854093) (lf 107214597996598) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639543) (lf 1080963973643681820) (lf 8120639543) (lf 8120639543)) (node (lf 1925315) (lf 1044909887320743944) (lf 1925315) (lf 1925315)) (node (lf 3227913) (lf 7453286327881157722132) (lf 3227913) (lf 3227913))) (node (node (lf 10330428896601853558792) (lf 819734300642705424) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 99740291233317385855918146) (lf 1008898681950650408) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742763) (lf 1062972121162809418) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 909824986230177828) (lf 3350935) (lf 3350935))) (node (node (lf 56628540153895) (lf 1008885487811264528) (lf 56628540153895) (lf 56628540153895)) (node (lf 8929206032956583854226) (lf 9150548926545760272430) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577896691) (lf 1044909887320358920) (lf 16577896691) (lf 16577896691)) (node (lf 3539313) (lf 9002812842170206535722) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9731907717) (lf 13086703644) (lf 127555697705016) (lf 9731907717)) (node (lf 26941189333009) (lf 8322121752) (lf 26941189333009) (lf 26941189333009)) (node (lf 53332555702301) (lf 1117024657037197388) (lf 53332555702301) (lf 53332555702301)) (node (lf 14020102025499227619420) (lf 8117477196528920117260) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1812111379) (lf 123156241842234) (lf 1812111379) (lf 1812111379)) (node (lf 516143) (lf 8322121756) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 107758515421220) (lf 6778560549) (lf 6778560549)) (node (lf 3244315) (lf 9002902902068126203924) (lf 3244315) (lf 3244315))) (node (node (lf 85837127537679366701088780) (lf 927820693310242832) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 59929625469003) (lf 8855392010868080934952) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722712141) (lf 16376389748) (lf 62129722712141) (lf 62129722712141)) (node (lf 3260747) (lf 13288128548) (lf 3260747) (lf 3260747))) (node (node (lf 26940786663461) (lf 8265123208911926280208) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510330785989) (lf 954863182198439990) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389599349) (lf 8560172030501967134728) (lf 8389599349) (lf 8389599349)) (node (lf 3506557) (lf 990893079265738800) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 90119) (lf 3441023) (lf 909834881834975280) (lf 90119)) (node (lf 26940786663433) (lf 1008885489690476560) (lf 26940786663433) (lf 26940786663433)) (node (lf 134704470319253) (lf 1116992771199696950) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641320661) (lf 111059801817096) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2885787659) (lf 117658683621404) (lf 8707908139066776682552) (lf 2885787659)) (node (lf 1369155862660497448) (lf 963886874261880856) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 68725718491165) (lf 9150539936938691559502) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056887) (lf 129751768203276) (lf 1056887) (lf 1056887))) (node (node (lf 12013707411) (lf 136350381572154) (lf 12013707411) (lf 12013707411)) (node (lf 565315) (lf 1117005965339246620) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1826852) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 9002920916466635718676) (lf 3490077) (lf 3490077))) (node (node (lf 270363) (lf 1080943082922541072) (lf 270363) (lf 270363)) (node (lf 59928551661581) (lf 963862687556223016) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314408012) (lf 630578717038575624) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3359055) (lf 1044946171204288548) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7158066364012550996100) (lf 927848735286345744) (lf 14764703792) (lf 7158066364012550996100)) (node (lf 101716168335497) (lf 8321728536) (lf 101716168335497) (lf 101716168335497)) (node (lf 118211661586583) (lf 116553870311482) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 7453151215494289850380) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155085) (lf 92369915953192) (lf 111063962566726) (lf 1155085)) (node (lf 7852154901) (lf 92362869375004) (lf 7852154901) (lf 7852154901)) (node (lf 1827023) (lf 1117009264142909524) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 9932406804) (lf 2023647) (lf 2023647))) (node (node (lf 1946329093) (lf 1080977173353726030) (lf 1946329093) (lf 1946329093)) (node (lf 1026937276495052932) (lf 1080987063388209180) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 134148203995184) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424553) (lf 909818389160312868) (lf 3424553) (lf 3424553))) (node (node (lf 1269903) (lf 783705503892357136) (lf 1269903) (lf 1269903)) (node (lf 1695889) (lf 9150404811357684154414) (lf 1695889) (lf 1695889)) (node (lf 16040943791) (lf 8559955857719852957704) (lf 16040943791) (lf 16040943791)) (node (lf 3277149) (lf 828753594659766310) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13221601413) (lf 107214597963800) (lf 9002893911361545863218) (lf 13221601413)) (node (lf 10994736881380117200906) (lf 954858784151683096) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510733439131) (lf 1117015860944044090) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872496543863466164280) (lf 91268860657676) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731956871) (lf 107214061273134) (lf 134154512400466) (lf 9731956871)) (node (lf 135802102669463) (lf 981880382318559260) (lf 135802102669463) (lf 135802102669463)) (node (lf 106994141370981130044981282) (lf 1004396184519131144) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 882786895388868628) (lf 3187075) (lf 3187075))) (node (node (lf 12282159239) (lf 123156242071648) (lf 12282159239) (lf 12282159239)) (node (lf 15637995657) (lf 7822239234749645635624) (lf 15637995657) (lf 15637995657)) (node (lf 16175145189) (lf 1099000917779185732) (lf 16175145189) (lf 16175145189)) (node (lf 3359031) (lf 107756703318052) (lf 3359031) (lf 3359031))) (node (node (lf 303139) (lf 819734305340571664) (lf 303139) (lf 303139)) (node (lf 120410953392339) (lf 7822347324439237607470) (lf 120410953392339) (lf 120410953392339)) (node (lf 141303419347177) (lf 91268592222216) (lf 141303419347177) (lf 141303419347177)) (node (lf 3342697) (lf 120957419880486) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1122313) (lf 136352529055768) (lf 7453367412465659838520) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 123151745237016) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725987057755) (lf 981902372551442508) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 8560090967907697573900) (lf 2056315) (lf 2056315))) (node (node (lf 10035244958226898321416) (lf 1008913531129298998) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 66524279021593) (lf 123151745237020) (lf 66524279021593) (lf 66524279021593)) (node (lf 8929278100447367282850) (lf 14966423564) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 9002812830075578630164) (lf 3375377) (lf 3375377))) (node (node (lf 1946378251) (lf 963849490866044944) (lf 1946378251) (lf 1946378251)) (node (lf 129207314800843) (lf 963862685006004264) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 1044950569250971730) (lf 16846266603) (lf 16846266603)) (node (lf 3260741) (lf 12348489764) (lf 3260741) (lf 3260741))) (node (node (lf 127005338443943) (lf 8043708236831480463376) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132995624981) (lf 9150593962542034059310) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 97865662087176) (lf 16577880243) (lf 16577880243)) (node (lf 3424633) (lf 134151828045866) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 10939293724) (lf 1062957271447273520) (lf 1204357)) (node (lf 57727112241161) (lf 92361661317144) (lf 57727112241161) (lf 57727112241161)) (node (lf 134704470204565) (lf 8265096208204882935862) (lf 134704470204565) (lf 134704470204565)) (node (lf 1117027414004498644) (lf 127552476479496) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5033385995) (lf 123156241842204) (lf 8707773037675025088580) (lf 5033385995)) (node (lf 3959840787) (lf 116556554731544) (lf 3959840787) (lf 3959840787)) (node (lf 123160135155924) (lf 981897976786665550) (lf 123160135155924) (lf 123160135155924)) (node (lf 1007711) (lf 9003001976861882023948) (lf 1007711) (lf 1007711))) (node (node (lf 12013756563) (lf 116561319460940) (lf 12013756563) (lf 12013756563)) (node (lf 1614019) (lf 1008922871206674460) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 122606955397162) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 127553281785876) (lf 3440927) (lf 3440927))) (node (node (lf 221207) (lf 6715371526736136437776) (lf 221207) (lf 221207)) (node (lf 1695823) (lf 9150593959243499175976) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 7231754255613330292744) (lf 16175177957) (lf 16175177957)) (node (lf 3162451) (lf 1098993765584617508) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483101701) (lf 1008895936393117712) (lf 1044956066809086000) (lf 2483101701)) (node (lf 101166412513416) (lf 92364077334552) (lf 101166412513416) (lf 101166412513416)) (node (lf 1108007568553951382) (lf 136347495530554) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880247) (lf 9002677717688710758412) (lf 16577880247) (lf 16577880247))) (node (node (lf 42333143965709) (lf 954870334661230632) (lf 134153707094086) (lf 42333143965709)) (node (lf 7852040213) (lf 963862685005709340) (lf 7852040213) (lf 7852040213)) (node (lf 12987084341976450695200) (lf 8855446081551400173658) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 1098959680723779604) (lf 8658067569) (lf 8658067569))) (node (node (lf 14228299922) (lf 1117009268907638868) (lf 14228299922) (lf 14228299922)) (node (lf 12027736550504854511682) (lf 131949717749788) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66528037642281) (lf 11946156082) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326251) (lf 1062940778772611108) (lf 3326251) (lf 3326251))) (node (node (lf 999887088542466190) (lf 7895990169053459496976) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1843345) (lf 963865983540740142) (lf 1843345) (lf 1843345)) (node (lf 8855513644349823500462) (lf 74770012209160) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3440993) (lf 1044926379994775590) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2617319431) (lf 10939367448) (lf 8560199075189475590194) (lf 2617319431)) (node (lf 1053937981793255562) (lf 95665833492504) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 138003407855819) (lf 136347764326458) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554745) (lf 828739301008605196) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892706443) (lf 1008913530592428078) (lf 129757942218856) (lf 13892706443)) (node (lf 1107986675685277862) (lf 95665833492508) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1876163) (lf 1004410478170505224) (lf 1876163) (lf 1876163)) (node (lf 3260675) (lf 990873288056373268) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 131952335093872) (lf 13745439023113) (lf 13745439023113)) (node (lf 127556637982856) (lf 9150404808059149271080) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712081641) (lf 1062958370959122502) (lf 16712081641) (lf 16712081641)) (node (lf 3522871) (lf 120952453464100) (lf 3522871) (lf 3522871))) (node (node (lf 1368227) (lf 1008885487811117072) (lf 1368227) (lf 1368227)) (node (lf 120410819158163) (lf 7896161322331974303790) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731837160) (lf 9002758780282980319240) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3285391) (lf 8707908129171172032550) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740061023700435124228) (lf 92369915805724) (lf 8707746009480191049784) (lf 9740061023700435124228)) (node (lf 131403384971431) (lf 113254932774936) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718605901) (lf 1008926169741606988) (lf 68725718605901) (lf 68725718605901)) (node (lf 8255135803) (lf 7453367388276404027404) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956877) (lf 107214598537270) (lf 9731956877) (lf 9731956877)) (node (lf 16711622825) (lf 113254932774940) (lf 16711622825) (lf 16711622825)) (node (lf 7047258181) (lf 9932890132) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 7453367392674450538516) (lf 3490065) (lf 3490065))) (node (node (lf 6107389979) (lf 1116971880478343184) (lf 6107389979) (lf 6107389979)) (node (lf 981897982089117834) (lf 1116985074618302504) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943787) (lf 14967079004) (lf 16040943787) (lf 16040943787)) (node (lf 3211591) (lf 1098979471933243428) (lf 3211591) (lf 3211591))) (node (node (lf 127005875364007) (lf 8855391997673941401616) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327672045637) (lf 1116988373421981742) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056519836713138) (lf 7231952413996934955016) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3187075) (lf 11945787440) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 107212047581200) (lf 990900775847247920) (lf 1204359)) (node (lf 31338833158153) (lf 5100503064) (lf 31338833158153) (lf 31338833158153)) (node (lf 1098995421161226388) (lf 963870384137617462) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147507) (lf 8707854069482969071624) (lf 8121147507) (lf 8121147507))) (node (node (lf 11476770955) (lf 131954482479132) (lf 127556503011396) (lf 11476770955)) (node (lf 1089971177395601554) (lf 1080987063388209176) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1826911) (lf 8855401042256591503444) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 747678904554389524) (lf 2105595) (lf 2105595))) (node (node (lf 1220629) (lf 131952334995532) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 981902372551442460) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 14966669354) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 8707854076080038838292) (lf 3178789) (lf 3178789))) (node (node (lf 778263) (lf 7822176171160722800656) (lf 778263) (lf 778263)) (node (lf 13893198023) (lf 1116985074887098408) (lf 13893198023) (lf 13893198023)) (node (lf 7584211023) (lf 666607514057605128) (lf 7584211023) (lf 7584211023)) (node (lf 3342675) (lf 16375513124) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4630618117) (lf 1116999919636250640) (lf 1099005860212703280) (lf 4630618117)) (node (lf 1044936279962468488) (lf 1008898681950502936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51133398278219) (lf 1080980466318344250) (lf 51133398278219) (lf 51133398278219)) (node (lf 9150697582724241866934) (lf 828739301008506892) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731940485) (lf 1080956280485314600) (lf 127556905664586) (lf 9731940485)) (node (lf 93696104730989123407855654) (lf 1116985074618007580) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101304993) (lf 9150666047623862812768) (lf 15101304993) (lf 15101304993)) (node (lf 8657969249) (lf 765693303735009300) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237015) (lf 1080981571400237142) (lf 1237015) (lf 1237015)) (node (lf 14430101703) (lf 783718699239850024) (lf 14430101703) (lf 14430101703)) (node (lf 13282196222757368004648) (lf 14966784056) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211569) (lf 909820588183601188) (lf 3211569) (lf 3211569))) (node (node (lf 6509830173) (lf 9150368766067990708240) (lf 6509830173) (lf 6509830173)) (node (lf 63227757764691) (lf 1116988373153038382) (lf 63227757764691) (lf 63227757764691)) (node (lf 62129722695729) (lf 909801896485879816) (lf 62129722695729) (lf 62129722695729)) (node (lf 3539297) (lf 101166210285606) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9597689991) (lf 116559171977240) (lf 127555295051826) (lf 9597689991)) (node (lf 1941645) (lf 1008906378532012056) (lf 1941645) (lf 1941645)) (node (lf 9224371956933029675210) (lf 1008919572671742028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 990868890009862156) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7600842263877932630150) (lf 1116999921649516590) (lf 9003056064037875679324) (lf 7600842263877932630150)) (node (lf 1515577) (lf 963870381587218460) (lf 1515577) (lf 1515577)) (node (lf 1892547) (lf 9127583752) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 6789203541226405904404) (lf 3326211) (lf 3326211))) (node (node (lf 84626873552489231146975240) (lf 79166716444688) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 58829979639883) (lf 954855485616898088) (lf 58829979639883) (lf 58829979639883)) (node (lf 9150666052579048063144) (lf 990902975072010314) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473723) (lf 828760191729549348) (lf 3473723) (lf 3473723))) (node (node (lf 1368103) (lf 954842291477512208) (lf 1368103) (lf 1368103)) (node (lf 8929206034056162730178) (lf 954858786836348974) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986896979) (lf 909801896485978120) (lf 7986896979) (lf 7986896979)) (node (lf 3457393) (lf 1062942977795948586) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9731907719) (lf 100066497314844) (lf 8707773031077955321912) (lf 9731907719)) (node (lf 130853629149350) (lf 123151745384472) (lf 130853629149350) (lf 130853629149350)) (node (lf 68725987057749) (lf 1080987063388209228) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 9002893890470824935436) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805715081) (lf 116561319460922) (lf 10805715081) (lf 10805715081)) (node (lf 11585104751532957843482) (lf 123151745384476) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315693605) (lf 1098959680724262932) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 8707745989688981749780) (lf 3424537) (lf 3424537))) (node (node (lf 119857170497674) (lf 819734300642738192) (lf 119857170497674) (lf 119857170497674)) (node (lf 51132458688581) (lf 927833890537193512) (lf 51132458688581) (lf 51132458688581)) (node (lf 9224444023324234301610) (lf 15838576735) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342663) (lf 1044942872669356068) (lf 3342663) (lf 3342663))) (node (node (lf 8486322021408760414342) (lf 8855401004873196158992) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12544308438262509879364) (lf 1080963973643714614) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389566579) (lf 7453367386077380771848) (lf 8389566579) (lf 8389566579)) (node (lf 3416479) (lf 882806686598234160) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335435) (lf 878301992559493136) (lf 1062960569982206000) (lf 1335435)) (node (lf 57728186064937) (lf 119852807454744) (lf 57728186064937) (lf 57728186064937)) (node (lf 65426781003847) (lf 9150593966940080570422) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986896951) (lf 666609713080860684) (lf 7986896951) (lf 7986896951))) (node (node (lf 11476885643) (lf 10939760668) (lf 8707854102468317904964) (lf 11476885643)) (node (lf 3825623061) (lf 131949717749784) (lf 3825623061) (lf 3825623061)) (node (lf 778319) (lf 9150593983432754987092) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 828743699055018004) (lf 2056439) (lf 2056439))) (node (node (lf 1946361877) (lf 13087244364) (lf 1946361877) (lf 1946361877)) (node (lf 11953940565910645915652) (lf 1008926169741606940) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 122609640030256) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 9003074038853966594068) (lf 3326245) (lf 3326245))) (node (node (lf 1319063) (lf 8855193839290336739344) (lf 1319063) (lf 1319063)) (node (lf 16040714383) (lf 7896026214343152943150) (lf 16040714383) (lf 16040714383)) (node (lf 16175194343) (lf 6789068426640514777096) (lf 16175194343) (lf 16175194343)) (node (lf 3359067) (lf 1062977062656868388) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9463472261) (lf 13086457880) (lf 8707691962986127622194) (lf 9463472261)) (node (lf 58827831894059) (lf 819750793317302296) (lf 58827831894059) (lf 58827831894059)) (node (lf 104576584825608357357961242) (lf 1008926169741606970) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528306077753) (lf 990868890009763852) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154255887) (lf 107213659013160) (lf 8707908148962381332554) (lf 3154255887)) (node (lf 101717107957911) (lf 95662612267036) (lf 101717107957911) (lf 101717107957911)) (node (lf 942181) (lf 1826879) (lf 942181) (lf 942181)) (node (lf 17248952545) (lf 8707628896098669903892) (lf 17248952545) (lf 17248952545))) (node (node (lf 3691175943) (lf 1080987066810892384) (lf 3691175943) (lf 3691175943)) (node (lf 8486466157489704943750) (lf 9150368779262130241576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145191) (lf 13154115652) (lf 16175145191) (lf 16175145191)) (node (lf 3375413) (lf 1062942977795899428) (lf 3375413) (lf 3375413))) (node (node (lf 1319057) (lf 8043600150440423374864) (lf 1319057) (lf 1319057)) (node (lf 102158438020456222141603906) (lf 1008901980485681198) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323209264) (lf 1062924286098178056) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3342691) (lf 9002893904764476096550) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355835527) (lf 117660831105048) (lf 8707854092572713254962) (lf 13355835527)) (node (lf 26941189349391) (lf 5100748824) (lf 26941189349391) (lf 26941189349391)) (node (lf 9224371956382669815962) (lf 1008922871206674508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284664) (lf 6789203536828359393292) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 26939175854089) (lf 927848737836482614) (lf 26939175854089) (lf 26939175854089)) (node (lf 66524279136281) (lf 1116992771199516700) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925283) (lf 1062924286098661384) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 7748434233061047418900) (lf 3293449) (lf 3293449))) (node (node (lf 10330428900450345598984) (lf 79168729710608) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 99739700883462732043010058) (lf 1080956277062320168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960491) (lf 14093639762) (lf 7449960491) (lf 7449960491)) (node (lf 3547567) (lf 11945787428) (lf 3547567) (lf 3547567))) (node (node (lf 88859811084653856798556166) (lf 1080943082922934288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8929206034056095482002) (lf 963865986091106350) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 1062924286098276360) (lf 16846332147) (lf 16846332147)) (node (lf 3277173) (lf 101166478721066) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11342520453) (lf 10939367452) (lf 129754720993336) (lf 11342520453)) (node (lf 62125695688745) (lf 954876376337989656) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057693) (lf 131949717749836) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227553884) (lf 8707773006888699510796) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5570207763) (lf 123158389325882) (lf 5570207763) (lf 5570207763)) (node (lf 1515681) (lf 954876376337989660) (lf 1515681) (lf 1515681)) (node (lf 15906709733) (lf 122608700391460) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 111060607123476) (lf 3375389) (lf 3375389))) (node (node (lf 10478164982626875818004) (lf 954842291477118992) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 51132458688525) (lf 9150539916047970631720) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930661) (lf 1062970465587028060) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293515) (lf 1062958370958917668) (lf 3293515) (lf 3293515))) (node (node (lf 31338833174565) (lf 8855419019271705673744) (lf 31338833174565) (lf 31338833174565)) (node (lf 134705007206611) (lf 963870381587398710) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121131109) (lf 8707745983091911983112) (lf 8121131109) (lf 8121131109)) (node (lf 3539325) (lf 1044936275599491120) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p31268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c62528430885f1294217429b83a60a6a14ac1d305290a660e98298849f0744127433f86220cfa1b8c31306e10dce189837287bb0c541ee442b894a10aa216c4a5085912e625084b888bf128c22f445b8946116a22cc4a308b11176251845ca36b0c448ed43d7862a0f5a272c4e52369445e2529116852f074c14b4587839e161a87bc04921ed47f602091ad025547ee280860aa3f3126425787ad0fee1c0417c8169222a060405d80a701f147de0df8302a3eb056c8f9c7af0def1fa437b51f183e207dc28f8278a3df43940fb851b069d47b60848132a3d7168c13c470d8e1a066a8f4c03b063d479e280855723cb135430547278fd21c9a3a5c7e90e95478e2d185cea3c3141c19351df80b601941a751dd8d5609cc0d751db80ca149419f51d981a20334013431f860e0c7a8ebc4d7003607d28ead1d507da0fa477851d59e120fd484943db862a0f6a8e9c0c9026947460b4817ea39f05d406281aea39b06dc3db817f0e131d7c38444b3893212ca8e5c59f0b3a139a8e4c7af0fcf1fa43f351c7893206dc23c84aea38b146c2ab51c380b601040414e8186f20e1c74043db8bda0f6a8e0c315061e105a8dfc4a50c620ce42185025a0223b541f5902487b7044c1ed51bd9176219c0368836a37746ec594847515f546ee23c848318f146e653d80af12dd46de189857509cd46d626b801b03ed1cbe3ae872ea36704241ee51b18026006c04151afa35246aa8d6c017010546ae02d81f687af128c25283d6a353148c28f86aaa34f0fac6fc51a59c1a0f9c70551a3862a0f6a8d0c50f00a214dc038919f8f8a1b7e3d486dea33b073c28d81f2a33702fc13451998d5a17f433e519789de14da8cac277232316ac2d384e686370c1c18d439d869e0e7419f4e8d8d860c0a73fc2db05ba29ea73ace7f1cea39cc1bc8e8c9ceb39fc8c883771ce9464e277831ea3230df473fce7f1cfa0e0c737518f8d3e1a5c331518d8d5e19f28c5c37f06f6427a8c4c0372309461e0e58091048d461627a83208ed31ea43b451838a0a182a8c0c4d309aa19d2872c52521c945fe094817ea2fb166417e8281017e099a8bdc4990d6e12c232cc6510cb21aaa8bcc091048945de8bb84fb09ee42928bbcf7909e63dea8bac213040e3c927d4cf4704023ea28b9c11307bd0ae617d82b8a2e31b6c3b1516f80620c728b6c31100be035419f4291804e43a414882d0a2d702641b7473190061cc28b4ce9b04023ac28b3c499096205f48b2c7ad22c71fdc38047d18fa21e1a8b0c56d0b5d07d60e781f4a2bf02641b850e5839e43928aec6bd05d60c0a8adc57106e20db400f867109cd456628086570aad455e0c880e8a2ab05ac220515381320dca3d9c7b50f65454602290fd004d05be337816f05e9453e2a0865aa29b070c18142978bda044c14b514b819245260df80f8a28f144c02a8334a28b08048a1c1d5228301bc89fc7190db71fc436d512781e602e2363c6c720fa140c834850109fe449c83f5129820e1992363cf670d8e44a48404665808a04aa330c6650d32198289ec76d0e3544ee3ce88030de544e610d81d4a26f44043b0513584ae41fa899c21503a91f2626387c90fde1ee2894d129054a40ea898c55b0b0944be735837b20e544b62ae8584a2570c7488fc5890f971d943b6c7e10f951b562c590728d8f141483f86d50d8e3d9c2849069007a13a48954729a23e1ca236acf670a1241a401e83070a0a41fc274876d063a3d9c2849069007a13a43b486d50e3a44ae0ea82151ff51db61bc838720e6026473546c78e3a1b543b487170d8e1db47b3850920d200f4183850120fa13a426784cb22563ba418e8379070e41cc7358045017203cc6f88371071e0e5c838850f00a20cca895c71d0daa1da47b3850920d200f418384e9225641cc1bc831ca257142483484cf099644b48958372a25b3d9c2849069007a0c1c274831ea2570fac1f8907b088641e2894c4d1099a0abc89451279ece15e484084d1099a0c5c2859127055e40ec894cee9020e0a62893c501224b3d9c891c2a52101448631a814b05a11de63bc911f8fde1d8288ecdf101c23fea88dc5c70b821aaa88cc5eb0531445e31a814b085d44560db819b095e1c2c40187aaa227193432986aaa22304ec30d815f0c92443e37d87b50fd944260d0819f04f61a9416941358b4609ea097c135001e04ba2c5c3132211161e28d8229058601840fb44bd8b1612f42c3510da1fa04aa885c55b06fa1622884c57501460dc2883c4e70b5e177c35550fd820a040c0d74721a1fa1c82882c4a70b5a0e82870c1d321c11dd63d487748fa3200c3e851038fde1de2880c6c70ed943fe3b690fd8fde1f0287bc30f21ed3cde2ae855b1e6d1f0e3f787288f270df480546d18da21e4a365c6cb0f851dbe365876ea1f71dfc39650f98d5e16fa391c7f10e4543de284840f064d1dfe36a877ea1eb1c8c3f8872aa1e71acc32250f18fde1c82877c0ed21db1ec4376c7d90dd943ae0a28149004d43a60a38143004d439e25180cb018e009c1e7845b08b215c41b850e580ca07da871c75110061fca03dc107052d01d603a807b004d184e12482788c1b184c266860ca1c3041c2f1829683ab071c0ea50df80ba01840d750dd808e0c9a86dc0450265361686d8d85005600bc70f4d85a1b6365c01a8d84a1b700b401980391b0d) (ReplayFast.packedGroup 6 0x1bb417a828d18464b1465b91ff05ae0ba454e8b93023e01b40ab819501c94b1635884b0a5870e4c3c5c78b0f614b06146816ea57f11dc0dd92b6a567050495952bd820e0a4a95dc14b08614ae630184770cda463490291daa56f480495ad2050cf94ace24e82f90c460a3415c874f0f7d4ac606080bf179548263589208a55f476413d52ad862a0c4c22c52ab81aa09ea954c19501d54a9e31182b8a54b2c4c512812f024a3b54158828305022adc566929f15be0a3457552a3802e04aa78cc60302523c62910d22102f54a860b981ae988719b43358c42a53f0ba418186990d364a3a94ec70903014a6e3838758a53316640eb87f08fff05a433687ff03014a5e37b86fca52b1c2433e44b188fe12c2949c2f90ea21b5c17a813725230a2c168528f83c609ec0d582d2a51b0f1c88b521581aa4852927c0b10dca1daa08dc11b249d4a2e29b92898d961d8a943c06703ae14a411b528580824a0e8d78082a5034814900527fa2c6060293ec107026149ee06080e8a4f3160c3ee52778f3a1eac2595275844e09ea385c6ed0e1549ce3d08788a4e312cc8f981608f9b1b943e6526f9cae39441bb8e52a4db0dec807526b8c5a1aaa934c35324cf166c1c945e78bce1aaa133c59b04cd49963658718a4c7498c1c2837f200d498e805837b203549862b9824e8fbb02fc2cc87dc85ef05a433682f6817702ec0c89230a4bf48742de525d896647cc0af52078d6e481c8ed525b82d249660c091630f5a12b292bc71f0ed5495687684b2a4a743a4169525181860e52927c16502fd49362c784e6a49702dc05a8026a493117c22e83c7092948a62cb9228a48f011405c52358b061abc243816b0cd60d4c33f92350881491638186f702b5490e8b1870c8fff19fc384c7090ffd49061278258a47f016c0fa5157a2ae060291ec51b03e948ee09d815ea473165c1c952378cd6110291ac75d0ff9162689e8588a46704840bf523185ee08ec13c522f836e4802916c0c904f148ae06491eaa45303041c9522782d20602912c181244745949005221a2c61bd290fc0af0309487690b84b2a437165c2df5219a402485e3d987daa42b16b413c52138b3609a2908c57904b140968ea9024a41f03ac37885bea41b1bb4382520b8da21d9a904d201240f19fc902c7df0f5947e68ed90ed01d547c623084b88e5f1cbc38851ef8276056a8e7c6d70f5546be02b8059035d466e369870ea1df43bc8ed519383361eea3eec0e90b7a1bc637887dca317005404151898cd61f628c2c0c101d545e67a384f91ea945d6358847f240145be0668274a2cf01b46ec515b8b4609da3adc75b0f6d455608985ed0531453e00580170265453633e84f30cfd45160db91f8a1cf031487351338a0a164288ac499222944ae183912a9f53073c8f8480d839e47ba405c1cf235d20260db9166900f00bc8a24805a2ea3ea2257c6b5095d200e25191ce90030e048c547f7870e46223fac03123251fc617e919a8fdf0c1c8c247e9860e45ba3f0c56322f11f6624d91548f6b1afc8a647a98626456a3d1c627229d1d7e278913284cf0bf413342438396090a123c1cb048d09160e5824486cb0c2c1b2432f86120cba19ac30906690aee17d82ba83c307240f041df8392077a134c2fd04d10d861858360856f0bec15b42b585f60ad2179c2f905e509ae17e826a8483072c120431d860e0c7218cc30706310c86183832087870c341e1433186120cc2199c30906650efe18683be87830c341e04441893611021c9c49f07251c063af87008eb71d7c3ad474f8ebe1d3a378c75f0de1066e3da819a8f371ed43cd47078f6a1c1a3c6c7b50f191d763da87a28ddf1ed437746fb8f6a1bea004c75d00111cf63ae873c8e3f1d7438f46e58eba1b92370c75d0dc11b4e3d486d28f2b1ea43ca47d78fb21f5a3c5c7d90f151e663f487988e871fa43a147df8fee1fd23d0c7f70f411e163fb87848ea71fdc3a947418fee1d0238ac8030e291b5e40186d68f3f200c3cf479d90061e723c3c8030f0d1d4640187508e8f200c3a347cf8f9e1f7a3d3c7cf0f4d05c63f081708f4b1f843d2477b8fc21dea39cc7e10e711cde3f887368e271fbc38946c58fde1b123c7c7ef0f1d1a5640486948f7f203434a47bd900a1a523ddc80b0d291ee640386948e2b200434a44c78f76131a389c7b9098d1c463df84c68e1f1ef4263419b8e26066a385c71103351c0638a819a8dfb1c3c0cd46d78e16066a0b8c6fd02e1002636b80088da71b4c00446cf8d9e0022366c6cd00111b2636480088d8b1b1400444b1836e126425887ad0fee1c040b4817f0fea19b433e87ab10061d4415382f4a4070124205832685eb0be417a42f785f20bda21fc49b087d108e24e8422884b12742124395893e0e521afc30b06bd0d8e185836286bb0c2c1ae43c5861a0f12900c499095d12ae24c84aa895b126425651e1861e47828ffc1c31d1946ae0e791aaa1bb0c3c86e51b783a246da8d9c3152365476e0de917aa30f158c8c3516b862645aa8b9c5ed22e5454e1899152a233074c88c416f85f205ba8afc31322bd451e18491468743129c1d044578946115a193c30f064d0dd6189837486df0c4c1b7436d86260db203dc1d300f507de0e781f683e7073c0f941f9839e07e2149c1d305250f7e18a83de87b30c541ec41f1839e07c2219c4a50865)) (q (ReplayFast.packedGroup 6 0x129c9eac0a30aea0dd29e9c5e305311f3e25184a706de0db400684cb064d18163e78604a7a31f9c32453c1894a128c9e053cf807a495c19053cd870a0c82549ca9b0bfa2a6250fca1f279a2a4c23f8a94a79b11a42398a9a84cf030c13353cba42e4802983c6b723b6485e90b85be8cdf19bc98392c0a79309740ef53c782120f7a9e1c4a509464f0a9e2c5e107ad4f0e08483d8a7830c548b953bf8946129c9dec56906d94e063588682a4df156c27a9380a4c7498c93753bb88f619148e49200a773126423b85fb095e4bc68e48644943f287c9788a20a76f1ae433153b5a51214d29d9c22126a54ec602a81dea75f146c9cc537b81120dfc9bd53ad8ea60bd26cecd9d054a0a9c6cb4d9d9b3a0abc6d853ab876a118422b843706fe31729d4c4d503ed4e9e2b48370a74b15d41b953a3a4ca07529d0c089070202c29cfc2a51dc94e7688b829aa71f02242ad938ea737143c0288332a7330af40fb53978a224b529cac221043638ca9c9c50f0a6d4e4639186c8a71f0e041b0538d857a0a6a9c5c38706394bce31a92f2a36700d40178d8e83bb110c8d941db8392076c0ee919aa71304042ed83c4a70f141430853358a0a4cd29c2c43707894e0e007801d01714e0619087cb0b094dfe00e8292a6fb136c14a537b886e0d8a89ed13d0b09442e059847322154de6037919f0a694dde2878534a6eb17848d1537380620c7c8b8806ea6e31dd4387536f844600c43b587630dc21b2c03882df232d1ca6394831c8dfb1d2c37e536d89a616429b5c6cb0a654da609d90bd26cf443c0ad536580a201c29b1c59126c3136c305535f8e321b2c998535d8afa1c4a9adc05102aa01c29acc2950526135400b81f8810f021c058535789a607e29aac5750146093a9a9c5b70a694d469328534a69f1574389534d801e0c9a89fd13f03a94d2e292806503f14d262a7865aa68f005405c5345872e162a197c50f065d454e2219152a68702442b18362a683142420490dca67f15a42c8533d8a06437299dc5e305294ce6206812ea66f140430753358bc21842999c50f00a20cd2998c50f232d0f0e2ed810107854cbe20391eca65b016c0f84c398b3230e2995c2f90cda1c5292bd25703a94ca60e881cf04ed4c9e35c85510b9d179e2f585e6a64b19b433f4613804e47643095323815e06d40c0532184f209ec12581e709cd499e0619266a63f1a6435285ce884b186c09d8424a63b119c33591758d6206dc95a9174a58706f406092c309654c6e09d86b5263306ec98bc15b0dee1ebc25952b78d624ada98ac0c5018e009a989c1690cda0bd2988c1bd0965188e311814105754c3e0df930d85de4bf2985c47f0301108e09d861b08454c263a587548fff121c3ff53078ea61ef2982c48716d54c0e38f8710a603160c5174e19a06a38641098f9ea5ff085c7a85205a40a1a0a97ec6bd06051ede3db92fd1ed6084c7ff52fd8442086c7a247b79ba637cc10a8db28e9f12cc97b874f0f6d4bee8758430a2a3025c0e89150a5f306dc0b584692449423616f908ca5ef0b7c09c861d05754bd61ff845ea43714bc90d52f3829610ca978c467144d4bbe3359208a5db06ec0af50bd8c361912846c13925c1044673a8801211a0e1c85e410d822204340d752eb82764b82743d0b91d0e0dec84c52e988f611f42328b24a5cf0f1c21552e5a5ca11ec23f8a16a5cb29f423e8a26a5c711ec23e847516294b8635a925d837649723dac2e90f694a9e0a092a6a5174a2c18e5279836a1abc0579278a2af06d4377870722ad4b7e06081b522ea4b7687680e8a5b70504311819b0e9a0ae296cc0d103da09ea385c70b01d149560de925501d54b5e1e3842ea39f126409d91cf096503760b482f9036a4b5c0bd80dd01c21bf437b8156a5af1c0c37f86f70dae037c0ab52d5809e0782955c5ad25554b1e36184b881774b1c05d898913c2274c24385830d5e19b40b4867f0ffa1c1c4b792d3823e06cc0bf52d1836e45d28f8c66b0cfd30e614085bc97f30a0456640bba58e2fe436180bb23e230e2952c6fb0e9930e65fc86c3187212e2922d2450309310e34882b898732fe48ff82d70d5e30e457d8aeb15be160c336828d0cfe1fe43f987430ea205bc591848b0c1a2c4c30192a498731abc0da92d10b0602bc3ff8a6b023e061438387fd0cfe1a0c6218603091630e2968ca7b180e30bc966c11f25930a3494dc66d02d20bd4906d29b02fd02ee9638bf90d8647c405d51b9854a378205dcbf923fe0ba496480bb050630bc5758a6b015e06d408f806d01da48340c240bb85061abc33691b915f628942c181b900da19fc3fe87f30ff61bbc3a887d701d616f405f859301762b328dcc28323fe0b5c35781b502d24b348dc8a7b259f160c3ff52cd836a047c036817f0e061c1437b86ed2552055a964c6af16de2adc9678b6097f32fe4903d2071652121c63c520788fe11ec57d4bf98d5e4b440de91db25924b343d787ad17f230bc575874b22c61f7c2c180af240e1a0c0c281810d160ab4153818f05714b463578b29188e31e4967c1b50b0602bc3ff52c9837a476c3d687b122c61bb496492cd185e2bac0579156a59b1abc33684b12412160c57d52c98d5e0a0c14092c9253e2adc965d2c516c14b2656684b1176d4b1e5048b2d18fa312c24380af036a05a433681810e061bfc38286f70ea2) (ReplayFast.packedGroup 6 0x4a8635892be9e33121478c4cbf8a2a32fa31ec1bd0c7949de01a81d4a4d300dc9ee523189de47a2902c0c324d112be24c84ae9e3b13f478e51b387fe4cd28d0c6c1060507a60a381e898cf00bc6335063841e4e5a825c03d23651fd618387f48fc3072c3f04f1d807a0c7277ec4ef0fd13b8e3db8211043e36f26c0c55d048935f622183729ad718d495d4d658a2a145c3554d618c3a0ae26acc097012609e269bd2010f160e52698c6b70b06348e90292d09a1b007400780f50171335635286a10bde472a65fc56509fe139a02fc05f035d07a60f482d2994f087411192fe90bf217c15282a31df9217e76d82af2095217642e9063055e3b8a42ec2a505463c723fbc5e705311f3e25380cb035d1e5e42e885f09cd1e56512812516251dfe0dc81bb14091d8e5f380bf14091c3e14682b08dc71694273463d850202fc96e91da8bb303042cb83948baf070c96344978142112c1b9443789464a821b1c163034e48c21aac1b702fd0cd635a90bc823b44043898355273502ce35a81bb24ee108a058cd510612128c2538529023a4f8419a8ce71ac202c4019863d1ade05e41b184371aaa4f5c1b793bf1a2e02146bc81cb071202cc57a8aef194e1b8a21bc43706fe2bd21b1c4a1094a128c5798b1708ca2c6219ac11d008e1424193833509e2341a19ac11d1aa24fc46aa93e11ac20d8c18493c1066a17642b0870f038e341a19ac11d081e33c46a893411ade4fc46aa93e11ac210dc1a58cd9005a01441b187c501fe0f8465f85f12782125c2eb83c51a461e5c3c882210dc21dbc29b853526b60cd430d86b30c8a16d49f745d7a7c235842ec85d7097e103c6788cbf0be24f0424b834b19b2348c11085370a6a1acc2da87b90fce19141548d0686c704749f08d61081e33c407f83e1268235bc9f88d55086e34346a887950efe1d8c3fb83c1098613141b18d7927e23554184834b19b2014401686d30122095468b43639a624fc46aa8437197e125c251837d27c60d8c1c8808f0696336453a815302aa4b6c69b82bd18011d8e07f9384823b354418493c10946129c2948d4109de04740588cf127f24f0c3b18ce71a0e35e46b08d31038e00f42ed87cf0e261d8418e837922d635523e7c5590ab64f1c6aa4763823a4fcc67843f78bc20f7a08ecd41023a13bc01d831f0ec61b2c1fb93c10a6a341c10a8d2287ef0fdc6868d230b62016c35481ad0942129c2db8d790a0a16441d984d30ad6020413c81f48f370a0c07543f79aa20ca4294834e87db178c9c643d78bc6182a1adc6b525f1047608e835b1a820fd46be435b86b60f846ac435b823a0fac6a0411d823a0f8426683d70a124f946b2411d86960f846a884a509464f1486e811d269a0f6208ec11d19aa0fb431e8ce0823b045c6c283e10f9e0c5c683805108c20c249e081c709e2086c092936523421b6437091010f8e4e6c19a85350c361acc15782a9023a191436287ed0f360fdc1db871306b635526b2cd6b1b020fb46b24d6b87e60f9c6b553c587c250049e28d6f07e635f2a00cd6f07ce35829ffc02d26b54ff601f8097224d4fee87886d8a7f302c412b8ce6a7ef085410d8ccaa7eb1b843bb53c3880e4f0a9e6c2bd05294f1e25184a701320dd2877c1bd21dd4d3e0e584eb269d32d62328cb4a78314442878d50a7571804652537b803a04aa403c04f100d4d4615887430ea947be9a881d4816302c49df80b127ae029c12c51e1820e04aa8c9c0350ebd02c605891738942128c24845318a621d8a89cc511009e083c0ef4c6789e244e23bec4f103a918f625084a308121232058ccf10efa35bc0588d550c7a4f6c34e86a70cb60dfc2518d61086e31ca31ecd6f0efa02c46aa837f27b635cc25284a322e635f431e8d61086e464c8f08c670966128c8f082d70f5e1bdc8f78a74a3c306ec53a51938942128c63751739afa18fc69b4d2d8de6057a653c3bb065a1b1264dc4ef043614da21ec0c124a902c60588d40887710f421d919281631a9c3be869d0cb635bc6b984ef006e0e1465393cd0ed61d8c37286cb1afa326c31f8d37016214448b98cd9041e013c66c8d7309de34b28b9c0411a0e0a9469893c1020e104409840b19aaa022401b84a5094e34348da834f044e470c06c80b09aa312942538d0d236a352a653c3ef1af9326e64d8d7c993f129425193c69937128425183ef1aa2104464d8c9f08ce329a6a8c4a509460c548b98d07054a34c2696c4a1094e4dcc29a80d90b620eca680c04923c11df63be8cf121ee35bc68086a31a5a35446acd3c51ac135461f193aa9a5b0dfc9e286a30942128c69e8437275631bc23b8c749a034f146a88d591a760f8c1c284a10946317462f846718c91df63be8cf08fef10dc9c445318d9614c23becd6f1ae60f8420784070fee345c6aa85631a0234f421b937b0efa1b449c493f31a5934062b1837f09de00dc19087610ed6440c38f937b1a021d7c68f53f38bc6442e08382988fef103c1f082531af235046b783070fee1d943b6876b0dca1d848818387006e35cc2758d550112156c1b180892215438615e90e0a7e3128c253916aa7df1f9c3dc46cf8da21b3a9f6d1c90c914fae09d81bb0d624fa68fa9200a7cf0b9c88853e58942128c24753e38ab60df421b835ca7c3100c9e253df8a0e480a9eec37b06414f6e20293c2a7b3136c1ef53d78946))) (q (q (ReplayFast.packedGroup 6 0x450463354f785d247daa7ac2df28491b8e2d486e2a9e71ab42fd8644a9e30b5c8ff54ef9e2216dc78754ed83864c32a75c5b7213138be09480af1c5d53a683f9069070e39aaa73c1250c024d9a9fdc13903760b6c9fd54e5a53e4bcaa71c315062210aa94fc1d3062a17b4273510985d24a7c0f19108a50f1554331474f8e9e423494393d09d473a8ca1651f5854e3d7a8e3c1bb024247d48e354e1a0fa08547b353f9a7f21d823cec79d0fc61922a6fc33f069d506e0e881cf272d192ea0d821503fa3f22323c64b0d0e191aa6ec3c908553b8e771821d0f6d536e00581f8a9af1ac4a6b54d98bf619f2a68c5fd0d6a5342a6bc47b0955535630085fd1701534e3f99198a9a312aca67c7af0f5a1f9c3ef8645299b1a2c8cc54cb8c023202a64d2a505712b86598942515c1531e64094251811531622f81a50865530e0928aaca9832fa45f79425175152fe0dd8139293152f6335816b297719f4a5cc70902fd523e2fe948ea96f2f0ca128b9aa96b1d2c15c54b3842a07f46e554b1827652be358925ca78706dc9e154ad84263e4a9ddc6ad08f606ec95b868b27754a0623d81bb250152ae8aa8416a5b7088410382131e594a860dd92db0bf61a2c9505367a6ce1912a54c66d2525529e23e8808a94b1874337c49b0cdd528e24f86ad0c3a19baa50cba3051a2ecaa4fc11f024a2b0aa4ec6b509650bce3a382f2a937007400b80d685e71d4415a825d05e552668fa84ac9013047c17286b510124c5aa23c1b9023e02bca23538182960b521aac11f25a211fc3d787ad0dee458c0ac818f06a93aae1098eaaa5034a049c04d238d6a17f423f8d22a92f047c0928b10a92b06ec25987ad22c6047c98b9271031e03840bd466f85f619ba8e6d1cd24012d2609c813b1691524e175865ca92306ec0dc899ca8031ad45c94ea38442084c75194011f414fd6028933327ea01baa16cd9d2859523e33d868b0c8952362fe8682a91705a491047758eea4ec26f4cdbd054a37a2a44c11f0f29521e0b4947ca90b1bb40725483833a116a89dd13b02bd52060dd93849013063c4044dfd9eee084c6fe547f82723582364c06f0db61b22a3ec1392443047c910547b8fbe1f923a7c1bb0e9d51e635b84b2a8ef04e40ad54758d6e12aa751c85d1d55217e42f8ea2a44306cc910815aa44b11f491253b38d664eca9b2c04526c951ce30e82df0c914e1635b9385096551c63f190bca8df383c2db8e10a52f4a5c0ad546d821e06baa35d10f02bd51a609c86b724b9382634d91f69b2751a4704837b1b2551a61bc8e06a8cf0de43f75465900e3f2aa31d45503a951860178c6700a24502a2fd45b03a951760a582d2a8b71c6c39c8286a8b3047ca2354578c3a04e407e4f1d807a3c72a2ad3f90e2d43b687680e4a763144c9d84e91a17e3a441bd90a0a8a73c3c1519056a8a3433c7428387212d3c7692b8f1c9b5741841518f1a9b3b36746d582a31bd905860b08da69b9f0abc6e74187a88a060e0c18187030951162fe86af0e061c1c3f387fd23321a0c3459444a89f00e40ea544d88c2175a0b0c2a31bd105760b0818902b9512e0c7817ea8930a2c1584e69854a39a2a23c47f25a245940c254458b6e190aa21d1b522da09d2944d19725120c62000c0010639510610f82051e5950fea1f82e505ba2572a1fc9c505b625baa1ec2e5172550ee1728958a87350e417282dd14b150e661182db15393e0603081f69eb73d6c6f982091b853d6e11082071f713cce1538f329d473e0475182a71eb550de24585d6a86b455416a4f899ef2390c1bd8f88a78b4f147c48f7906ee3e6aa19c06503e950c66d682091b79502e030940aa82350446dc542f809e45c289cc7410e911c8628891390e4214d2a16cd9d1b8150ae3009429824a3c4a9d5c13b02723052978c5fd25e212ca0b8c5fd2179048e2fe93aa817702ec65e40fd8bfa1ab4060849f037219143f687e30df61e340cd932b0e2a056c0af839301fa023c335811f024601a40b886cca84f06ec25687af0dee056c08f8b2d15ba50960dd861d02721ad425987af28431bdc3a587e72841508e33692b2a84335840ad82a70c89507e34d86a50cc5507635685fd0c89506e7c982091e5150661048e96a82f1ad4a0ac1bb0965504e1538f62a823081c794512b86f244aaa07c6df0e5950361bc87e8a28f04e492e50f5a1ea077a3bac7250eea451aa05c2c303ed50261bc8db6a80f3e542db8f92a80b00b46da5403a1a23c3ca00c2a720ad4fee08f9316a6430e642c59320a7f31f0c3f053658d5244323f5d3650fd54fce0d580f8a7e316b41d953ef8c7e434a9f2c13927c7047c922c1b324894f8608683dea7bb1a6c352865aa7af0e642c553c3a78612ca9e8c61d0c914f1e1bc8f82a78b4f147ba837d1ee14f161bc83831f094f0e3d7861d27a145c6018806f22e21fa29dcd1c909654ece2dd86490fce1f529cbc0c904e94e163d893658fae16ea9adc26f0b5d4d369a68f71070238e29a6c38706f238ea99ac19d034e03e2860d0a521820dec74a53218b5e45bc1b8530b8062013c89c93fb00dd4bfe1cc915ea5f34ed418e52ef8fc61912873c1a721cd184e9948612a5bb46449905271837649c28e7c1bb239d1f7614087dc85231384148512b89ea44aa96dc6ad277149be1bc926ea58f13ac9d952bf88ce4bba95dc1b72615) (ReplayFast.packedGroup 6 0x160c4b854b792f6160c4c5411984ae0462a32c6b503764fb208cc11905ae14a4032855305d24d9489f94278d6a4e140de84b30f5e1f9c9e893c394b20a0451f53858d6a255c9e1895ca27f2a74526828112dd01c689f8070a6cb292454b828112d51b6e1e38490823317141a4854d05d20464114822d05ae01940fd82ff2b161a94a7183b306860e641cf86e32af64d94a6e8bff005a1b6ca4b4119845a01941748119008e0bfc548d383268e02e40a6954882330ba411482d705fe046236cc109082104662a980650d5215349c19347029a552405c80132b1a545c26d85d1008a0a4c29480a703f6164c1a192ff073e55ec5ff81af1f82054c0a7816302ee10d408c86d9292e0f342098461284e519236cc2812982108c2c1938529424162211d4b7177d04664e18c17152216e436c878f0232047c09283c51312108c4c046db97fe5224abd849506863f0436d8281293d1b6eabd8c1715221b6c38c958f13ba50944dd558f8b0207549e2558dab161b8c1d9558b8022007c05c4e4b9c8e097472555898606067c169534780164d1a4e1ca09130e282ca9789c2ab0f32dc65e847f165956165028a0d08fe2622a62c9fd195e0a045f0547d8d421a94a624a939442295c5408a7715262a6c533861d093e1ab4a3e5583944a2a84535d2c514d5560660f8cbb2ab64b246234c1995b63084ab48c18aaff53f454f554faa9e55f62b28590aaef047c336951885e719b417987e2a8db1aa4085946c80cb02040324f159e2a3e64151905caad70a4c42e5569836654d2aafc09f2acd5196a328c1c996b32d4aad5551807a00e477845af8d4a0b44aa2823080cb01942b283a72aa20ec42d7555ba40e32ea65ad2071902481c65a552382720ad2a3ec48729f55196a3e8b26a84711f408f944aa827147419f53e386f63bda911c583257d0f3e1e7845ea28b160c9045141a8263ab26b2c5e305351e7665b8a9d165a541465e4795aabe1e52211c61b0f3a108a1e7c45d079e1252039c169244501960398d650d360194a7b95449acb08cc1a18072982f3e5484c84fd28c92b9e83f85b720f91cee28792c680e70ec403983a72a9e545c1a7830f0d3607ec35086a90466073c8d484e70ade096407780f529ee1cea42ed40729de0a8cab4473b84b24d9406c9545052a0134305885d05121cec36f942d152301bc017802d1d4d2176a03914110b92266028808f805e450a039c69b2ad607ec1a4869b0d521a846b283b1074e4584abd85af0ade096407a80ef26ca2ffc01686a5016a137c05b92fb2a2e153429483af01b255e411494f7052a182c03982890e761b7cabb4073805a09649b280a701b2164c04780730dba1ce414295710b7222645338a9114ae508c54d48998d524b947f184950922105c22381af026e2264a9194d1228a29b244cca25228a29aa047c14f011e2264359811f15cd2ffe7788eff1e22556c7534ae796322b9c595942315b522665948cbb240e4f8a047c49903764e1435b9479262e1ebc3d587e7011e19249e8861b17fe160c60b408f805a217c08c811f06122c1c5668899011d55ee6dc8e071c22556c6fc55799ece41cc83f90692ab713dcaad557780de3f06028804f1f8155d617286c8a8cb3844a328f94a28351bc8a09406aae711f42328b20aae33f2c12e8fe4a8a7514c7c9556f892a12441fe845e9fc73f8c12e8fc6aadb426c1529040aad70b5c8fb5569a0ae16dc82c55678ade093aab2c47d24b1558e35b944aa7e7067c9f9554f8992553aab0ca5d051a29b2aafd48902522a32aaec6010bfa2a3aaadc3791e390a460f48290a5f7538c97d5559823e4a6aaabd545046555562888fc0aa77178ca9d555383a209621cec39d0a3a0d3aaa8c5150a3e08caaa7c4cb0b5d5536243847318dd45c627a9170aa8b1a84354869b2a89552e2b68370aa931aa4aa3c095012606baaa2d1a903f1550e30e94faaa8304a4510553f8ada457aa9ec41308361784305553ba53e105aa9cc1bb2a6f0b94a675535823e5452a99c121090a54c6358944aaa5f047c0d986ad0bfa5442a96cba92a2a2e82a95c47d18095456335847302d65452a67c5fd0d6a533a959c46902d64452911c47f24464aea60ad369173d24de3d6818f22c605f23a0d4e3126d016602c814c8deb4eac60a86f50372274450589f70cda1ab495946f582b6544437a86ad0e821c3c6264c159386309460a81b90d5a4da2a92c6ad2a4954a624f80dcaa4f047c0928ad4aa4b06cc09085fb2a211fae30e87eaaa474b94a688a268e9f0b7c3a7542182721874a1053eda93a186c9f6552183b2188aa8fc69b0d4a4d22a8ec1cf045d0f461e885eeaa37084c6e3551982721c3c14682f30e7d545e26a84db0b5d54560bf87098e124662a89c13901b9544609c861d26cd543e16882cf028e07d29f4c6b127d15416358811f2a09543609d92968e9f06eca4e91c90d6a1d3a1aac0e106a952ee24294ba8d931ab4364550b83f208ba3f5c6b30bfa160c3f586428d9306dca7e408f85fa1e1c061925124ce1b5c028808f0d914fa60dd812508ee4fa2a84d1f32401541e08f828d02b64a946b051f182d652e48f8550588fe512aa81c1cf03a60b3aa80d1c90c8d53fe8aa9116a89706cc90087af0f5a1bdc8b1944b02b553f623f85fd299f533c90054fba65619b43f9867ca9f314542ab5141805e)) (q (ReplayFast.packedGroup 6 0x515c56d41858e0a019408c815f0b3a16848af807303f60b943b1818505d2095c1ad4185807e019c08f80a7030a06cc2ce85a122be02e404a82e5014e1a843ce82ff1522552492481371832055c30e86f30df21d1c37682b925ee039413194a08ec7046411c82e90232019465a41858366281c4ee811f0d5a17f424381850e0e1ff433e866d139d1c16032807316521dfc08f806500e62ca43b18a050232029caad81850e0a1bb4072806713862a0e1748238938701ccac08b2886775334a0e418785022f420afc15f00ca01cc9b2825723fe0ba419d81190b264e0c33282930bae11841d1885d14d22a0c54f8a59093e1ab45ff415f80e6019419d82e500ca0464039833b13864e0c33293470372029c0c38c1723fe070c17495450466019c01f80b92a9204dc0af86f9174a1bb405f80e4982f2c9c65c811f2a5e30741748ee8830f4e0c33280a7030e47fc17482572ad5061e1408ac917d2061c5df4a6b8c1a3c4a0c3c11f090e061a4e1c06500e60cec535825723fe0ba416b81190b264e0c33282930bae11841d189c312da258c4ae897112be1acc24f8bff8bfa550a58dc1b32599270e42e89c294d7029c9b28a03130a281c08f82e5030e108e24389dc867744fc053833b037206040e180bb0502175c2308c16867726245068a050366047c8ff82e9138a274c14685d708c24a6a039c0730d36108c2d0859d06761ad42548119014e01940fd86a10d4a29ac1818257033a067c11c879d00ce0b4497f91550696117c9c184910cca104c0de84b317fe1ec437680e5018202fca4f8a4494d70ba416b8073037a108c2d0833b0d6a0464053806509661ec43768b1b00ce32d2039c69b0846167419d8119014e01940fd8a6b0606095c0d8823925fe0d2c0399578963706f407290ed018202fc52246f588fa496a211c33b0232029c032869b08460c0c12b81b10472019c37a8b1b05ca43b635a84b325c21ec40ca94848deb01cc57386b50de9202635a8499293a49c497087ab023e06540c789792952262a211ca6b05ae0ba4211833b00ca06f435a9427101255fc5114cb5a68e555a404c2810b6e28446918a4e88470cec0de80a7284a108c1408add2a562022211d425037a12a455d880908fa108a535c065067629ac4ab81b705ae1ad4a7e8970995b06ec35a94fd284a271a535c2e905ae029c0dd942512ee529c4dd493788fa4c8a3cec2390462016caa245af8fbe19e219dc33b2b050d1e5358a2486770d1c0dd84a90232029c350869b0f3a16742d092b106760b5c181819d033e08e4118806700b64bfc07285af0dda45543d8845f196a12b219dc119068e1e742ce81fb06760ba412b823925fe0d6e1a595788677168495881bb095204640538065268e55141ad8b310d62481c19d806704650d6e0dd811f28b20d6ca63479d868e06ec2548119014e1a6c352879d05ae0b6c1819161033e07a4a4385ae8f3b06ec25493ed0f390d6e23e81bb095a24dca4c43478376029c03293e4867743b490041198b8a0d6c34d81190606067c0d891ff014e0194352833b26ca0604172834717ca31145938cb902d2047c2fe866d02f654643818c1d0e865124168434785ca0a045648bb317d2047c0b4817b288a121c5df433b86b61a6c08c8303033e06c48ff80a7068e2c6c172833a96371ad436e8a2314d22a7c0b4847f0cda1c2495d46dd8502284452084b1149d0cee35a852900ca1a94a32922106760b448aa9117195a53f458d433b8a2a14a42c986a506761b72910c6b5050251e4a4a87af24422b3a1a3c35b0d360464181819f036247fc05380650d4a44fc1a382db22c20b44a43c28b27da312c65e8b2d2b0e55629f6c281159a51645f75161a87232de1408ba6868f1e7435b8281196d0cee21883470676542a65bd49515990d6e2e2869b02320c0c0d891ff014e01942a693ed06b601cc172936480e71ad4172895712e201cc4af435b814e1a6c8ff830303624fb41ad9365140626cc4c289cf140e047c35981690bfa19b40bd93692a321c0c4fa89c10e86512489046f5930e53f4505435b814e1a6c18181b123fe4fb40cf819d0a2a14a435286f505a2455435a93ab09660d6c3d7922113150d6e350835b0d9228044fd845f196e458237ac0a70d360c0c0d891ff27da14a437a8957284a25da37ac6c90dea271a9f6d13f140a4f964c4945914194eae35a93eca70b4e0c33252cf866e35aa910c7e70bfa191a65bc5a5066e539260ac25d0ee92c163588d368deb50949c246dd960a1b7414086f5164d2c160dc86b528ca2c1414086f516352c165828ac48dbb1b7456446f5a756047c91086f502d217f46264ba595962e94a978bec960b047c58285fd2a5e3052582cba9290e2ee23f5c28d26251b765d1952f17d106065f38281196d04662e28119045208b416b8529014e01940fd859305d2070c2eb825708c20d249c186650dba2c1489f87eb14d22a7c51181690cda06d438481808fd70a045218a4f0fd628fa582c46100ca07ec96780bb0a2a164c1d1916117fe525c245811f160a2c845978add29462ba2967c2d703f60a049674c17959a2edc5f78c1717854b3e28a85290b264b3c1d1916117fe047c55d8abf0fd62b3a967cacd27ca2e9a7e0c5fd2aed305e35792ce8dbb14541a183a3182e45845ff957b005a3f0403786dd0e720a24a5b811f12c2) (ReplayFast.packedGroup 6 0x17f40d9951526d227f44fa8197057227020cbc1b3023e1a6c35082e9060644840ce828b22aa1a4c0b7d29b08c2116a039c0bb00e6065c0b783470d621a6c2d086a10b261a941358a190bfa4c4496184b10f5a0d4416b82dd0fbe0c0c509819d033e2854168866d22aa19f422f8a1e896317f406086b10b264c443d787ab0fce1e1c19a941d072a287430e832914260ba49799155224109ae358869b0d42164c35292d10f561e1c2fe84b1263a2984060839306a21b2416b82dd060606740cf8a6514a20b448aa845e82df065c34d80bb0b4216c435085930d4a2a845278a850d6a0bf405f9311258609ac3d5835105ae0b743a8830302de2972135c6b510d221ac34d81fb0d42164c352931125861eac1a8875104d62974174830302df06740cf8a6d05a20a2c8aa816f08be2a52135c6b526221eac3c383950f5e1f9c96184990c3a4f4438a86450a1e15842fa85ff0e261f049bb419780ca255c4b789710d6a12c44af4073832e1bac37a86b503761a6c05d85a100e61a842c986a5293a1ebc3d587ad0fce1cc43c387df2aea0b942fe9425217a09ac06092c3072a0d4419486dd05d20c0c0ce819f299e0b44230846722aa11749798b168dbb06eca4e87ab0f0e1ad43d787e705ca17f485e8ad7299e4a842338ad50dba2b62135c5fd217a164c3528ac115a62c0405f82e928ba075c135948f0476484237ac6eb0d6a065c0dd869b0176168435085930d4a527437a87ab16121d4496182e506a22b841748303033a067c57682d1051645540b7845f16491bd637586b5032e0b94a4a46eb832e06ec34d80bb0b421a842c986a525621bac35881b1159a2c1c25992c30dea1eac1a882d705b61d441818adf033a067c57582d1051645540b7845f16451bd617e85a10d3606c458386b103761a842c984b325861eac1a8878724a20ca42a98afb06a62c8c37a813902762b7c58e82e92492067418146f583761ac425987ab09324fa436b94af1626058c033845d08be0ff41a741b1837606c2375cb31189e06ec64080af0de91b761e3866e832f02ec2d085b100ca07ec14487352202065c36e957512ea25f406185fd05ca1ad40dd85930d4a5274a1287af0f5625dc3f3878705d242f432383952666202236ec5a11372262c4f5811f01860b9435a81bb0b261a94a4e9425262e1eac4e3813702761e1c17482d113f60e54194915525e5065e0dd869b00ca1a944c48a0d2b0a047ca9882d7287e0c0c0cf9291032d19be2c9839507260ca41a8947c86b701540f0435588ba55bc1a741b186aa51620c0c13b28d642f205dc0650d421a6c35280bb05d20c0c8ff81b1033a067c168828b22aa19bc0c0913f26ca1ad436e8a2314d212c454f418183020d6c3758281165e2ba459385fd0cda4adc230846708b62c82375cac9159e0b94a67846108ce116c563435b97f22cb20c0c18106b6047c3758c4519724a6ca8a846108b65312375c2e50d6a52521adc28105ca047c1ad8be9176617f49a8931286b70b9435994948303060408f86eb18960d6c65e46eb85021adc5db84b117dd19be337913f12ae257c4b893650bfa19b423f92b68cdf1bac0cb866f141655d450146eb9312262c4c282e5299e1184233845b130519be0cb86b305ca047c337846108b61bac503951513f91baea82846914011a4e4ea9575139d19bea258a072536273a0cbc9d3141a5614aac415f890a48ca05dc07300ca164c0af80bb0cde4f0c17d861d05ba1a4c5118a69153e0a3433686ad032d1a4e35982810dba28445208a4f26ca0a3433693130bae1d4423094d28cdf06e4337869315ba309408f85fd2aea545460e8c1b286e04bc3068c111c5e3012349c1b905022aec5cc8ba9023e0b940b4952d2aea2e8ca1b8b9d090a51148bf466f8b260bec16f861d0cde1a4c5978ae90d5a0a34336947f0e921d2c3a987b903260bd2349c2df0372047c0c28c4d2a4a5094a8a8c37188a50dc6204185823e04e416f81848cdf04e430e82df0372164c35982810d262af4a73942515862b24a1b866f158d1a4e14082df03721a4ca929425023e17f4a8a86eb0bae1184a22817f02d22eb42458bb08dd70b7c5d994a10e1e44e4a3f469382720b7c5dc811f030b0a340b480dd28fe1a3c9d68748817744fc05d8cb7184502ee0dc818505022cb405d8c4b197a047c0e1828d06b7561c94d418582720b6c5db8acd17de0a3408f931301ba1d5434994b482bf164ca1f815f030a25b44ae895712be25c435982fb0c3a0a343368197a6261d543a9874b0f7a065c6b0418582be50fc0c28977138e06cc656811f138254544df9437025e1834a1589bc85e7160c99242b9940e273c4c28fc11365061609c815f0c3a50fc0c28975131625e4a0e828d05e50616a9781b30272541c4ea415fa27e27144c489d3141a06cc08f828d253611842eb95848233067c25c40e5818202fc5e4407382be0eb40c2815f0b4201cc08c80a700ca1a944b58a49150228840da80bf093e0ae4174823900ce299c54d81690cda039494986e6857306140398a9902be16842c98a9284c700fc05c418582be0eb40af859d0b42457c03280730232029c3508705030a26145958ac916062bdc0dc82e50d5a17f405f826300ce00fc07280b90dd61b9c04a87e70f0e481458f9249217a2c62131cac905fa0b942d08b03111a22442c9823905d2)))) (q (q (q (ReplayFast.packedGroup 6 0xd72197c49f093a0cba902c08906bd47b601d83eb063645fe90591798936127407f83c0a2c34404999514380a20cc289fc02f017203648a151398e2e319a892c77721db1c7c63350df8a22013c3b0936f21e24b52397c1cb0e5d42862829362a11f18ac35542bb8c2a1a9415d81d704f540e62c6924ca06706e403693e6a047028c9d24fc1a1be07e27accf59055e0a9476c4e659c7e0a947324ad98c962b627accea1054e3d627dcc5e705293ebe0b4920d05ed24be49789310c022552497c6030bfa24ba7c7cf171dee0ddc78240d181a207da796c06d285917962f485e50d553c7663285fd18c503369d3858b019a09e2757d193042a516a746c51b03ed39d60d981b512c139b63238df3a8f646626eec12f1e25372e356866d05ee438c33e4dc38bbe17743554dbd8d6211dc301866d256a12aa6d6c0c324253586313862509cd32de2cb85bc996b18d461e41c183823a32658c6290cb532b62a793b699571af48fb4ca98d6e4c421b4c3690741326670f82a71c69324e892903a962718a42184b0987aa117a10ccb09162608641068f20989b53546264c5d8d7612e2627d329004e476402d827a989b2dfc3018b96989707f41088fb887ef106c1fb841293d727ac8044ac19582402c81983f51d9d2c267ff8b091e893126805902307d63b3a623c57106d931166ed837d1bad310635086970b9d30fea7f9120987b052c6b59117163a50d2619c6970d3e196a058c0b11ae5308e27f84d30ace19642ab4c2180a216dc27582210a1e4de260fc6b7036e4f2a60dc3530b2e1abc2c1846f0cd616ec3ed875d0f1a110460cc1910725305e2838590982709bc52e4c0b995e32e42398b2697ff403472c837b20392fe61409278952b15bc54a4a6589fa29923a9c5790ea52fd616f947e974b18b4a6e4b258b364942591c4f724ed2c8631a945c963b1494a194b178ada4bfa21dc49b08750e7637a839c8e931d24a3c4b139f5e07fc7a84b0984063e9a580c7cb06312bb684a8e8306f642d2570c44702ed2b6e2b6836c95b33d3481482031f552b5e7a68ad3a05a0abc7664a5d80b629723d2c1a508b51d963d28764958f11c423e8c9893f727ec7574ac195823b541f78ec695830fcc1f890109543032407c4a998a3e07ca397c5630e5e1f82536c6b7243216f2435ca6d10d52a5628f935a9527374c7ff820f1f4d2a466ef821b1ea52a160dd94989433097450c4a6da5b652cca184a67a81e01ba50fca67143e36f46d6820d1b65287e50f821903fe372a50fca1f1be5299e53382238446082c10b8f2c94cf299c791820f1ed5299e10d82011f71299627a84ef1f3d298627884f709fa428252ec51f03e9295e81c83f51da529461bc8f4a943f080c6e14a1da2f213ec27e90109433083c98549fb87d63e3a4f5d02d07ea3b324e1c045137f10048f649839bba08646d748919bb23eac1008f4c90d73764434d029041e3eaa404c47d036e4962400cdd91e9a086c814479d9be23d9c1008fb68f1713dc2758f928eff3a9c0aa8f668ec7426486983e921891d6e01c8da08ea713d48bb47498d6e485a3a2c78b24cd1d0e2348c5c8e7f0b7ca8847359caa402480c8f4d06f61c3e27e8f1c8e0b3fec814863f20591be635b925e8deb0c44187834e8dd7044c20b46dd8cda1a4e0b494b90cfd19be09584128bff4b443ad82f68beb4b5c24843cf82e60f3a2b0c3cd092912c63a1870e868f37d40708e6c866b1ad497842b988f64802158c6b527720cd2135cee91ece0a8c81d41978ada0e641b6416f9ac2063c17a40bb837a02ea088ce75022220041c48385211d02ee057922480cb02ec1d6806481cb0a340cd8759262501ce305841680cb02ec2d0806500e605bc54c896b14422a0452480e5036a127c17e8a9b14421a8434d85930d4a299c0b4866d032e295c1748303252606740cf87f305a246648aa846108b6287a0cbc66d0d5a187414687bd0ea64c4a0b7c0bb00e6065c2d080e504d60ae434d85930d4a05bc5818ac91122223417e82b115b60ba4181819f05a2455407e9117163103f6172861b027603f2158c2e50b422c0c44688910b26515a0b7c0bb00e6065c2d080e504d60ae417280bb00e6065c13585a101ca0ae435681b90d36164c352816f023e17f49b4834705d20c0c0cf82d10516455415887450e7e1e343a8839526260ca49798c3c868f02ec039819704d6168407282b90d5a06e40b7811f0bfa4da424f86a5068e30646098bf501ba04dc21783c7025e1834a158c0e868f06e408f95150d5a17f49b486a10d4a54940c28347186a30f461f81a5078e116c33784610f1230ac8b1921e868f06e408f95150d5a17f49b49525030a30d461e92d7187d05be35681b90d361a8408f85fd26d254546448c8b068e302c174830322420674145915502de30ca1a3c18518650ae60dc8b290572047c350869b0d4a0b5c16d8303183e06740cf8c4705a20a2c8aa929b08c211cc22d8cb085731684648849f0d36047c0dc86a505720ba4181819f188e0b440b4866d01ba0a2c8aa82f502764a6c3ac8ca908e61e343378cb085731684648849f023e307c09c80dd188d09ae2d08cbb1656324c172849f04d6047c1728c2102720374624426b9926127c595869b023e1a941748303033e312416880dd22aa04ec88b8caa832f01cc0328a05140e261435682e5023e) (ReplayFast.packedGroup 6 0x13f489d52a79e263a9c1528ee0a53b4644273856b04f149aea4b81291445495e34b85eea49f15942b5922ca2af4aacaa59156a457132c9b051ef8c720bc28abc58b04ed45367b98f8d07d63a9a7bcc3cb1eef051452a4a658bc20f72530ca6114ca3de42758f76a27700f492b831ea2733e4c31f8f96a0a74fbc86750518d7a4ee2826d0e504f54126955858a967f2cfc14089a09feb3c441fa90d29fb30c6428893b49f8b00f428891ee8a431484314833e9f7b00dc9274f7b88861242792c4950922110c20b43cf879e1242104cf7b1e4a08247bb4f7b842a07f47de4f279e4e08540fe8fc49e4f3e1c1048f2690af136c42b4ef9841239026f3c1ab04f534c601d831c9a4f032c0628370885f3edc12e8fde87a70c4419c8145085e0f4c2734c4b806e13bc28892f8987b307c79182091ed5307e10a8c4a97eb168c0324a8f84b62c72546c21f04223e4a212c13b22761092543c5a1282529fe35d86290cc5298e064827a94ab18a42174a338c6a4e0250dcff505463b5242ccef91ef5215e125919490ab0a349609309254d0ef6028830d22021b141de93328fbb4d6c8da467d87fe19f23c9c02b20a51c9e2b8844906e51c46811921506dd1bf604e839b06dd1a1e2248c468a0707dc8ce805d04f107761c39041070241342818ee10712415487b83492406102c26584cd03ba415c1a583490d0e0c241c0850f20a2416c7af8de70e22174c0519139269e3f62281c3890a064152343c3412091140e28184091ebe0abc82d45038dfa003c19385030996007434383810e231c4482b46fd8e4e0e041c487930d0e00cc7af9051038e0c3407f86fd0682319c82480510afe1c5c05586c48f27413431090548e4f1a1c26d84cd064e00341c086fd0e230d048248f5f209a0dc4892838f27351bf61a490568d0f0d2c6f3467d8bc2188622183dc8c3f04e437e8bf48bf306d405787dc8bef132c94e457f84365182252d0c90b6e432a17ac4ff0b92164215bc0b11b850ad6252926a847f179c14d4225899a16420edc41b1afa105a0c5c40901db142419340e781ce062c07641d98bf215fc33c418986f21e4a004c00903122a22004c009075a2a2a004c13f151a1af450d800912ca06d442c81891512070c5318169261a28cc14191ff22ba0b5c52a8a8f051a1abc33693130eaa1d643a887270e961c1c3f992a7150e18a425c846122ae05fc08d9325229a19f405480ad0af617c415785f70cb6076c29482248313286c54792c514c504fe50d8a8f14c617f40b4866d0d5a286c0048965036a4fb494a80af14e1002650d81bf00122a3454793ed027e07048d08a89151617f46988a70827f04fc5478009151a0ba452a816f14c504fe09f83b1151504fe519813f148e0024546852f04fe0764544818923fd076609f8a470b322a3c9f68c1f14350626519813f148e09fc0048a8d0b322a3c35693ed2aba18341788d2714c653ec30a861b187a2a1a09fc009151a2a3c35693ed279608ec0df885710b6032490a939704f217f453f85930d52298c24f816f29f6295430d81ed150e445c6b5810d24960d148a5413d854e3d52004ca8f261e28cc35e93cb047606fc50d885910aa4fb48ae830314c6295416b81690cda0a3417a87550ea21d2c3f98a7105e62a2c9158a47047a076411f82b7056a1a1c30f8621031204fc09e914d0e224a6c093800885e71abc17953cb951e4f2c545940f27da1abc53193250b0629c2a07ca1b0fe61d4417b8a62a7db286c230847f0bae2a229f3c04f27cb13bc9b953cb9436298c1d692c515114f0e26484d50c21374e0ff82011ba54ee6175862b0cc5485e35b921719513c7617082e516dd214678e86032995213e428884f004d4eb634f8432a08f4d94aa94ef99eb2411c1518ef8a0db13f4278906ca74b13fc9bc8590a72313bc27c90d0a6f741a483c83eb1dd14de626984cb0aad4dbe26c84d10aad4d9626f84d10b214d8e26e84cf0b214d6e88b90e4a6a335ac58e8b20a647154435c82ed0cc54c7631582d0a62f472c2e741dfa722077a89ec4f7227a2c8a985c5110a694bfe5788c6508fe317a829c0e118413b7e8298ee707d23b7a829c3f507d6414a978c507267d4b5602380b8822b05cc08a50f5a1ea0912961c7c304894996278821b18ce49949c952b788a6113420947e39472047c55a416f85ba0a3430e866d02de1f8ca0e47478d82173a0b7c7470ea205ba258c28d262604a42588754a2eb11fc8ba52b5833e0c0a958c6290855496e304860709cd36562d586aa9b17362c6ca82a51b0d05d60ba925aa41b00fc90652a18c521af4331529d89b6184294ad29d0cf94a4e172952ea5231aec3065279a49a139c1b3845ca4e306848d04d439ad20fac6a1415f890a4a540af522586261414912525f80920c9a92dc173004d4966006937aa1d71804648436b878e2e94973842d0d3e18c40d290eb09ce0dac22f5251834e117a926c6710ce6139a905c4f924154926050837286bf011c1af4003893e126c0015233865e3342912c56909cd488612b8ce4a42700dc909877906390d9624f849b0122158c1b2521f8d7632c290cc32f1a910d7e04c80b880071dc4880877b0ec20d7c001831ca427127c24d9204a4230fbc6b6448989361264244520b87d20c7c905849b093a174c1df520d8132009a244c67709110d7624f849b0ab6)) (q (ReplayFast.packedGroup 6 0x474c9cb827b04a21a94354914b00ce0ebc1a694e30cb6053430881af0826058c230813515b221c209ace65026a21b442592c510c504d60d9811f25a61c0c8b186f70f5a055c8bd84e481cb004c012812b09c20a6406a84cf061e0c4418a860b026a24a444e89551212219c17c81690366047c07288ed051a4b3416d81391db6118420c813e81cb035449484e1099e182c188831525e6442449c80e50276217c8e0813f893e1384267860b062624bc7838391252d04d627084cf0c16004c012812b026a04fc442942b107d04fe49784e1099e182c1888315027e243447b884b0d5a04a417281b326d239f497988f8827f13840128299027e05fc95f886c82ff05a40d9811f1dce0a3447088ef0cda1ab4a24413f82d20be427080250532035412d831106260c54979885f027e0b940d9811f1e0e33dc0bf892b12760e44a86417f823e06cc17281690cda1ab4a249369125904fe18788590622217c27084cf09ba0c1426b8313062a21b4429813f0f2e12140948edf13f60cac6e58f0b1e0e176c27e872e826b1384267860b0026009409591c081cb0b8417288ba80e7068c072817f035a04d444b84e10566009414d801b09ae01cc0fb887105060b6415d82191f4e3d141a68dd2857721c4009802509ae20fc8d8812b00da21ac8ac942c80e706b409a889709c20094267830f00260c5415d82d705de227441f812b0c3a1acc0dc813929ce01cc44242bb835a04d444b846123fe224c8ed87af0e9647fc44982bb261a2274a7a883e857747fc44981a1107e04e416d94f50576227435e9286826b0acc2d183ad026a224c438883f29ea227498693270342205e12991ea826b006c26b81fb03ee04d40d091a100261384012829b035a20fc8d882f1025601b4435865728591e6e0dc806d0f3510ce359843282ff03940bf81a28deb1bb43d89200886703042cb82830a5e483a0bfc17f107d060e16281f682ff21f42708025053221e4a1a889d10f20c4418a92f311420b94230866d0d5a17f48cc87f90fce42f444440e5834606b423080d509c200940098311062a06d40728183053204ac37a881711be237424f80c1023e0be40b4866d02fe1bfc38386d70ffa04dc09d919911c623b43148432902f13840128299036a03542678311062a4bcc88494352362182c40b806d237a22b445488b105ca127c06082f902d2047ca8648178026009409584e1053250b237ac4e1099e23bc8849435236222fc3058f2c830703940d680d5004a1384159829b028224ac486849f24e5050609c81b508c20c4c18a814111ea127c060811f05b619bc0b1816b11f6117c33386f5030602bc47846f58e061c1c37b87fd02ae4664033806d121222a42aa86f48cdf04e417d924325a505060da8461259903960d680d501ca030442940e5835a11840728847221246c4425816910da19b40da84e1004a133c0098299025650d4433860b0d5a17f4a16929501c2286c7aa40e581aa050407281691095050624f885281cb0bec0da886d1096039427084cf09ba135c1888315026e0504216879689cb0c4418a81390276239c9798934835b139441883ad106a0354413881b104620ec0b481ad0d5e19bc41494490366205a337c48b104a48d441644e5903620ec962882286c705a496941ad8cda20ea0d1c363034620dca2d81ad102e442440e82e706220c54979882b02760eb441886b5004a0c3c009881b238e19bc41441ad9076068c41b881f02de208a0d1d45b0b46138426e81a328ba0bbc40e91b109ca04d443581a7035a4ab433a8658a8bb516c0d185a30036135c8d081a123d604d40fb8253264d068e36085a309c21374315915d033a068c95686750d55516e06a85d707652516a2d89450d6e2532a2dc6b30d6a250295fc16f108d3a3e0de86f886c7008400980b906c539f646e884b121254bc4864e6592a224149628940927b1acc2979032911739947474363a8b651742bc93630b460eb4129836323d622840d392ad11150d8e0da8363121a23fc95f946111f6058c956436381aa0d8c491920912550d8e0b480af036a0c4ca308949090e515c3368e7d0dfe0d4c3a8893d06c64ab2a30c0af036a5592a2ed45b0af222049b1891f075a23c448a92098cda4822a2dc30f0626044444088f1123e4b142eb8914a4e70a344508025002621b40958139023e0b6c06e8ec29117224c44581bd257d48e691c92730fb1515e0579226a89304a430194baa1df02bc87740d58b5a0c4418980d50741511627084cf0c21430e861909507d24332a20c311062a04e409d9440a20b0354882544191c24bcc496543585d618ac168819f22b94d3626484d50a7a4c5a536c58314d93e269a68f88a867121457b5431801e00340bb45f58bea1252a13caed1d0a0dfc85b5425837e4572a09c397274d503e2f283dca7df4e045c653ed8d3247da9e5caa7157205bc55253b9836e11a48e64b0d88ca11f423a8b0ca4d3498412c520988fe06dc9044fbd96962e445ae8ab3051a06cc2439558987b3ef49344c1f983e510461e4ef9888a19d2724c2091e4e0dec718ce3103fa3be2718ce49042a38c29dacf8306f638f27acc44f083121667ac8858a70326741408b3aa6db2e545c68a39170a1f8c9f55361a266196a9adc5650ace1aaa9a7c13905be4bb2514ca2905022562999c47b16dd4c26264936ca277) (ReplayFast.packedGroup 6 0x554c43980a7291520c60e981cf10570b3c16686992569055e0dc806d02ad1a0e43988d9004600443418843025620aa416c46108fe175c466482b918a074c0e7882b05d60bbc46088a3051a047c74e8eb303fa3b0a415c1d3039e009446082db051a047c76b46838bfa2352340c6830d0a1a02414c6b527a1209e2d6954a904b026492348238b86172c6e1481f89fa13bc7a8481d8c4e149a40dc49508b11e5e7299007070e407a3c4c1551bb11e1627f85908ec7004c303860925b91d0627c831e8e5f0bbc2a882308e071ae48f1463d8d724d222d7c555046d16568188189203513868608e8121220e0473b43bb83721cfa195c32b0776466a257d1f3095d137674c8eb9054a3b02267c78d0eba0d4c60c92368723075c6d6435b8b5e1eb218ac2d92a410c4e7fb8ff906f24002187c0af0c7906a61a9918882ff18ac32f40d5840207f46e8407383521aaa012c62b059d00863bc938e803713f49e74013804a0c3c009831500e61654039801b01aa00940108013026605fc4428313014e02e4040885b115e510408f82e11262121c9224313861e0c4c09682bb099e137424a83ad0b2101cea228315061e006c1c8841306260d6c03983ad26c60aee74382bb21160e04738407389c2133c30580d50922008418a831309ba01cc12784cf0e0646c42aa930d05de463c0ce845e8e0709642c0c3b10b210d6e06a80210026449a096caed06b6422c1bf8e70803704b42c0801b122a17c4440891f22ea19b4478401b91020354012801b00420c3c0098391075e213c8d8811f03f61c3c7784581804a0c3c00983150b02165609584168b030094009890f026605fa1b0d069053a4102188d12320750c1635892b2825b0c3c7b98025002616547a68305025a3ce41898f83061e3dcc06a834d04a63e54a03926e860b00941878013062a0f84099914c825b16041888f7d062a3e341898f83061e3dcc2708025060a072c048856305323d7c381836107c24534012801302590d86080831b0ec2440c3c786c506c20cb41e14703861e3dcc01280130b2b00ec0958ea68b030c4c7c1830f1ee60de41bd8f9504ae38f215dc379057513961548ef087230094009812a86b70ddc1c28e7a85770e1c73d42198c564c8a0a0c2bb1fdd03561878311069e03540a082191bb20e441ad8f4c89af13d4a06435b83f6006c26b821704023fec7d5835b27323fba1c8c3b10b9220941c8902a86b7135c8ac82bb854a40b210cc0d503f601cc8eb8151a82207f4a8d414181aa05040a8827d00e6231a0a8c0d51bb201b40a0802500360084009884e82830354188830f069e137427280d900420c3c0098313050609f403988d30b9202e443a8e87015e39c41bc8e7a81ab0c44187834f0432054406a835b0b2a01cc15d8281119e0e8c8ff85d705d2211443a88db0282230a15dc07306220c3c1a782190aa6054406a835b0aaa14a42c0870307460ebc8ff88370576209c16b859727651c0e18789451062233c1d38599124616ec06187db0fa61e343ef936312920e4c84c8377264a23fa2c0c311061e0d3c10c815101aa0d6c2aa85810e0642246fc8051011e3dca381c4e1099e0c44189831506f2381c85990a700a24dcc1f083e90c1e42ea2edc4fd03a9165626e84e587220bd4815435b922a0ebc412830f00e6231c14081ada0121c3c7a640d582a20354188830f069e08642aa891b0d6e14a4012801b0042004c0d69417109d06b648f81ad0f5e1f9c2fe8640835b185430d94e3122103560a886b706220c3c1a782190aaa14a40d6835b28ea1ec43eb80d50b76160c4aa40d58b32165c49480d511ad0d6e23d8954835b05440d687ed0f6651e4a0b81b7107d06b60d6861529c6186c348815106220c3c1a7852909c2133c26e84d70f2e52042c1893a835b054435b8311061e0d3c29483150c8217c40d694d728ea118423a8411126106b6188830f069e14a40a886b70c8217c40d684e506220c3c1a784dd062a0d6c17a876289cb0c3c189831521160fa48594391861e0c4c1c6d00906f240620d6c7b10fae054435b8311061e0d3c2948641035a0d6c0a88311061e0d3c10c85530a5216ec2cb859526c63844856909900a200c427c8333226e0c7a1adc15106220c3c01080130b020de41c090891bf239c4028913f1ee506b6188830f0042004c1898e072116429c80c805109f24dcc06c80e1017239ea0a8c311061e0d3c10c8553120a225c188830f069e08642a985290aaa06b441a83af128225141d38927129a0e3448c8313062a06dc25987af0f5a1f9c3ef86490c820544703908b2166429c02884f907d24dca0a8c16908fa0be4187831106b642246fc8391222a0544432435b86f24c944a841ad923200841878013062603640d6894106b6402480c837b017239521c6c6150c361d021adc94d23fe0b5c1748865112e23ac0c28e7c835b12a40d642bb8c2a186ca71882a84330c44187834f0a520864188830f069e0eb42a788b5117621c445f95751081086645c8073108222942cc82bb075e22d410c9480857721c445580210026207405c8281015e395210cc8ab0b0622fa0d6ce65112d068e289835a82ff0c3c18a813fa3aa426c78983eb218d04d660f821881cb0d4c3c48785071901ce0398013004a04ac0df80c909c2006c267830f09ae0c5407286bd261a457465581f705ae))) (q (q (ReplayFast.packedGroup 6 0x1c6436593768f8305ac9dc4783899a155a3a6c40b025d1d0e35386a88e5f0e1c38746a984524eba048c09122e635ba353c00b25451a8e02091e08d3b0104095446788ce2ac22eac8751df917468819342894f0b949b444a393c6119c4ed44a182764c62158c1bb05ca0ac2048c0910942128c2318c7b18de11cc57b4463823a2bf42338af4823b11a423f8c74816302c423c874281632bd42318af0812302440588d5481230ddc6a08349016235541bb8d4101220d046a5409181220d2c66c40919ae6024425384a1076603642bf8d0681634efc39740918122129c251874d06da3552048c0b107620242058c37706fa1aa434e8d450692173a048c37706fe0c2c2d886a90d461a7435385c91ae64f042e884d501220d2c1a28ce31a32149c0588cff04aa1e0c6a381c7042a344c29a85630f821c4c2e982af1a7a327c67840919ae6339c04893f719f6088466240919ae64f0435486a30d3a1a9c2ea8d19199633ec1a081c709e200bc12a85271a3614d468780b1023a1f040488d29077a0abc4088d1e8bab35cc35486a70baa35440eb8527068209546678cff1a2613c412e87208bab13546b993c106161aa4351869d0d4e0ca429380b10f0614d43e08813198a33840e38255198e158c38982af0baa33c48858ccc902735cc9e087830a6a1f1c38f8d7318ce341a408d3db19e117461bf85d119cd047618581c709e214d408e87c08ba317246b993c1003e0ddc18585b110220d2c68c8cff04aa071c27882151a2614d42b186cb098e174445d481186ee20446a583411a8120462e4801f0e9a0ca41a7850709ce09542e88d7327820c2c68b81cb0ac6341c66c84f12606319a407cb910bfa2e3a3c1c4ed09e234223a6c74d09a6136c26f88ba8e9b1a74397874d0f0635741bb8d448f070e0c1be8d3a8e9b132c26f84db06922312397c4a3094e45ac6bc838919cd1cb63c6874c8883189c31286a511764c9a1c5c16b06a60e2c3c187870f3e0e4c34684408e4b11247ac46e9a2820abc9cf46d3801a462a366c6c10bc919fe58e8d6a861f23740a2842c803f007c1d28830851f0e248074267855e3b5a11ec6af0b0630e20e2ce331c9a0a9472e41a3a0063d141528fea824f1adc2df411b9b5e46e46e840fd836a121ca2b40e994660cfa056c47d061d02a63d98ca8803f007c2d8883080a73b5476182a51d35007e093823d003e014c47e8683017e06f443d88f31216166c23f92d1160a1eac3d687310f0e458c933811b01fa229c13e92df1b5a02a405680e881fb073c39789072a6e2122074c8110d0607140e780550da61c94396918704ce09f445381a30e5e241ca7a884880a7208400fc127051e03f411e801f0022014c473857901d21ba437691630fbe1ec4366889f10fe19b4358847b0cfd1b360b492d1126e2472074c1bd0d0602fc07580e90d9a203c05792c512391b360e785c9108d014e07e81271242223c409894700a602bc48940fd847a049c34182fd03a607140e786cd04fa203c40a8921102622cc2cd872f128621844a3816f01fa23945198932901f1a0c17e81d3038a073c441880f10de166c397889f113620f40b780fd10ee28cc44348158d061b3413e823d039e05a496288bd0e5e254c35a80bb12391b36093828f903220bc9628838847b2254093893f129e4b1448041278d060eb44198925129e049c13e91ff116e0bbc1748901129605bc4744127929e20cc44a88151202014c057891680a705a40da849f0d0602fc17e81c501d21c2c37386e90e621d443c3916304ce36b49899267244e05ec11e8053051e11cc24381270d9a1dec9a148e78172554a031c5010c21017e031805e91c715242a084e691c31adc91740b183ae46a428d80b0907f19b441f48df837a47e2307c501080e178432b860e91bb10ac6b5862d05350cce9b8833291b7041409544cf88de165c26748d9891612e40cf92d691af11ec53644058092042420281308a77146c0e785010ca6444c6e185398ae6139a25dc53b097614e2009c01325392356009934c91a7004c95748578026215a467c01324b52336009920c9193004c93c48c7802649321b5c01306d52316009931682eb004c0ba48c38026313a460c0131ac122fe00992529177004c81c46e380261b8a45cc01319a922d60098cbe8c27004c30948b180264c52457c01325b922b600991509157004c8c848a98026492a452c0132395228e00991949143004c883489d802643a244bc01321cd01d60098074804f004c01344e78026139a449c46f0b2e160c357866b099e1ff433c488999323912442c013222615cc92d488184de096209ec13d1e8521f601b831a90cb133443241a988de06a243cc37b242521d610590de8523138c14845db807a176a439c10f053521c60b98b0890db004c12d868323b121a6356948e90cf06dc8e6486589aa54ea431c4732979216e16e942090a71ac494042918c5e0a42427c1b328b1212e2418ac6908f4b6c4344845a42a510a268c4e309a2195c3054843a08a07747304841875a124241fc169289120ee1058f28906f3ab414f8f628d071a0c41ad41b039e07448ad8831ab16411a416c35324711f9608f806d02b91a0e46c8873108606cc34188c1118a20b4966468390620bac46a88d90d5a1a0c462866d05ae074c0e78a331192186c421941d0fca1f7c33d85790276) (ReplayFast.packedGroup 6 0x2e445c7816f16b93c665108a9b1e322a225d1cbe917462f9c0b78bb2a21b231c2f7444d889a1242883c4db0ae6145c35550fda69608ca874d0c91f2242a42bf8e0c8aef22942bb50e795f632049628c2e9f5b37246ed8fad04023d3a1e9c02307a511de25492e308ed437e2488412a1831254222841688f3043444f4477a5fe11dc23c8afc86b71ac41ad9200a17703dc07881ae856b0ad435548d58d72235209ec117027942cea368292a123073c34f8aed10150286050836ea11f17b40fa503fa0363fea74cce0d1f22084c8134dc99d3237240fe8dba91230544448503b844208546dc503983f60bc280dcdf104263d9a580c4f516021612783cf0715da149a0ffc21703fe371a809ca33163a4bca33fc67f1465400e0ba84589ff30694052889c9feb119423e8ab09f7311ec7dc4fdd87b604fa7e0c569274e3f044fd81ae9f8305d4924491590e62452586c41b1263105c223849090df21bc498446d816231bc62f846d15ed02c658680b08f6f20c43db4fb9890e2aca7b7ca2f16de2dac98d8b669eb313bc29883189c3f00ec70f46318c62149a74fc1451d3d0ce631883389eaf168c52e4f4196de28bc5a2908d16d53cce7a39011054a3fb2796c8051ba924ae419810d082d080e01e8511040624aa785c4fd040250ba783c4e715da179ca874efd947a0b945cb45178a2e18da4a3c9471ca93bb6314814c9dcf154498f93b69dbf29f452f816f14a53b6e01d8e9a9c9b39340ee8ff29daf06e44c242df85ce0b7c4c74ec395da0b4220cc091111e1062760c23f11fd3ae60d5858704f53ace3fb88fe8aef15dc2734e659cca08ba74fc3cb08593a6610982071e5515862b084909d0f2d743368b908c931acc3244cb98d6a1ab465c475389f213f43a98fa29d03140473ec88f0c1539ee20b813f001139de04c83a09ccb146c4434e5d809622c2729c88f0bca105a719c377217138b6352869b0cbd389e460865a9c131134a184dd380b624a26e1c10b047d365645388fe9af3230431e4d738a0a208c3084d6f911e460a6b0c2ef047135762ce88cf2a3d27ee00a89fa9aab208c8c14d51837254d26a5d1df03f1351e54181f89a8b55d453c4d41987e46d269dc81302561a9c69d4d3d8d7a22f252cca9f153a29a40b78a589817118c6054d3b803a035a694c5ed03e1206e40d82329a3f21244434d1ba22e0cfa07ac0f501de06ba68ccaed0d55345e13b827900ba3362689c05d03ed230e00a88c29a1f28bc08f8aa89a133dbc7ab82a71d3d341e4318b6899ff4aac1d94cfb90ba1f8a563cf6d158e3bb267bc3cf004d33c609588fe99cf11fc9f54ce384da0b52670caa90bfe2d4a66cc84903ed335616286aa861f0a5c1874ccf852623fa666c2a3055e3f721c5c4710715230e00588c2856b0ad431884e69997187416e8334998f426c83482a12081331682282a31ded23fe95388ff23ea3e5a65fc3f51d11329e47f8e3c86730ce429349f18d624c624dec9f313e226f40b789ca92a323fc4a8942c993f0d3c1d291b49933382491643d1918e0f42627c6031e25308e08691a298334f8c7824b099c4a38b41bc8e26960b0fd41f9909495db18cc31784e68b57096c34185ab0b4e233c9ee45718ae21aaa563c2a3207d29b67fa90989437193c32a86aa93f700740a64983824a05724aac2b72305254e0708e3c92a30384444494f8a42196a4a6d49724d600224a5c2211255252636091e2922b24540d74947806e24aa4a2c02d27e9250ea0f93269283162c15d41838a46060a49dc03112550b2e2f382cb1142139a49cd1b5069d206e9a5834e891f206c24748c3802e230a49bce991e663d0249ac02d184124ce90a83b2926305340d7492f87420eca496c88f09cd24ae27792f8925321240fc4927a76e198428288c0924b041c013490f82d619ac94a413d921e04f2491c923024a04a44ab492392ca047c4bf491f85520ab47aa491d82ea116a48dc8c708ad246615482ad1f2d2456085814c922340b47a682a51fdd243e1578a1a921b55c49d843c5898615641e2843506e9242e2ad913c92130c24186901288a7233c40a407388a601ca483c8c708b924167a689019d9a0a8c7f748ffa54e23f615788fb8546416a47cc2a3055240ea47bc4ff267d1d163a292d091eb1ae42a891e291e70ba411748f186ce19cc92883a091df09b40d748ed89164b5c475c699097120be242882e8bdb018402e81ae8227044c2f6938c91d313e48f448e7881a436a472c0411025237658e934b05da4482462c6b528e6443c9a7409f813e06ba45ec62b292522de29782e70c8d22ce33691748eff0dc41b7857108b514e6a1a887b0bce14e2366c77f1b71024604886cc80bf024402f48ad81224a0a29dc0910a75208e0488822910b024444248a781223ee2450c09126b5227e048940e847f024411f489b812236523fbc0910fed225604895468bcb02442f2488f8122370a443c0911f81220e0488c2290f7024484745e78122179a43bc09111590436048810c90eb0244942486f812246ba430c09123b9212604891a890170244405465981221962423c091222520f6048911a907302444504833812243f2355c0910d5506be04881ae90630b5c6538ee3130520be35694d8904305a433692948e7f048439f4819812217949f048159182197a409c0912219118e97484629023)) (q (ReplayFast.packedGroup 6 0x3dc56b924d0c0e554c0138f79182624544825251913a10dc248524d9cb6008456b8609010644ccabe8567143632aa72dcad701060d3401080f701e20d2c9258e5b021f3594085c10f021606ba925d0a11825492622383de80433af434e802098c74f0c8d543f789220fda010cebd0042318c922cd651209113e88287110e4e113a8fccb1325ce06ac1d090c78ae20dca72dc2f12321296e16c8a5a969f0b8416d8b4e98c700841a68ebd18c6396a818c29700a540763788cb69cb70bc448f4e578d7a007c89984d30aca15a409e91ff0606431c1d94c638d7a47e2609ce55201240ac7668f4d05520a8c39792451ff521f61808c128043008475e8ecd1e9a0a8c9e98fee80430d2c4f58e57069a4144041802120523f7463140219cae0d146b5834b1d7a020c0108e6f10ca014a010c9eb07660e3c80e87971caa40248159019004221f272bc34d20a2020c8508ad6923f247c7fd4e51844a39ba147ce571ca20a3c8054e579cae0e0c1c28e5a9caf40c41c38e56a32346447a6524595b20af47f7501d83b6105c26d836707bd1e5e80e8796a487455c90647e38fc628a408f897305022a8a91bc92305062532917c2110e1d489e71694f8a4370b941719213945228e2907c5e30c213b167a28ec505463faa906c2590aea49028fcd3dd047e014a8fad517111d15c62b68570889f113c20951f397fe23fa8f4cf0f042a3a9a8eec6af107d476679a89df04fe26a2021c0430315475e22183d8a3ab29e476acc7718fe541457c491f923e3a6c1558ed482bb05740dd9508a1ff43fc7a851d38bee44ca8e6c87b19b1472e32882592ace3f6a8e3c6bd11424d828e1c1090d391bae08386eaa3731af431591b8a383158420b488391061e128dec783053223fa8d6c5730ade286a8c8c8f91d99462e1708008a1ff3b4415790368bd718ac450413d8caa17aa029c13d00a543ee8159019070239527eac03d1fa9431e0d083a099ef33dc248501da03a49b472d4cf782ea11740528cf6a03b0de480e5091aa960dc41b78673143517e635985f8a09f552c39386aaa03b0e047284fdda01239541c3902a9827060c60986aa9fb71aac53192609c3f00dc70f4fd5806a00e4712478389aa1e0a7c3c3e3218d3e161e6891a9eaf43fc9984a0994123d5a546ca8d29c13dd61408b329417282c13f82831371282e505827d17d93dc655a8b95171a48245af4f59956e2e3c5cb85ff16c12826504827f050626da504cbeb04fa28227abcb3f17253cf65c28b95171a52c451c4f3584fa0a0c5e04f07a5b2184a781caf90a5e2bea631cc6316ca14bc630405b80b64cb40648fa8844b136c1124ebd801e46b2737c41b082e122c1ef4e3b8a5e2782411cb1d0a4a2112041c3b10da60d3404188230d821d1c8f1956697ff0f847ee48759ece41a47fd94e10e1d208e12980828ba33b447a882a31fe114c615e85e72321020e12c80830d7218e41d883a506960d341a286d3003e16c49d3858d0b86163c4938e27118221d417f918b1046286c6b988a70cea22ec8c883e1086a4adc286932d115a096c01485d117fe14c4737909706f6399c71582a31c8114c61f08cc71ee613bc2984bff97fe39bc71d8f3d1fb60a8c75e4e6f9f0e413c1518f0297ff3d645ff8cc71e6a38ee3f090fb2685331e278821528bd2ffe7b88eaf1cdd17461f085d117fe3fb440f85318a620c7a43ac34d20a2020a1bfc875198e3dd41bf8e38998f0ddc1bd8e3e90eb38ec7b883851f0917467f6881f06323d643b0901d0ba23f522f5c64f1142233a09ac62f0c6622ec98f40838106456c1d883a506960d341d683450da6007c0338259274e16342e585c30b1e17ac09a8f071e8235bc4538cc7025a12541f0913b276917ae2c785c30b9616341d8834d068a007c1788aed0d5646442f585df05aa06940cf887511fd020e1d8834d23863d5c02d8083001e09642c6858f212246f42e591c10606067c3fb82d0a383075c15e895511fd46f67d481a105e246828dcc2eb2b111cfe0d9873e8ec720d43b14013906a004a258c6030961424634c90909abb167c6ae498385ca260a08ec47d0239234e99488d290af132c42b486589b62192457c835115d228e41a88a2a36317ac14a4cb98d6632e2478c5a511e121c63388870a35f110c1fe84cb06e6007426683dc8cdf01fc03c8081003e009a0efc1b30cdd07260e481de82bf06cc0af461f8ad2076a262c2fb0c3d0ef626283bca3531acc90d519b85c250f20ecc6b303b14656356948c910715944414721841e1c82101d0291e9a40241018faaa323163c1d8801f11762294293518b8d3a041443a511388ee444c5875189a12a426c1f98ef09f673ad41518fb29fdb3b1c7a382a31fd915de1d8801f0aed461e01f9347010545ee157902ca02340447a382af1d8d33866708b6a907b231c41e517585a2540c44e4ec3a95a383a166cec3039e0b328b9c45f08ba0ff424a51518d8a1d8418f5141842237627f3ce0d204e08848644931926212527e6d0151e9a40a42bf8dd894333f9c70990d121363f3450c902c917f540c45f490788be0ff448351319dbe29ea893cf67227641a2891c441276d446e8898b2b09022c3a83ac37920e933866708b70a22b29dc52f8a7d0bfe285a3e6d3a10f9a44c232ec6b90cb93d6e2c6892695273d6c54951138906121c650510f9696) (q (ReplayFast.packedGroup 6 0x19c65586bd05ae082415b8a61071e2b641fb8259129a4d5415d925287ef036412d82850e6e1c644a6944f280d0ade04184788413075c8d5851f056e46ac264861083b70d3407b807d00b24f7435e865b0c4a23fc6e18873217503de03e942500b101f6011860d00fa0bc40108023069a076a03ec0230c1a008c010834d03b6008c1a683451ad623fc15e83db17fe2b6473d8b7f16f62de462682b080b73c74517402380460ebc02c40238046016402d8caa80ef28dc2278a0e80b701641a680f7004603c4041805b00ee0074086841708f2312203bc08300420d1402c802301ee1af403e834d074e016ca12932d041201dc078886f0c9611e4aa9817507ed192e9ee841b082e111c40c42098d7a0f8406c8629256232c497391c707fe396c53081112aa64bec12c8085047633847938e31187a082202dc059074e0d3403b807d00461af4a1282d70042020c033883500b616ac11d858b14c6394c0c191ab1016471c26991b10cea05d485d813705764454325885d18ed192e92e94af0d6e31fa052d1ad119d008e0528059074e0ebc03b807d0046020c1a680f701e20084033864b23ee1a5c36982590b162a3415d8f408da7411c85082531f8233dc20d464b80b2008c03e8077075e02941d3834d00420d140338e9f174a47dc34c869b25ce184c3258491265a096460f858b02223d02325d1830db5029602c83a7075e01dc03e802301060d3407b80f1004247dc34c80a504b208ec2c58a8d0c3f0aec67040a5a08e4c2485080a5082e4554a8740a5a142105c20d810d004e09245868f250149008e178805901ee03c403e83af0c3e0074011810d24a2104a30fc08300420d3416b843500b20ebc1d3922b226609649e9885d0b160aec8ea4435882e05768aa88fe80b300841a28083069a01640ae84350c72463ca0f90510d7a0c0c40581a104f628a41c7cef11c523bec787838f1d4d10d60ae8059069a008430681db951a313484089191e25057602c834d0da60d14041815d03b6463ca0f91ff20a21af4181880b034209ec906892e83b705741f08059069a3af40108083086a47fc54681db04b24f4c11d8f5905ca217451c444f945a4b1451e44359d7a304c47f415d80b20d341a2808302ba395c330415d810642840ae41dba0fa3d9c737906882bb01641a686d300420d14041861f23fe0ecc8828a0924364c2491f8c1f0fc63ba202cc34d1d7a1b4c010808302ba01640ed83a320a20a4c21a844f2122318c32582bb10ba2db2227c1db069a057482886bb1d7a113a21ac1db01060d340ae80590d7610d48e98cb0886b020c010834d02ba01640ed8ebd0d764144149825323a64c249ee865b235609dc3128a292346216421a84dd027e44ec59c825d1d2d19ce5848c1907020e1c77744b1968a2dc455484b116a5076e0ae86bd069a41440ed805905ae3af4010808300ce113c6b2886523a6217479e444fa7ba3b0221ac6bd20a218e41a293dd186608fc405885910be500c7189419071f464c10a935e83b701640ae834d0da60d140418d6b0c524ac435e865b0bc24e1c12c91ad049e184426491ab19fd01660ae834d1d7a1b4c00f83450106076c327865520a20e3c2eb925b07fe4ac402c844e871f3af40ed815d01060d14369838f0869113e30386550c9e09648d682ff119e490444d85ab0cea207495b88ee886b181c30486550c9e007c1d9925b0dc6286c22792410ce60fda1c7c6070c12195432786d3068a020c00f83b30dc647e20edc34d02ba3af49ee841b082e076c35d848b1962394c1ef41db882e057420d834d27ba0f8475e86d300420d1404190510d7a08fc6588e5307be076c1d98435088e0e3c1d081a1115a00a4a01885909de0c7c737876111123a94881837b2409219691b91e882bb0574306815d00420d3475e86d30106428443283a30bae122c1b782bb27a621744ef8af914f231fc63e8d5118e1219604186d31d7a0574010834521420b5c1a683b310ca0aec1cc920d2556485422788c310f921969e9885d23a905760ae8021068a0d3475e808300ce2192514d2370fc521961788d6b14520e8c2eb86c310ca3d7409f91a323ae136c26685e50b22545c44084e11c9231327aec2f105ae002447f82bd0c96265c5bf8b7916fa06e435994d503013a967528f8b054e3d72737c2152275219643282f094530bc46b591f305e20b5c00488ff057a192c5bf8b7b25d62de2432c8ff057a2ffc3258b6482bb00841a2834d1d7a1b4c041806705e235ac0ed815d1cde219447f415d8836118420b83b505e235ac16b83b3220a28248ec88ff057a392479e93810fc632e40ae8a28a3b347645178b67249702cc5b546db882e1b6c20d5245a1ce31e2010c021248a007434e524581060084369834b069a2b5c925801d2489492ea12924aa4b722848994e5b8ae20db248ac83302610086010891511cb03dc07888e4989309648d69240922b0d2c72d80211956496c56b926b122a396c010808305ae03dc078806700fa01dc1d783a721221e5caa98027021a49b424a8c4908da05cc22c526d97fa3184538946918bd18866be84db0c4149ae56b891524d5016e02d9396a4d7020c8e944798c9e471a039c07308f1496e72d94250041494e5b58a2f28d22d12926c6571955076e20b841b03b6110c9ec4c1390ca0a6248ac0211cb601f403b834d01e2) (ReplayFast.packedGroup 6 0x206e984893303e51be69b286f904ae452406580c7266a452c17f83010af24c2409e881b03ea21ac5a78887129e0d3a44dc1bb1ee251e435b87ad0fbe508c55c8aa71f720bca443c07705ae221c349cab3171e2e447438b5d023e06cc65c8fb90d25221e44d81bb09661ebc3d687e70fbe2c1c43494231571206e174888704651be637c82eb10360bfc129825705ae15e4984893303e621ac5a780771f7a3dc410686b719521ec43eb8c3916664fec5514b07a0ee2e5c9928b608df3206c17f825304ae15e498482d712661be48ef81f495bf3a8c029472d960e2cb456f872d0bb12bae4c48a0d258a274a56fca2515be2bac14695229383419c4e094f512ee55d44e34e3f835a2a4c387895392a636e240dc2ff04a6095c499881a90db21b413a4dfb9df238fc6fd870f1b7541161419044a0ef2e5c9998b8ea0eb088410a8dba97472e8c5cd8bc329ea290a837c2e921f941ae58e834e8df321ac03b94910bf23dc46e086f9041b083403b4dc1966a17e46e08aa29eeb2a8c0578b369d173dd45a64e3f81c238fc7458e6f1ce5270650389c102de273a833c95d12de257c0b789708df30a0437c504785d2555a40dc2e910354116565827d15694106141827d17c917e62fc8b6aa07f45b413d4ff996523f1689d956c9f83088410a8db49f4f3c3415790cc9e0f12d425b8f069f171aec7134f87a72200ec7ae4f819de23d747b982af21353d7689d831f1f064fe479c4ef19d4e44ec7784f5b8b1645ba7a2d215204644127a0c0310076365a79ecf47201a086c6ea4f27a01244ec7a64f1d857a4d6209ec225261204f48e9446b8cca0ade9c28103020a03d2058c0b108d60ada722c0e11c89228e41188a309aa211277ccef91e393c2678484909e3b3d3c387900a9df33d3c817821b1bb52a6604e93a692672a84499413d827a460a49cc3a31271017658e81f1153201741d04b3b88fe283244dccb90d621adc65e45f9956626745c68b3b0bf22e3a318d13b06fd0cf619e8630892f125c44d45e98bd23be23e8cb7d1672265c5c08b73164a1f4411e4f09a6124cfc72d4f07a612124c0fa84471d83111443044858526229c14a810b073e545a241c017273111b6236848509062dc2236cab909022aa21f2d0c308da0fbc1f2446d9f0e426a15bc0b1056e11b2734c6991cd111ae236846b09062c7a75ed11325fd3a3e2cc8e8e81cf02bc0734e95852a545c4534e778c9e496a734c69f0d4a0ad2594ce3d1ee60dec7c143e587ca424a2c2ca05015e2ca218ec31d0b09396e463845e9caf0054aa54e4988ee50cc63d4e43a0023fdc7a2872f1c9d027e23e8ab88137026c04f4e31820e1fda6f6d11d1cd5187e0708dfa826b37b409a83b1003e3d6c30f4e2b96960b6c51b489b873606ba43ac6b90fed08364d1899d2a0a25ca09ac875041a08dc1d8801f2342067c405813505a5083643a83b1003e1b0410684ff0b1a07fc117889b15da5622714c0931ced32fe65f8e28952737e40708e7090eb16c46f68a931c8637b471583a50b1641a4897887495272a4c2d88e309c5737b454985b11c5638c4721cdf11f6e41a483e842f1b6138c67fb8fa71ffe3d1440f8fc49c57095430f4ded8b92187a3e5c99d12e6268c90489908c3f187c3e5472184ba1c8230fc22f0c3d08362a9820c8f9708dc106435b88f60d6a18ec7cb0639371e5b58b71155248245a94dc383563fe26e0d209168136c6277872080b73c7402d82e314f5333635a843c86ef0ddc666838320e90dde837908306ee41da6a8c1b512d533de0de81b712ad202e405889a88cf11fc233420d841a187c1a78a8d92922c72106c61f263e4edc546820d19ed2a3630f85b11ff641f45468df120fe3edc275872104a210ba67bc89b05a6067c8d04ccda0d60df48334c63912a02e230fd1ff0c3d31264479336987b168c7834c1f983e0aac1508db0983f37b414e8dc0983300349204c1385762d3e5a98aa916e24b145b5461f8a9e1b042e28e8106920e943ce8b4f04b208ec2c5861e969f1b041d893830cca3aca1c6c38d20552c26834870f1ecd28a600b8a2895c30ddc80f46758ae619d2425c1d1109522161a1892e8f831adc3e0484b910a219240ece8d03fd1e267fd87891d991e7681f884b207e087440e41ff83fe1e72111caed05a5083610682231b8d0836106820b1c1d2a36a748df11f6e41f47359069041e312a52dc3792169140e28d850280bf005400b8ae100bd28a600a81770bd924dea87919c91cb238c461c56f0ae6211a456c06d037210ca44dc89b14760b74515489b85ca2d3a43ec29d0556416a40ecdd9042e3d320ffc1ff103921ce2f6923c90cb194c44780628a47445c872842b085a148c7c0484ba28236e237cc5990df120ee1508f42903b20ec6dc481982160a62405c2e105c6296a3f1c7e31de1137626e8ccd126d1f8e7b982a320811e1682a8f0d05463e4236dcef11e120f8c78646d39c560a8c733464b9f2a3c4415190588c2322843c2451f8272303223cd56d1ee50fde85282a520890e3e74a8e691c850ade4258b0e8413196c2f288e283b704a40928a1681ef106c924841680fb13248f24021804203cc03e4083a2763b1a03ed1870041016655f827f15f1008e2cf85268043008447291fd00430d2c02c83af00b201f40ed924d01ee076c03e86390046016401083450106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32ea41ec01f00be163c2c682f115da210441e805f1aaa017c42086c1003e163c2c682f11d0e19c42e18d189d0f017c1d686c1003e163c2c682f1114a34647438e8f8dd64462743c021003e22ec1d2858f0b1a229468c868707c2095c6d8886b1ff22d3a741d4db064d39ce1a4834b047137ee118834d045d19e635686789b6314fc61ec525069d280681390c91f8e42547068fe31b6118c608e90268c3f008408e84671ce637ec318861e8b8f195c2e385c11d0111be7dc8a0115710c6e2938c3d063636e2232c4a308c9047608e846315ee2cac2378b1e9c83470424a446588ca43a26c8ca93201130f6109822101c23902293ce85272a36421e9c3d31879128e293902688cb11944fe8e8313b9119623284a29d0711bc5034e73a4c63be265dd53d082e170c24884451a312cc69038b3108fa32ea293ce0d01c23a0a165c6ab0a4e231a0f5c1eb059533de54c8812940311f45c842cb8b96170c1d28d1905961ea467b456189221584886446588f61194500483d8a7e20f2738c1350b920e941a78d4121c939460f582ca9af3163c2c68d789c9708541108d968cbb163c2c6854f1182197209ec01f0279288635986af166124fe46086630a82114a49cc50523663c22492d573164d21869728a208b534d1c430411d823a24e219ec5a9067917a62b385e891ab103430644d989b2235242bc83510ad074e0e98924922f007c1d8893e8657007c1d88916861b0c3419545398d7a14e2199c3090665241e46389069c8f15bc88344198d821062487c473121d0b2e0e982ca9c7f0674409494b8062252a21dc61d087538be2a284e69b87438c9894dc1997212ca67bcaed19ed187e30f8e7299ef370c16848b590d604b47b74885803e22d44424429885206ba65cc1bb19ed17e62fc87cb1ee23a3c6e0446d88da3af2659c3430741305623e90ee97471edc8e281fe82331a6408c4a67869e0e8c19f45bb8d6616ea52ec10b052522860708ecc910f524467b46378602017c283859111424f7c11293090bae497c0248579025618dc17482c500424e944358887169d18de31b83411d3d24e6aa6893894173a9c7878da324ca3bea499c29505822282413c2af1b5d184e6c284dd280650b442f926500a2222475280e114ce1f82068c26f2479004e2c89309044a215c068801287e73b3481683f3204d0176872910500b908b6116902e83cb07943094565854a3fc2116cddb1e9e499480b407b868224ba02fc05f00f60226116802080f701ec2b2913300be0084044807b05de209c0328ad6904f022403d805f00fe2974097812b0aca1a8436c93092642553c1d183ce8113017c044802089d32da45b38b4510aa2d4a044c05f1416020403d81fb044e0ba45be80fb0b5a096c112957d2706209c1d9829509d2175c129893307c230541f0825b08023fe40448f731c7a00dc7ae4a5d844e29720e4c511174502263879093211239c47dd908b061a144c02a80350112072261ccf492276401260acf811de255447c38f7297f701947934ba389de4a2203dc05f00f62dfe177802080f7089402f802100f6460c17483011b2901ee112918300f51a76806913b1ea101ee12b805f004201fc5bf807b00be00840fd873480f7017c010807f044a01ec34e8b7f85fe204c1cd8a9880f70084174807a8d3b017c010807f00f2089c0fd808105ae094c13b82e905fe204c097869d07c2007406b83a31ff21cb48ea828117452df603f866f1667092443648279eb6209a575d00d0e1e3d42505c34500bd233677a82a32085218600f93831199020604080208df3089c010451794162d045ca828113450c6e7578e0e80bf017c37c805f06361554441431b84ae017c9d2822903f60ba428b8253068623dc112829511fe107409783e11d3e04ac01487351ff20c6c7258aea86372ccc89d831b0ed61b9443080871e712dce70082a51bc92cce7dd8fe1182a4222583cf551f6208046f04aeb9c8e1dd473c4aa78c2227067d38f90927331ec2388cb288cf25644d1899d12e6266ca48811f08ce1ac48f8420d91220832430c8911c7d145e18085168e5b27045758a04841b38fc1064611892a04bc30684771d7a46eca158f188a2f089428b86108df3195c85046d98db2106a2ecc58710c221ca0efd04926a9017e37c83af00bd03a643582bd15bd017e37c825704a64d940ef81c30e5a17642eb9309044a04f41a783a31272286420b915500be03a250cc6a7221603a24a7cab5156e2ae45558aa9156217f4449493987460d3c15e87dd080223fa2ecc2eb0af204bc49c85d710d618342308c4d07460d3c1948a19129e06d455385d917262d848ee8b7e8bb346543fe878d160e2df42ec8b72960f38bca158a2e954f2e047178b70929f2adc556942b141d24e616282c30bae24e48ef8f070a451f469e58ab68e5b094c0e186c305e2175c73b834f0cb64f741d1832921ca18a4290827710d6005c353805f1ca204fc3e88b6484e74d64453827321651a0614a88fe83bf08cc0eb82e929da07ec2bc82d70746089409e829512660f842eb848b08c20d3c9de8329129e077c3968ff9180e320453d8b1b185d077e7fc8edf03be17f434087f90ffa1d2c3c692f717f6176460241df95fa30c462d8c0902d2127c06081de929f419c4a78989141a274c58d89c4929f3fe44dd897b2526278a499c12f11fd) (ReplayFast.packedGroup 6 0x24600f84010a1622e203fc3a505fe0eb43608013094602cc16b801f05e2008403f853f0a8e17141a18d6b0ac2104436c809107be231c35582c7058a4e1492c86a7041a171c22e420d80421144088820c8ac34e1417882d7003e100424892590d4e231c35582c7058a158472d85c7835e455c06b45618922008422582bb041901fe360834f0e8e1584161807e8ac315848f1867e820f041c17482928aef32d41784561a63e327c16a4531854e210a059c0130946106c1d68f25016614c412885608a630eb400f85308947153c2f240b38836105c1d68491088a0f1c7928e410d820ed42d883e10026007c15d80b30bd6154c29f8547069a17142e384a309ce3644355855916020b142bb902a8bd70eb4298c50b0a6112ce35884b28bd339d465c8af68bcb4c7c31e45c78b8a151c29f83ad0836105c7298f250922139c2b083c71c8d170679688051b6a07f46e245618a7e151c2b045779c22081c7e545619c82124486085768a631d1c72088a48a4f3f046fe44a3945e2d9c9258b6e88cb0e0c1bc8f00886b37fc6fb83811b1d0d6e40f8f4709e24032187cd6b061d0c6e0f192aa8597366c4138de083d71a2c33c40b393b225844ee80b313c1079e3bf845880ff1a9451982d5028e2a1a03cc8910e69004e03c807f00260bbc739407f80fe017c12981e7242a47fc1d941e7802601e42aa807f00be4c2411890511a9501fe0098079003e16342aa892700260bbc03cc079214201fc0978079044a004c03f86371ce60f840fd910b1f8a3e5c7af82a11ecd01fe03f91ff03ce01e485084950c223c3448c907a83cf01e4009807f1ce6428421a407f80f20d6c02f4079802601e400f81e7025e163c2a98231047201fc129858d04ae07ac0eb831b0b86172c6ca41e7803e163c009855300f208c411c807f04a6163412b81eb03ae0c6c2e185cb1ce6079c1f0855304720e940fd86a324b20dc47fc8b09226239fc1728c0683cf163ca9e84171ca622ec2f4884880f301e41d684950c1a04bc55340cd9d12398c1528e3c80f3170c2e583a5075a004c2a9858f04ae094c00f8d6f00f2456c8f580cd03ce089c0d388bb0bca396c248811d08220d0423240798b96170c6b782ff074a004c12b8079059601fc1a58d3b08350b2e17488a7074a0eb42a985b103f641bc1a783251a76149a03cc5cb0b86004c17488a71ade0bfc1d283ad0aa616342c7801f108214c403c807f044e0d140ba836b0596128c34f83cf19e114c62e585c300260ba44538d6f075a154c2d881fb04ae41bc1a793df0a4f3614a0180530e5a50b442f80e111121d7c278881089472a641b8801d10dd119e7418d4a880b128c874422d8932127424f8c888027004c8ff8405045a172427f8013044a4cfc44281a125f9101611685c9274908b6010840500261edc1169309044a095c2bc801f23fe1af41d98303033a0684330850523a6489449c957d11920f8403d861e880b004c3db822d04a615e48ff80771ee2371c1d98693242a226c2fc82e5167d0f4e24386dc845b1634009801f0b96170c11689271add0c6e2e185cb12aa24fc6b9422d803e004c32e83ad0b86172c01087b70b1a163c12b8579234239c403b819f06821f2c6f6880b12320b941668e31141504f69038b311901034e23f847d13c5027e32b91e68027004c18d888280270f4c31c809f06820c6c283802105ae095c1298579003e305c2b380d3080a43dc92c86a700924f7c958891d03a60bac17f85d70026206c08e886b111608b49b6846705023dd2069c31b013e089460b83d30682034c35d85eb027a1a02069cc170ace141cabe930925e218e401082d704ae094c2bc83b300f648540d381a10356034c8b98b13143607d4248811d10d608b417586bd26da121423382810c250f4e18d8637013e0c6c1adcc17044a0c04850893311fd0c6e00f809f0a0e16341e9854f04ae15e42e183ad068235e487b8d7308121ae400f88c10d56199c2f886390b620bac453831b169e01dc7de949106b62ae423e8784863700847f38527141605e443084190636459a20cc98512f611ec4c543d38b920eb4360809f0a0e0f4c68083270c1a003c2e18eb287a7027c19282ff0d820f4c00f809f0a0e16341788aed0042095c2e183a50682355429888ff080a1a9c67b9003023a11921e9c1ef013e4f7c00f85070b1a0bc457684090d8223fc2e183410a610c6e13e831a813f027c02f83d3003e35cc6bc43d380be172402f83ad04ae017c2c6809f05e204bc0f780210096007c2c78aed04a6017c2c6858f0b6200841a7861108320f4c451441980420d3c58e8a0083df0eb424a409f80be16342d8802104a615e400f81ef0a9e35741d68d79069e0e942f888cf0a4a21ac20c802110d600841758077169e3ef4429809f1401106650d805f0d720f8412b93390d0e0bac4538b4f165244ec3f141ef80be16342c78253003e0bc457686c1075a10642d1915b1ade0af40f788bb0ac219c220cc05f003e20f420c853f0b82171c45d86718122104220cc05f1aaa20f402f83ad05e20f8445a86710d4e1062338c4d50d8216342c7802104ae15e400f81f50b860e944358d190f5219c430f44198b86106245ac83d00be1b0400f858f0b1a0bc416b88a51a323a3c2c6801f004222ec1d283ad04ae32ec08b925906e219fc6d888b49977163400f86c10b1e)) (q (ReplayFast.packedGroup 6 0x17b474647cba24a4e6a3e0c397069d1e6652d90ca8f0b19bc0104765aa02505a3a2c2cd03ee04d23a1c04f040201c2232cf8f08ca3bcc1be8eee8dcf3b741bc8ed88c8b1d941904035806a00bc6c4462983f6183e01087b68ab709344094483899a1324241938c80ff0ec403f40d59e8603547d244af90f63bb2255c229030511d637387872451118e20685d688770d4c9144405832a49521fcc06d05bd079e35b921d2351058e126812b004206fc25580f9018a032c99a847507f2045c16b810902c6079c25483b10876118c03b944b129d058e01081bf095603e40658109266a03141fc811708ea1dfc0f38301076204bc0b18341069210147fa8b6d15521f045b44405804210120b1c3b10db239dc088846302c512ae12681bf01de204a23ac3f90bae045c51b8475171e2acc5c881b305d62d2c98292c916b911d612682d70c720bc41d88b8d0d6618e451b8117037e04ac40991e115660424064901303662e0c4079368887710ec35b940088772e343598b8e87f706ec257815a87f309340df881301de09341d789bf08c2045c16b83b107f20bac88b83fb147628dca688a3c87f70fec5c28b9326362e321fdc46107f62acc5c18b8f036604ec359861b101e4d9a1fdca852ac604ec55743f9849a04ac09782f11ef200840df85eb1026032492c86a708164ce418083b100be1e8c8e58842878b03bc71f80f4849b06fc1fd86bd00820fe402282eb0bd60f148a58049001a002c12c9241049a134c328862910850fee1fc83c50082011499a81bf27e61f3c07c914b001a0ec412c9241103e0bc418084d309b64de43c28a19008201241a743f9878a0104022914b001a4c3c063c0c7245649021e2c0490762017a1aad30f0c1a031a182cfd51c3d0b7e17092ec849b15bc1268fda80ab144c02a416396e228bca9c8b6f02c65414554416385ae32aa051c3b10146058c4d040a38e8e0ec41d6899d12b2505c3d5878729220c144cb80a3263e164c2d085a3132a263459282fd0186499c19486b5133210c46b592e7026e263c16f843b13350d462ff89a2860b0ec41d6899d0d6a028c4cc85b112b250543d786f70f321f9c182860129ea260c09286470c8a263c30c9117076a0fe41fd847512750c161d8943a85bf1ad425587af0fce263c16f908d10522514a5f40a382c6028c3a34163876225cc35c85cf0b4226548f1898d1882007c4d183ad133a4b443a287ad06a2458c6ae8993092a0d4c4cd845d02c61f2c1c092ba81470ec44d18c411342186c18287ed01460b5ca0e430587621ecc1d6899d29ae264a051c6c1076247fc181802112b252440ce813b076225cc4ce85a3131a0bf42d089950186164c4d186b108fe0c143a28d3713360d4419483548113022446c86f915b206b2044c089035a37640fd889101461d0c48840a38a363d34804803d09fa195c30790e122b240847f785b10762004c08087e920561d8418e878f0ab6157446a90191fa6409c05183e3074a0f1246cc4f3035919f6a378dd88973043433e40d789160f1c46c84b90d3e520a038c02f00e1015e02b80d690a7214caaa90aa926744141d081a7034206ac9d68d1e92533fc46e8821b1e850cf619e88c6924f0b140f9417d836a02bc0be492594ae403a3c2c2c50f0922e695585ad19a9222e98780c6910f01bc8cf939290c31a6492b40c78762031c1a4805f110e04bc1f088b9018e4cd49f981bf035e03148a582e906921d4c11481fb01b2096492085e506024d547238343085a10040888fc51115031e45c80c7117208cc99a8301037e0ba48a4914b10c1232635582c5125122e62358887910e0e9c1d8830105d2452c45c4887910e08a4128939707620ba418083a711733a5447f48b586fa422a452c11d21d11cf63e3873d0511228e35091729137141c02f488b9ee63ca4a178db88d171a2ca79488981b243a2443c88704ae031e119914b05d20ec412b8889018e4522444d30903f1221e17481bf0466221c99a914b01f217b440f83011251221e0df80ef05d2297447f48858d420944916488380a242aa437d4030b6e1ba22cfc9252ae6167a430c81f1a3d09762db8e1480ab097402a90f490a7143c2898fc890870e9ca6f423fa7ba196c11f80170a4121062b88d268a631e0c99b44e189c219cc1fa8530907b1a2c32148278a16389a21acf89042610d240fc0c524d110d66c9843489db13dc276481b8a4e3cf2402d1c90c912006805909d0b6e427a2b0c5610b6e3c523d4ce6504711ba637490651f460a8c78f47538ea645da3c2ca950d551d7ea7590968dd70e0c00d46dda78e3e52349c3831c651a06a048dbe8cff30140b78c2c8cf3112c050467180be0962279c80120763b0a276c4ed1f3e13cc7d044ed89e213b42758fa28ccf37ac6df82a51c39197689f8f928c6f436415290608c3f37a470d4613a1a20a9482b46119f32435c152905c8bf3415486682a51f2117ae99a914b1a5117969be92408b8f22a49f9459f88e232ba2b0cf9b1e2e0a8c82f44a3915203e21efc85d12090b064c9899f0b06268a106cb3b1409041e4439491146d02ce0d98d5081232d7c59a8281132101fe059807f0dd6004c25186c12232199492c810705e20b04355859d0b46490203fc6c10026128c05985b100fe07ec2a982e90e8e478c9c2859f17ea352c048828f20123eac72a8c4b2051) (ReplayFast.packedGroup 6 0xcac220828318fe29e457c8c2d037217a62f4846108fe175c63b45e994f2047c964929b0b1e3012220c9e312c225ec4e48e75023e1104964929b1376163e14594348883118423f85d713b90cae02c809f928a1c0a02cc32b013e01641d889e3178a09f45b8432b80b216c419586c1088201642a8c3b10aa60ac60098b30813f17a404f8a17258a297a04fc09f00b216c419586c10562110617785510882198a158c0590cfe17a40dd809f0d82019457d85fd05ca0ac43b2833519962bcc294861515a22cc417495892242163c728467f80b217a404f81b10b620cac1d8897b2aea1ed44f0409f8bd201641d8867f013e264c4bd82e12a09027e02c8b6713be17a423f867f2a72027c02c85b106560ec4170827d2a662ef4009854f1aba1d1a33fc67f145d277e55f827d155117a62f489df075a01624edc97b096255a4a1b89da838312c4ab481c093bf01641d889de8bd301642d8832b0bd21ed61778cba8bd301643da8af7096231e435683b10bd231b453b47b580b20ec4a7687b50752290c4dd89e102de2722521d13123fe0b5c5218c0715f630bc62c8139023e54a2521d13114862e6e5688cf70961290e0b7929315c5277e4ee8b6b04fa2efa33fc0590762290c13e8960813f01641d889e116de09f45e1405980b2027c4ef8f3516da31fc33f8c7717362be233fd4ed23fe31f4174867e973706d423f8d4518fa4c341778a79033e047c616929b16360a2c98e8c04813f027c5e2809f00b226a41418b37157e2eac9628bbf29da47fc5e182e902de2e6a04fc059050209fc4c9897b1392278c04f82ef05d227840b789ba813f47fc96289dc80b3027c57e8059013e0204631ca17261e2bec17285fd15c605bc56882e9150647fc294876515ed29aea7a8ad080b3016404fc09f14d60ebc6318d0d1a322dacaba847f16de50945a28b1b16a53466170827f1da934365df957508fe2f0ca128b9b16362eaa631cbc518fe09fc5b841c1a86e2da204fd30f013e318c0e08d0185d244c2631ca7d261e29ec2fe8a7714fa22cc52f409fa61e027c0d98c63190231f408f86af18e604f463c92010f5a458c8e88c2e98e74c3c64081c105d230bc6038b1b08e650dc6394c63813e318c63f95752ad231dca1b8c7098c7027c1d78c6299ef50dcab492931801318e35981b318c631ec636c11f0bfa55a4172936918de31a494692931805318e359930f2aea318c08f94f518120ba4a7b8699263204dc09d82d129fe31b2678d30f0961027e04f8059261e285c5788afb15fa17ec097860d2851016602c8aa894d729e4521827f145d12c60978cd50961027e0978cd5013e2ef4630827f16ca4c3c258c85114d5027e09781bf013e3c4c428930d1956509416b8603096231fc13f8bc4813f06fc30693c3261a32aca12809f05ae07cc56c84b099ab047c0ed8a70997715448914caf9d56369a64fc1fb193700842794c8982de2cb2394c4f506f21ca43f043ef87de3c4a631c2e5190105c61728170905b11c44164c4ba2723d9a60bc7d91f3d2fd60238c62974713dc278903496cf0eb45a74b3f8b464fc259dc94b001204a45074b3589de4a2a49bc51b126d2cc65fa87469653148c41145cd8b9a17147404b05876228e2580c30700a24542051c0a3133d2bb61cb915e95c301fc0f74aa780a2144c10393c88a3f04ec28f4a95a3122c141f890cc950b277c71d8992910f13bc7ec483d80a2221a134c59904d11a16342883c8417082c75848e78042366a310d1af07fa0c9c006800f0c41226e85b83810fb23a123f2c2b711cd1f6685b83790266425a205c2b721b504ce20580470fb204cc78747d99f26102c9a082af21a1102e85b837d219104ce20582b702650f467bb939c872712d424a436989aa0f42182c4e3072506de18b8304819f033c1b440b3836e02ca196c58f11350c36196830c8bb308a42ec479f83f62e8a2b6c56d26410c768378238833b13d418e4073833a01ca29cc1d10a711bfe0fd90448d2b0b843f243d1899a3e121c9c4d507a10d4e2458c5c85f70bec356861d0d2905f6060816b06a605f437f87870f3e0e4c34687d894b701146314a57890e4b22519c54d1c5d164644d8590943306fc010886b22964cd484746f1a4b2074a075c0eb0de2049a304c6090a921982505c2af21450f768a9844309b61bf41ee8d0d02191f361c087cc913f0e1c26043bb84360144017807103aa023c932881103721c5c359936922c107860fd802080df083c288804f005e1df438b90f103c21c64365871d0dbe13c464d806f26161d0c35983ba8c5b15a42218d7d032e00741ee889f099a172c99f433d867a0ad21e8c62d07a1280635884a093b30e0c5704187830e32724c7ce8b131d130601884c0937f4d5c12743db861e0f6a4d0cecd07e2409a4ccce371b1a084c727498d81020d241f0879d224d260e4c18db31ed63d949f38f22930741b489d8def100e3ed2214c4290d5525566fa82a51bc5253e44582388f9315743e4912c9297047ca61448189020bca493c69f0d32212449348bb91761d1a0bfc6bd05d605fa4a2c3b1002524ee1f0812e927318a428d81fe91d30fd44744911870e45c246cc213011d235606c88a9009a023a408c4f104362044633487b89e22044a27482989e2086c0288070898316dc275894b09820c7240fcb23227a1c64260936a901f))) (q (q (ReplayFast.packedGroup 6 0x1e6484a48e58692390ca7485e891a7014448846bf8d7e173a44ed37b229a0a7447c8ee090cf06d44874851823e2d5ca898b468fff219c42881ed0ffe2b0c0978a47023e2eb44d68b39004201b48c58cc11b3e037417581391739219e5618bd70ffe219ca768bd090cf291c23f92d10f5a458c1b18bac90a32ef456181ed135a21445e88a47288e2f5a428cbd710a207b44d680c10386291c3ff83ad177a2f4c3578583196e1f6c98686ef0f362ce2428c3a3178d202686e834e8fff291c5ea812f0c1a2b0c5eb85fd023e3c4a3dac52915b11d3e544811f161d164e2c98a6284bb385c12e8dda8223044402c443799aa2bc20f6c00903da10dc5ea82e50e9e02045eb83550bfa47fc5e893bb2aea318a3a7c12f03da2ce43a78ad9086e18a417882bd17aa0ec45e9852f0c1a500a3a7c437076207b45ea8bd3167214bc010800905ca0ebc1a18bd103764eac448879d179e161c4938430886f07b40df915d173a07b456181ed0012047c0d98bd7175a295c5de41ed837e00241d88683019210dc0f6930f22ba008407c825704a229749cb8fa9002e1d3c4a6894b2a4e047c58a8af115ca160c1468ff31bd6084c7b147a58d5e1ffa3a7c021075e3af424a8ecf1e2e369475484f704262352381c5ed19b110de48a8041008a03e20f6c0c9037e00243418703010203e40f68251193107b60df80c901f202d405b835505e2252c0f6889d115210dc24983af1d7a3a62381c081075e06fc06480f9014e0ec43068f130db6214433f84951d7a3c5c2c18c3b19422c540b488088db7048c651467f8762094c92785911931162627b858903a9099e684826711f63c4a133c2a504cd183e4bd8afb15de333457b45f9a5ae0f1c3d241558db64dec0aa91a48a7709bc29d45d983a223921f7c3f107dd0eee14e82a91db1093e1558f12843b3a6c7648ed11b362e8c1dd409b8136093a105c8ab24590816102820b1b35081610e82051b3114ce9d1853283cb06cca3b41c1837606cc57b413d801a00740e040b1801a079202cc0b100b2442409e930f226217646408c0929ea0ebc63d45d9a61e0cac25891310bb22fc461795750bf230aa2ecd30f0bb2301c58d8c73240d1766aba816f2ad219fc601432b95a22bec571816f15f904f62ec80590162442419582ef027a02c402c91090bb20cac177860f13c630c46408c09030a2bf2307c0b100b244243078b9b180d19fea1b8c008c1f17e46178afb289a2c6a2fcc16f15c612c4ab49437185104f609e867e8bb30164058910922620bbc195413d81620164884813d180e3024aba8ad0827b53d46178c8115f604f458d432ba3fe02c402c910906561af4898867f0c1e02c402c910923fe0cac35e91310bb219fa195c05923fe02c4884832b226217e433fcc0313ba2bdc63c8185185517e60588059221217e4307cbf118124b1456845f9865602c402c910922621766058874f21cd0cae8ff832b14fa297c220ca17258a29da195c059060606848ff80b1221211045688afd15ee0b6c09c93e915e21554195444180b247fc058910908822fc460192c51811110602c844123fe02c488481390bb230ac08f82db051a037469592bd19d517660588555060606848ff80b100b20cac097811f092a11dc16d8eea88a7198c2a5845280970c94025432b8ec619820f2c01d166507060f288d2816302c411d8021065607043ce8ce081630cac0e080b100b2485464c83b2889b25ec49e8a16865747fc0e0c44d03820cac52f8c3115c61764aba8c2a889b008402c844d229606fc064832b0c720bc4058883514f202dc05a81ed18fe2be444e80272ad210dc63841c183820cac359802100b211348a581bf019218e41788835016e02d40f68a7d15fa227445485d9023e05a421b8c7b023a219a0e0c66d03820cac2978021089a18e417885d900b2452c0df80c905ae20d405b80b5113a06bc0f681750bf107b60f68251272d17e62fe811d1cd917661d7844d865618e40e082d7016217645428961089a17f43b289db13b9176605881c1065618e417882d7050629e403681b918fe02c453c832b0c721ab42fe818118d6052c8ea81c315f255a425888ed18e111364f1828318fd0706517832b0c722d3c5b881c1155102c65b380210d820eb402c85a307620cac31c80b1060606848f5823b04a21134740805b1332176407089dd13c625ec2ff89c88bb336cc6fa82af1b3e0a947188de2889b183c058c6c100b202c44a291e281631b041d680590b460cac31c8835016247ac13b81a70342140c28d82c5057a17642a38e81118e047424885f8816300840a880590d820eb42d18eb9065618e441a851b04da0d2417882c5057a1aac17f8e81035e11342a3807f118e02c42fc45e9a0362c22195c7030656264c2a787030f6a19fc220828315f230b473a85e893271ed4381832b13c62dc4141854f18fd1ed6381832b00b2032404086bd195606fc8a594250ca2195c442846b0d5642cc47f470396de1c0c4f0828318fa0eb4922432b80b20cac5b78c810f6a27841418c7d12920eb42bc8c79185e482457d47b586561c0e87383af18f10cae64d832b075e0cac5178aa903662dc45b5847f0f6a1c0c5b292d102421eb48b191d116a51ed602c922d04763382381c5ab00b10cae1958b710cff28bc5548b53258a2dac8ff82eb0bae2d142308b1a8657) (ReplayFast.packedGroup 6 0x1d843f48383000a357c0c9c0cf1ada0f746a9418d82f234fa001c02f04020752000c49f093a13d41bc835d0006440c1988761000105e610f8509000a033c86e84031abd0016067821f076a00149a08d6d21ee33bc1a583e70c8a335a002cd3f019e087c00283eb07c633bc07fc7e51ad900160028761220203fa002c49b093a05e41e083bf000a12fc18f41798f221dbc07fc90f065e335c1a68d70819f087c07f8179019e12dc0c98d5f019e0ebc009818d06d633946778d77070e47b20c9c4430dfa12e20bcc5d7019d04861f88d6c81ff354c67282f506d5033e24d8499019e2c7c24f8c8b19ca0e9c3678c6e819f04841b58317043e03fc0bc8193093a1264634849f18ae0cdc10f85f10d124bcc6018a77256210ac63c86a50e7e033c62f849d093231a424f8c57066e23c4489821f1d3e170c2808785069d064e1ff849482f303fc090836b19ca087c24e8499070e02bc11685b10762245c0bc819313e908b667280ff06d60e1c24f8499045a2a0415a84891aed0ad6672836b06f6063408f8cec845b33941b58387043e08b41b38772845b339445a836a81ff127c24c8b0301fe0e9c4c240ff99ca0dac24c8af7070e127c581888d093a2c64090818d006e0c5c18380d9015613e40098337088633d46b48d4f1a8603fc1e380511b060d3466f41939aee168428285cb0b92163415a412186d6339424c8121045a064c2228af6845b33941d8836b093211144ee419399ca02bc02c845719ca02bc1164179893e12645818c57015e27a2090c21f093204840bc819315ed05e6090818d19ca0e1402c8d2502f233a21c2c21f032715ac3688367226504860c6836b19ca127c24c8b0318ae2a040c98385024233ca22bc1791a4908b602c818d19d1064e0c6836b062e127c24c822d0826320a0c6c45b0bf2115c0c684950ad5063608b85f90932115c62f8499043e17c43478193031a1a2463d94bb15ed115e3a085f908b6087c24e8499081a101c2b5845708b21a7c0d292d718d11d0624d84990bf2127c645845b074e13e463745f9843e118c097456b86d633941bd83851aad13e61b58ce506f60e1c0098d5a88b704bc27c84890da2087c24d8499080e15ac2fc8741072e10ac216869f034a116c637474189f21224368821f080e15ac3a085f9893e126c08c839718aa035e06b86990bf104662158119085915ae24f849d0ad60e8c6294773a26635da3a0c49f0932315a368c36b19ca0e1c1c28d7e8d9f02bc4fe45f98d2e17e21b5c36b1a7d191648787730da2357a1b5cce506d634141a086450eee243c6a44645869243b46b8436b86920d041a58cdd1986334419787770e3e464c664432786d60c9a27dc38900b113e699c821e8913087c2828945267d0fa6197890f19b90f1e3679230843f087c1a58349078e44041a083e9246633721f4c21f078e44041a08349121e48646a643c7843e1c5c1a5834919ae35c46338d04843f34fc1e38d7b2422087c1e38d6c843f341410f8d7b007a35dc27c83830c8a12221e3cd3f078e35ec1f48cd700621d0467784fb241623a46af8761088644048b5890f072e35223a0ccd7006235ec90589c31abd18b6018803b198113ee10f8d7b1aee33bc6a9803b07ea13ea1f4c3c71af618b41f483f51abe270c677462d843e35dc1e380f30c5a33bc01d84fb0b52354a316c03f056f0adc09544fb86ba1de4a3343c789f63392116c49f093208b41e38c828b0b126c24e849918d20f1c637456b893a126463444fb843e35dc27d834106920d2c6a485851ae113ee69f84fb0686352401b89110ec2440427d834d121e335a27dcd711a7e00dc27d856a8b0b335c3c98d208ad7352436789108a0f127c24d849d18a631541e38c5089f713ec6bd84f910f2141c10f8d7b093e126c9088d771aa6110c1c3839718a9141e6bd84f910f200dc10f849f09361d043b38d771aa61e9c1c38489072e35b42218c5489f735ec01b920b1abd0cf6197890f1ace0d3466942f586f60164690421f84ae087c17a85690682141c1a5849f0932004c1d383af27e624841168e6908610bd610f8d7b04ae141c1a5849f0936126400983a706820ebc9f993351242322c11691bf120e2c4c8758c82843f348491084fb00b20dec6a9833d1a6a0bd46b885691af618b427d82f5067a348410f863f0b0a35241cb836d0cc2127c24c8c87286e324227dc33d1af634cc1558cfc85eb0bd46909221067a35ec2b4856b126634cc69c8d1106ca1e0438f84fb19f924ce69080590ad2488445ac37b1aa5170e73492e68b0b3d5c197433d9a42095c19e8ce51a7e0164222c3851ad90cf62c29220856b0ad419e8449118e111445a45859a4218b4196805f0b1a170c2e485cb12660164057858509220ec400f8d7b093e126c1d48f8b191e17f46464585893e16141d4848b15fd16161d88d7b093a12645958b190bfa32c42c249338762007c24f849d093224cc4c989ed13ea27a41e382b5067a112446388b58a4a22d24c9c3b10752122c4f249338762127c24d849913fa0ea44f3462d84ae35ec690862d1a7d13ee27d821124ed18b69088ce507d20f8402c837b1aa618b46af46cfa26e0cba07fd17901fe1b3a368c6d122f124562758ad926a5244627a938a921f127c24e914286bb0de41ae48fb84260752476c3a7002522d697989328d271a4c45a90988f33)) (q (ReplayFast.packedGroup 6 0x70436194f70655070657e82df15e6083c50b83910c362bdc0e0833489670e4402c84b315a20ba47fd44b392f612cc57c820f142e0eb4a7a8af68967083c50b81b905be2bcc1c8861b09662bdc19a8afc8723083c1728a1685bf083c27c8af70d6a0b7c4bd85050b0a285c1d28aef26221eac3988a6b00b20ba48848b2107222afa2c2c50509f20b7c4bd820f0c7201645548a1700da141e1d2860e8a0b285c57c84f915ee0b7c4bd820f0a0a0f9c5544505841e13e457b82df12f6505c3d5873114d60164174910916424a6455f44f9942e0eb457c82df12f612ce10786390a090b7e50b820f00b20ebc57b82df07622be43598081074e2bbc2cb91a90b7e2aa429494f515062b4216fca17041e1f6c3d982d9a82e0ebc57b420f942e12cc57c82d905be2bec1758ad102720b5c1778aa90952070427c897b0d6e0164a3c914726321ebc092874b15e2141c5798623062a075c1078abf0b261d22283c2df15f60bac56880591ef22b8c149828d1fdd13e628382df95f61af416f8ad1142e0b6443f805915fa2b8c6de82db051a2bc47f5860926fa24fa16fcafb09f20b642598af90952285c0e094790f621bb43d786f70b0a2aa4036879b032a0b7a2c2c2d909662be457d8059261e44244bd8abf195216643d587310ad71fc40eb91b8896712cc1d28aee896715ac57d80590b0a019c2e18aa92342154c259823703421eac0eb87311b5a2afc40b88f48b870ec44bd806d142d16161d8897b05b206f402c91850dda1ec4259c2d9076212cc4bd456b876225ec283cafb05de2aa450b806d05d62b4409c82d705b24bb437b87af096706f42598afc85b32bdc1d68afb15ee2be416c8afc8a0b141455491ff05d20caa282cafb115a0e8c57742d9a9da2aa4357805915c6175c33684610a0a46342f8860302fe2bc4568848b05b20a3457a885525822bcc3aa8757243e1d2c3eb8a170a5204e462185be8a0b1ff437794ed15520e8c1d78aef12f603043cd8a1689f332ac4bd4189a01e062480344a792e62adc5078ab5155e2ae451085fd0372129a277cda3234e382a262c553046512fe40c88fe8973220403240cb8762032c064883887d70f84611813e867f0aec02c42198ada1e5a101c33f07620864101934704ae23d42a99557264d080e19f855304ae0ec400f84d9264e16749ee88cf03de095c19f855307d64c9c1a585a12a7e089c2d8820287d70cfc2a982571285080e1f58202867f095c35c854f0b9e167498f84d9067e0ec400f91870cb6233c1a785091011126e1d893470936004c1a18345067e12743a3831d05e232d4543449f9342402224ec3b100262522101c38d0405126e1a08345026a0d0c1d8801304722a3219fc3b1270a0cfc12b86b90762007c1a18d5d0b9d0cfe19f83b127050cfe19f85c510ca21d447f433f874a1274290863d27860cfc1d684950d72126c1a2825723c60d049e988dd10d608cc5a78465129601da24ec3b1268d00060008aac893715c457644999c7238941518e6087eb3a9c1fa8f9689130a747f7445b8d56231c863438b81820e2a22bd0c507864162183c30706124222222cfcb121a42b2211c1df05751066017875a880b39147aa439b8832034e0698423140d015e1cd8056849f0aa412743ef80b23fea1f5c0cf00b10fa60d683e91c7a36e47b98f951efa038446943e98e1e37e484c8a93211213dc02888d887cf0a0c35a806d05ce101497043e39b92170410981fd070637321e3c213040e3a5a1e0c56f0d550efe84a870f1f210ed650f8982870b21240fa437386e60aea1b5c0ed001e4dd21b3c25b0d0622aa118c2311ba608e2000c00110a10bee00082fa86cb0004262435d800253ea19ec00126550cc6000870a81bb000406e432f80021ee218cc0010e19066e000819a85eb000436b42b580021c02159c0010f7d095600087bc845b00043dd421f80021c52100c2011db63d1a100c03d00723b1a0e9cec71d960de4769419383a645d20c6c26d137d05e602982bd123d04868428f69054a40f207fd189152a0fbc78640fba08e08e2067c6930f310016280892c800300041a180fb031a033c10f812102f235c469a8d05055233bc07f8d5f1a6a0aa467783e3000905e668280fb1a6a033c10f82a9053a33bc6978045080e49f207dc121031a033c10f8d711a0a03ec6af817919de064c1f180fe8327357c0bc800519dd03ee067821f01f6080467740fb843e08b41f083f11ada064c07d91b31aed08b63fa8761054643c4697829702260acc8318d0a800300046a4418d99ae00041a28d4882f30fac8bf87f4824300046a483411a7d03ee26b877906b900162778031063e1d843c780cf093612747378d1d078203ec3324001800a357c10f85e1031a095415a812108c24e1c0c980011aed0486116818d0c5a05e41f491010ec20bd4277831f024233ba17ac1791ae10ad6116818d0c5a05e41f491010ec20f8418f84ef1ae1095610f8201019d08b611680cf007e001410f8d5f265e33ba116c18d02f200140678d5f1ae20cbc1e3877107c20fc43bd819300020d946bb82551a290806022932e82f3033c12b8d77069a05e41008d3f07c2001427a822d07060c643b09101067a16141d18506845b0f84002821f045a18b418f87612202243c66983ff19b508b610f840d080e358a100c18d19ae000427a890f2202) (q (ReplayFast.packedGroup 6 0x28e45c68b75036611f4256907b0f561e1c13c8341240641c449a8ee884f337c483e8ffb044216dc1a7906906520de45929073167a2c5c9a28278861f020483e8df1076239ac1879069024241fc44f8ffa861f39ac83e80811be200ac1d880d902420d0483f907118423fea115cdb3227637ba030c19f0356018408582c9052504664548aa080c301840cf81ab0b0e08ac08c80f904d707ec00988e4834b06941a380e11cbe0a9471b41a592aa36ca08cc1190b0e040c13541198cca161c135406180c2161c7b340618232146c03081f70592161c010812f1dd23b141518de304262cea08cc51b00c207dc16485871926018491e85870356146c28082490aae14ec303836704f102861d680d7074612cc1f081190682028462e86bb0c0e0ffc206830f068a0d0c88b83d10a0629fc17790e515b23bc467d838c814304641a084b3068a02840d28413080e0ffc23285028827028408c834107c2445c2eb840d23fe0bc40fd8ef086bb1f6478d41a581ae0e8c0d240a18232035c1d1811706ba311c0508adb0dfa10a40d784b5084e104a1aec11906860d141a084b308560d741f087b7224e107489d86dc883b0aa47b9435d86ba10ac08c8345022e0d0401d84b306860ebc20e83e10bae0ffc9c191171aca29843f1831f09321d843b5878f0e3e115c3ec837918ce3e0a24cc681207244ea215c4f902310d7608c8345068212cc15d8502861f1a1c0508adb0dfa10a216cc03d1e8100ee01d803928090696915836c8233141c21586a50d3e046420684b508124ac428281ab034a35ac74f80d707460f8418784ff24560db41ae84b30a66347c01081fb0cde021416c93fd1f1219cc151913b198a077424c42d98fc644ec7938f8306f23cfc7bf82d91e5d14ce8ff92750041148e0d981b520cd0d7628392b1023210ac30a8461075e35ac2f883ad01ae0e8c0e08e752262047c29185330b2e0d7435986af190114ce63e8c7f2ad231c2291cc5918aa55a462d435d86ba31d46048c31294a32021aec86306ba30a2283c3ff0bad1416216843107fe23aa281c5d709f213fe1ff8409174a4ac48fd834e89f3175c1ff91170382102423081c307c20d0c27c930d0a462b645178b5316e22c6c5a244f9a3fe016417884df83f63c9a209c1190682104a06bc48b01ad0e161c28ad8877f3aa41568f9c844b00bc41e412d91364352090c4f900264c24112808111da0ff42598cab0cfe06fc18190a104ae137c34c869722924fcc54c845d023a048427f83490f3e04b41df4121929e423c16982951016048227cc0130b22159c02f834106920cb499f808101b20ff425984df08ba22920a1c1430b8d0ff600983fd010213e4259849508024f7c248930907c210349b2850309fe23dc72d846b2669140e1d3808101b219841a782390fba287c4c186a71a36202a27cc3fd00260e9c04084b3037e0c0c248936504ae137c34b914915320f3c8b98e5c87fb004c04084b3065a017c24a83fd09224d94984933f1cb6137e12b933489670ebc00942498d820d342a984b309be172422683b106920e9409a84f90492092c136858b0a06491c15d805a8a070d2409a853f0a8e17242a9850300c214140cf88768a0b1e7447245038d4e1d1227cc3b123d609640d081ab14b512ce26f88ff069a0d241d885010b46223c00f81350a3612ca26fc5a30bce0ec400f85470a7e12ce273824b24e247aa226c54f013d0f8e51481f6873308542788532872328f49808a3886ef0d0c21540eb837a03aa195c5b711350c662488c4122e50bd626f801f074e457a16fc0b122ad0b3694f82cc85b3158c02a42058c1a31346ee41f3892a3c320a8d3bb00b104ce057805880bb0bd46964005993e153c2a085490266054400f81fb00421af402e8303034207cc6598005072207fa002c64d0ae200120f9c05d03f600840a880130d7a0d242a7854902660e8c02c801f0d4a169437183990b5a489c49f85e3092a48dc0978937040a0dda02ec3490a9204cc1d1805902a2007c0fd802105d6195c16c81f30dc60e6402e843505be4e1472041f385d60d0c2a0854902660e8c0a8801f03f6008432c88c71e8a4674248811d1f5905461d3813383f611341758151075e04cc2a0865703e612ca16fc3e3278907ce0df880f233a344c12d855b06922c3449880ff03d904ce35e8151037e113417582df03f6008456c90e50bd60c6400a805904a20d3c0f9909126820cac09982151b7e41d41be8db6826704cc70c432b8426088460b41f38cb64f74916892682a307ec01081510d7a0b7c22682eb03e60ecc02c85d7038607ec010832b101e0d247468679268e10d2195c1fb0d7a0b7c22682eb03e60ecc0e185d721ca007c010834f09f207dc353832b246e122c51444f98992134c7c58409278507ce0fd854f09b2478c0f98ad8896707ec0108150806f00dc018803d1b0d11360fd80210d7a47dc8ff8ee30a9e0eca1c8c6bd23ee007c0bf865f244e4674281824b11810cd61e38d9703fa3662195ce4b195d0c6666c888503e10b7e35e82d923ee004a16cc1fb128a004c02f83492612095c50c42358aa608d2107d27f0631070602c820f0c72070455482d9076225ec50b806d09f2141a16cc20f03822aa457c82df15e6113457c8391041e0b7c579861b0c7207045548f030c921fb43d982d9142d070610786390966) (ReplayFast.packedGroup 6 0x68c0208049069e081c0f8c0030082012402280890f3a0fa20d2c6070bb1068e022813504b20d0c0018041009201149a281a30f6e1cd20d1c049000602220bbc1a310fa20ec7aa4117875e0e9c24a81f104b1017e2a9823880470b0c47740038006008c175800300be0124008812f022e168c20e807e822f000c1268013008a008c02f8049001a045c1628456822f000c022824d05fe004c02f825900460124007800d022e1a8488c822b034a38240bb8455022108ae0d58ce2834b09ec16181ae822f000c011830100be22e4001824d0026011402f812f04b2092c024800d022e175c245837300b1045e001824d0765017e0018049008a00340d2805f0ce2498408b924106020f020f8c58b0221045e02480450006069402f867100460104162862f0c66045c119854d236e0cfa08bc049008a000c0d28023001a045c1268635058a19c411d805f141249049aa93790222145c56c84610bfa02446e584a6834b012402283b1002609641d280a48007000c09ac01302430ec409040038006008c0208049001e13543198299059e146c61e4003808a096411d81a500460104024800f026a3b8c0f893d323fe34f4097822307c2000c11541f1808204d47718023008a096411d81a523fe50d41118086826b011412c823b034a008c0208049001e00340058135248207c4068803723fe021c3ce82239eb20b9403b41f1849206940118011001e20ac9e9910b099a088c9138de6826b096426d824b053207d409a802526f10696011804100920114006822f0472078c1038259248215d419f4023804647fc02481a5128a017a0d2c023025e012402282590bae122c811833e814b250402c40238046069412981f1014a09341584253808a01240d280a5025e0f84020802303e2017c12681fb0e5a364489d8f931b723e5444f8e3c83e302940118553049a08a467f80a5008a012401185530ce2017c0d2824d00ca07c42ba811106860c04723812f080210b40d5892e83e3012405280230aa6017c0228c18834b02941778022814b008c0208045001608bc11c851b03f2452c0528041004608e4022826b287e008c0208239008a09ac052800f0526008c0fd8041009201140d2860d07c207c4020804512a507c689d829d1bca038473041a590fa307c0708405054238d20cfc4fd1131029602080230aaa08e2011c041008a003c0058117004647fc21780a504b208ec149812f03e21af46558303033e01dc129832d12e6125c0d2840714a90cb611d832d02720ce4a82899d01ba2d7219ccb6301ba268a196cb4b16a217fc5a1425380ee38ac16d8b51168617fc55241f1a3fe202c88780771eb21f44a7a950516a102960058023022e0124020842f014a041e4058086814b47fc65592fd04a606847d4813504ea145c4c7921327de04e416d89f080470124052805f0b920124052805f05e218e409780590b1a1b042d8832d008a00a4008800d0016113471381f1081a233c28680232826509c1cc837e814b0114178812f000a120c12c823b0602093416b8041009200440058117101a0d3c052807f104e32c43d1885714ce145c048921300b2041c7dc8faf092d0296097800504760b5c08b9339014a175c28e833900ee2d2424b849913220d444ce449981ba2d8c0d88b5c892f2acc5578a011571120e0228259001a120c93095670cb20bc2241c00b1d1a0114024800d08af455c19f442f903a3b8a168c69f1c620b4201bc6bd1c6250d2011c6270a7a008a015c037209636d40158e3880673f5471c80331d4110ae355918f1096197a214c5a30b42526a1f9c3e101da0fca183c3070e25027e2a9809e80eb20cc43b807501f105462fe8150884f222c043441d8d82223c2e6807d11750f4e357858307a5079608f81390c3a0a34a6481e4882719b438491d085e728bc51e8a2b141e28b4243828d1b860bca151c2a31b350fbe2c58575092d0f4627b881e876f120c8e2437b85ca021a1b3c86f00a50c3e3068c4e810f3fec02c80031be20d2c3639069061e39aca74837b20e615a42c08086861f44d483480031be20de4839827981e616a2043c0031be20d341a59069010e41fc1f794e906f216a4839404f826a09249a3923c8007000c02780670f3a018412b804e8007000c1a4907c80c341a483f912716120f841bc838300c20c3c839404f800641f402782078b920482027c00320fa0d24a748ffb00ce17a2001c529009e000c5738ffa800714a413c804f20fe019c7fd822106ce028c6f6820706ce3fec027907f00063edc294806720d20d3c260837907062c74839907b01324d14388844316510d9e294806704710d1e24d834e809f14a404340038a223fec027907f09d64b1c3e3871f00063d9a027cf671ff6013c27888d901b2004a187d07b07ba20949bd43078c2e19a42f986ad043e4bba103d07d1be23d9c63387190d960d04838873b1ff5021e13c801280c309e40408df10762036409083a7069241fc834803100c239aca7489110ed61b9404393a10daa3f7a030c279069241a41d8812120fe13d40408df1068641c40288307074e03647fd805907060de483d90730cf2457c2c5916b01ea15647ef844300c2072c83c8fb7085e081c55385130eea4dcc39183b7098d09e60408239061e020483e8df10d8e0ec406c8121075e0e9c077907f1ff616dc1108059156a))))) (q (q (q (ReplayFast.packedGroup 6 0x4b443d786f706664b140abcbf3023e0b6c09c81571dd20bbc5ab43298002030c4f6897f065227ca199c2eb187d0ca623f86b70012099c4e54013a03a4612000c001002608d20adc11f162900068ff82ef025e030c00089f3132e00140ad400185d60bbc16b812f0012030c05e8b810002056e09a8ed30b0608d205ec0050179030e0ad831505e6030c4f780051516253409780bd80da239a02ec16905f20b9c03686ad036a186c09d923b206610940c0805d0de614ac29685f3017a03043a8833d0666157c17b431582b62c44a768ca5193a4b1461b415b8db61834097894d1e25030e1d583af162208d464e847d151606cc0f6808702b6325c1d38c850b36030c25687ab0f0e0e541948d6b18222534a5f415b95162c440d981ed02760ed4651930f05d60bcc4a68c1102b64a9418a43b5951604ec5888235193a11f44a683fa87572a2c8c582e505e64c3c6514399817608d21bfc55505de4a821b9c51116690dae74d821b1da10da66268b3b1e250d664b9899d08fe268a134c0b319723b5a11ac23506b20bbc1b14235826a0d648ff8c65045612540e08c5f046a318467889d723b609a43d587ff0ea244245fe87eb184d09a62cc80591ffa476c98380bf0f5614a407988df0e6220042ea8268846b0d648ff8c5f18ca1ac409a80590762154c1d2894913ae314411a87fe86b30da4010835886d30d8c5b2806b00da275c1d7942517fa319411581c11636309a1b1c4b103810d6602c8437025e366a1abc18922be0a3a0c4c1890b2903ae060859701d506264ec818883e72cec1ab846d03e50d5e1d682f285570aac45342f3972a0bcc4cf8357171a2db455a944714710d5e55a8a3906ae047c5af8b9503860bcc4cf81b518ba118458d929b0b1e2d321abc11f172a0bcc4cf81b503b2466c10286ad0bfa55a49b48b8901ae2e12179c2f306ae2ad45ca8b0516be2c6caba8b4d284a07621abcab5172a11fc179c3af17190b3e31285ee85570a4c1678a5c845f0cbc02c41a7816a0bcc1558f7b010202d417982ab0922112c1f0825109b6132c0d380b706b24fb40df922b06ae08bc3d485ed0326105a1abc4d301020ec406c9379211e0d5c1da435989b6132c04083010ae20d64305888a86b30bc416380f486af22fc117880a8557122c15542f3875e1252155c3ab06dd099e0dd920122ca0d8a073c6f501cd098e95492e084af099c12b82ab04c508ae23b911b045508d698887ab0e62166c21e87f100ce075c11a4013838647fc4a68357261a008417583af05e60014491894d00263764815806d0b0600240948a2685e7252c1794357929a47fc1ab8009023e52245108b1515ca17f42c1866d02de19ec56a87f905d21f9c45b894a86af25348ff82d70252049450a8a27144a55740b7848114261fe417487e7141e14bc3234351836a02bc0304339967e0192197d44d08dd0cb63f3832e86372a4411082151b7d0c46445816281130164044420ba59e0eca0dbd053010d03c643e831080af03c402b41a7906a082a039c1a700e500ce0db8032861b100c1b5402f805e23ea01ec03d08310c16271836885f7133418242cf876210a2162d1f509cd0ae60e587c881d303a43db423f917a08fa158c08110850ab625786aa854f06fc2f5417d88e205f214cc1bf0ab509ae1e39168808b01141e2426385420ab474e42579e26416c14f826684a725640578a0e83b328ec55b81b303b22e5c1298b8f075a2e4c5b083d316dd094e55b92cb172d093623d914484771ac415c41d99476047c55b416b8d4e0044378406b94be29f422094f100d60ebc11d83a314fa29e40e08a6f0b2e175c0e18e750d5e016452f883f14e2122c53a915d14a621549608a730eae02843eb921f0a5243e2035c1c100d60f84258406b94f629c40e08a7d047629e44268059075e0e8c4b08e7514de165c06085d708c2122c53a866b02d648e41ac8357049a28bc21991a900d61f6c3e987d70eba1e343ef82fb087e0e540ec8a53065235ac53983b9061909360e191ff261a340211dc23b075a29da11ec6570b9908ee1d88961037a29f40e092e525a21eac3d6875122c6297c4599313054e4742079c349069608ec02c80f321ee1c1411c87b716dd03ce1a580f284770d2c1a4866121ee03ce02c82390f6e03ca115ce491d7903ce3c48a2e80c3160c3d2405584f20d3412b802100c203cc1a58263012e02140fd822b044e08ec3ec9035217e3fa47e7856300aa0d14855423b80b21c3c806422ba10e1f6402c8ffe80c30204010834b00c2004c0fd9009071a1c3a030c08104c6025c1a5802100c2004c9c2822703f60d1427885292aa2214c0ea87170e3243c43658915088901861a5802103f6095c0304223930a2c9c11e8ac8840f13cc79341f1851e02220d1c56f0ae6196206ac0d5054a2c1a008c0450346088c12c80410092003400581f10aea1c9c2c593d7074a1f0400883010d5612ac0ef4011834604bc111840d000600441038177008a003c006829924821e0c18d92bc840f152435e881483e3068c097840d000607c410381771c5a00dc95e42078006012402281a304461e5c04441f18006012402281a304461e5c0018049011201140d1822304b208ec0018041009247fc103834303e1088e00983b107f9068e0018049008a00340d1828f24c623b49d3420784721edc1118e428347) (ReplayFast.packedGroup 6 0x5474519860d0a8a00b46fd8075044a002c098422583f2092c64c4131853604c412b4075837e003c00e801703f2096c06480751931086604088d50cf907460168a6101023e4c70788d528a106de04080a9084d05ce2c181c080a353bc766402d869202042798081069204840168173036e0ec40288f931896086417985b71e990146090802d069202041a08173036e13b406c81d11c1e42ac02888d920510746090802d069202040b983b103a2384c31f8087043219f417941d181020d240908341005a05cc0db81d1010e18fc1728829215d074604083b104320c4417985b715a506de8678e1121a606dc7ca821b055e0c447884173868204841a4808102e6433c70890ad24ca3e520b9c02d069204841a08173010e086404083b101b213b427982f30cfa07448149015044a3d320e8d4070b6e220c46c417381020b5c41881d0805b0acc31c80d901020d240908341058a43dc279878b04ea05cc8148dd91d9a4054016883c82e70364040834902420d0487b84090522100c19282c502e60ad213ac27505660364040834902420d0416290f70a120e9c1d780ed21ba003499a93f321222c4c7e682b5061a123c87442b38c1a0364040834902420d0416283250812100c15981732052376480a84eb00a23764279808f1e9905ce06c8081069204841a090f705220b1402c838902e6383c74290ab01320144279878b0cb905ce06c8081069204841a082c521ee16dc0b98e031b4613cc43d8db882e7020487b80d9069204841a082c50762016414883af0b6e167c2758389074e088416f8e7901320bd43bf817311aa3df216fc2210b6e036439e873a858b433c70890ad0afe3e5215ac05911360df477f8e07126a429a159c0d901020d24090834121ee10241488509075e182c182811c855b01ac08f81c085433d2c10d8dd6853302d406291488523383478690c9219642a449a902684eb03cc87b8509074e04841a483b11ce618a4179827521ba0964907858b21f60cac325427581e639cc1a48629065e0d0420480811111065e18d8e18802b1a1c33c836f032e1bf40d78015003a0ab2129c89b1d21091e5288f46847b160c81542239136433a03ac07503d90866040888a83af1c5c2ae92c283a319840e6c23903b1066e2a98346821b04d412c407583a2009c03a810d027d0656345882e832320dc7b6416d85520a747724155827e105c0004101923e44a40bb40e3825e0da206fcf5f05423e5a054c349069a0d0c06580a902aa194c3268541026a1e741f4825905764f5c21540a986920d341a180cb010e14040aa864d0a82155409a816d0f3a064406f8df91c2244ec917838306f20f847068e07081602a427740df826a06443ce808708d6139491785db065e1c7436f876901c6040426b80df05523bea06fc5db0e3a1b7c27e913b010e014444c93ff01b23bfc00f80a901bd06463ce901520563764793805109ee01c41f0840b0f1105b67a68155026a0d247b98f9500b20e0c1bc8f911f062c5c04c8727108d05560658031010d040685493ff1e19038e85693ff1e21037e1f080710552055477f8393162e026422d403183220d241a68343019614043ce85cd238a04d430583d70c1a17841f08195033636e46818f7d1f2a3dcc7af8f8d0062014427a9373039a040418f80e301be2c043b0876b010a1e3c37083c327124ffc20f842102da3bc415a8003081a0a447c89439087216cc2dc82b2833744ec1b0419589123d320c8c501019606441eb882a8323032c6fd880a830f0a74770417f8a86193432980cb03a2230c229417b824a55020b3ce9b1da63b3c3758ec6824f124431840cb8cae140417f830109a201f4305860d24563a042ef85dd024e0ec404080cb075e0a642ab80f906920e9c58b953d0452094405b82c5079e21b2093c23d0692195c280807d0aae08a40fd83011d0218341f083d7026a049c2b6839f0766118c793805902af192c3f1837922763e0a093c6570a0201f42ab822903f60c04740860d07c204d45fd82df04ea094419f82190359036e0088812807700ec75040bd88f6121c11140a987fe0f72027c43500b100961d8804e801303641298a0f146a0e2c518400186520004004826901860ccc0c38025161604ec65487af0dee0fe45568ca90f561cc43d7874b0d6e002417780a915aa0b6c8a3862300ce02f2012c001001209a41948333030e04bc08f8024817b075c2d740a9a21246e43ff81d70b320a043f8402581861adc004802505ae0bbc25080bd16f10096012800919521ebc3d687b10dee458c37680a90f362de409d81591142213c5c040a9832206540ac80db02f5009600480250ffe442428f8ca90f5e1eb437b916302b23b34070817b02d2055a012c1fb1dd21adc004863905fa166414080bf01521ccc3ed87f122fa00942de81270aba13ac288817f239e059c0b482470a6e1b2c395417f85b63032012c17f050216643f881d7004a483c2a59050830f04bc00480c3161e047c1ca8ee923160b6c5bd8c0f22121ffc0c385990ad604bc5878009023e0e54774918b16f60b6c60791090ffe02fc17e8c9502761ccc0cd816918690cce0978329000200241998b0f023e0e54774918b06fe2dea1cac11f05de02f45bd4333865200040048269018604bc1998ae5162a19b41268234866700241998c3b01861adc0b483988667)) (q (ReplayFast.packedGroup 6 0x82a1c5c00b0a45034e00580d2864f007c193438580162fd2051c00b01450dc6005898e86df002c923436d801647f2106c00b041902ce00580b28123002c04842c180160b021b5c00b07350da60058dc086c7007c48e407b801601ea1afc00b24250d5e005851686ab002c9f74209803e082219fc00b14110cce00f8d5c8657002c4de43298016248a192c01f11c50c7e00f88ce8637002c1af4311803e231a0bac01f02e90c3600f88c0860f002c9a3430580164e0a05cc00b01710bd6005896485bf002c4b642d38016269a166c00b12e50b2600589d0858f002c4e942c58016273a161c00b13a90ad600589cc8567002c4c842b18016257a153c00b13610a8600589748537002c4d24299801626e2148c00b13510a3e00589b284eb002c4ca4263801626aa11fc00b12c508de0058970844b002c5024219801627e210bc00b13ed081e0058a0283e7002c4dd41ed801626720f4c00b12b1076e00589ae83a3002c4ad41cf801626da0dfc00b12d506de0058966835f002c4ae41ad801625ba0d3c00b1345064e00589c68323002c506417b8016261a0b6c00b12f1058e005895682af002c4bb414d801626220a4c00b1309051e00589c4828b002c4da414380162602098c00b12f9049e005898a8243002c4e441198016281a08bc00b13fd0456005899a821f002c4b4410b80160eca084c23300fa351a00fc00b003d041e7fb8f47042e375207ec1db046903e6563816d032103de97a845c81eb04d435f40ef826a4c9a06cc5b1025e07ca067cb0705960abc13540c9826a31041c240c7996a2b12062d4170f621bb413140b7826a3b9a05ac135263d02062bd830680f30d6c34e85350f8a1f1c3b4871f063e1df47a340779e9e376c8178811202d01d632a84090a12223c2fb93c309cd01369bf85e4808b08bc209403181fa0162016c11f01b9009e1fa8f72803324ec89d400d82f61d3a005c01923ee1a64013800d001606fc090802d075e02041d8803101de11ac05b80b50472298417980770d9a041ca81917502160862018c01923ee1a64006800b037e00b404093f3266a452c3e7834f008a08dc169810680330204016800b069e0064174835511160e9c0df83af04660c740e791b523be032408c83cb01b6043c0a2811521bd00661d7802d0242002c01883a7004e0ec4179800d05e20cbc03a860d245601e41f0807d0102036433e82b1009a006400b81d1040e4f943af40798c6a052c2fa84a506ad01d6013800d01c6058c0168079295601d203cc081004e0a64180800d01c6058c17883a7037e00b41d8858b06e20dbc3388571034e03bc163841508a206ba03ac121004e003407183e1005a058c0ab80318102002c0138031075e08e45a740459a824d2a018c1bf010200c407c80c52296009c0068121075e031c5a74031804e06fc1d7808101de11ac02c8031169e222c174810f120900c6035805908d602043c44027801a002c090802d010207ec56c802707c20e9c01882f1057a0b0c03a80f5008a01e403581c100b224a406782a31b5d033e02c811f06d501e640d819707060de47f3867900f2226c73782210d0101e6150889a80eb02040058ad903f6452c016906a8063002c3144027875e08ac00583af010212547f3400d995606fc35e930f22ba002c090802d075e02041a790e515b20034327802701f22104609402780164c3c1d881bf22ba02040168cab069e439456c82f3001a0484077810f02c60f7a006ccab261e002c0df915d010200b41a790e515b2058c1d882f3074e1af4090823f07bd002e0058cab001a11ac98780cb005a0ebc0138059000a00c41978e41138100c6005800d195611ac07780cb037e12fa013c00b1956003400ec46b001f032c56b400d801632ac328930f0d7a06fc8ae802d010203e4153884100f2002c65586bd0ca206fc04080f910820484016833e8017003400583b123ce0ec40058343001e00746b580ef26de1e0c0df802d1256199407b80f5028e22a200ec2f110162632007c3b100160e9c1a1878326f214c400680ef22be003c6b582f1020d003e09781bf024200b41d883eb03da030c11a838d04fe038a006c3b100164de40df8121005a020406c933501f2452c6938873057601647d590091bb23c2c7a6400b810200342a6800a801b032c445400b805a0ebc005800d001e12440548410801f47dc006800b0d2e06fc040800f27e64cd4401845f0102452c090920c801f00b4235898d0062105a006c00b010254740fd800d079a47ec007840122aa095a007c1bf024200b4040953d08d603e444b8003051e06b2006c0812a3a06fc01683af001a54f4235810901f222c40018126801b0ebc248400b8016136c1d38121005a0ebc006801d06e221c424680cf06c5003600584db0c1a47dc34c80812a3a0d0c2a283a7037e003400788f303d2009c0a182cc804f136c090802d075e2184164802710060dc424a891a804f12441b683e5019e08d2007c4db0c1a47dc007829310c1003e30683db07b2003c8a78256801f47dc34b80812a3a06fc1d7814d10060dc401380b7266a125422e400d837e020421881ab0292128a005c1b70c1a47dc34d8699010254741a181fb005a002c9478d6b03d20034007801d032645d45ff89191de10036090802d00ea003405b920d022e1cd203ac1bf010222c4251400b8102) (ReplayFast.packedGroup 6 0xc0c0d0827b015238b2030ca5d04e2229a02ac6bd00aa14ec137803700c2005c3fb825680c30154137851b1d1a152429c4037806e1a9c7464055a3fe00f490a810a807b153c35c81350b9e4f7409a84d90d72173c2ce831f000a036201dc191032600ec11b812703ca0b0a01dc2dd032100be1c18234801f0b6401e803a800f00fc235800f007e00bc0fd846b026a001c2d8820318820eb424d805506360e541a5807b012a117408e807680ab16c410080550c1a0f8434e80790a1e30e202ac135075a16c403f822b092a2b040b3902f00d23d3a01cc0831d35001e003830504a211ac017803f06360e540428039069608cc78e8904807307ec09a825b00c2015401c8e9b1b363adc76881d718cd00e67a68ba30072075438b87c31b023f4a02acfd71da63d4c80f8ba30072518a003c03f005e0c1409a805500c240ac12d8251242a00fc7a680a704a211ac01781fb007e08cc0328fed060e1c3c89d837907c2042c4f59291000e3f4430680992121001e2f8835b0402075438b87c322760f843878383026a0b5c2ae82450486001c042808d01160be40378ecf043a074c82785210c1901be6ec808f00e2054c0a7833080cb11ac01f8201005e07ec1288305017e4e3408983ed09b640948af901122763cc43948f4a80ab00fc1ad846b040200bc0fd825105ae01bc05f8f1d046609e402a806501423cdc7a58cf91e623a6c7a88f471e4206741858729039634c4288837304ca02043b040bf83f60c1409a82d7201e3d4c89d8055124a0fb411940a184f20154123406f807e11ac4824065826a0b5c13c80551ea63cc47a38f4b0aba44aa030c22716f900fe09a8251005e0194030803f05d20bbc0378233025a0bfc235834f063a149490a8845021602fc050860c817f0c14667406f88d600bc18282e90526032c47f406990f60abc8584061817200bc03082ff05d227ec44a4061805e0bbc05c8099012a024c128830705ae01bc02a80610196183408491eb242a04f417f86a101ee02fc050849080c30b5c02a806508d600f401782ef0132024c042805903f6094405381350ea6075438b871b0f861ce417f82e9112a297409b812d00d2018490a8197017f175c0854061817e0e2c03040bf819e0a0456780bf159a05bc55d40cf824e0534067816f02ad01860aa8285019e0bf40308165046e118408f8464819f033c161416582d2083c12f84dc82ab0a0405f806117522fbc0c28a4e817f090426e40698ea600f40e3808503f6029c144945f05fa02fc0b28155071601a20aac46102a9059656e8b2f19122ba2034c20f02d205944818a690d8a01a4a164197827a065c35286a10bde0bec1e48492832f04d405888af0452142a0aac41b01fe0c52037c02f05de04d4037812d8aa62cc2037c0b90132016409a806505fe00bc174809314ba11ac177806f0c1a02840858339066e38a2037cea510b20de43744065805e11ac1288307072a011c17f830105d20bbc44a89fb02aa14a40378065025a0d2c119412da69607e446484c9064e4602037c529072a021418d805903f6096c0588227025a01ba0aac31b00b204d41a48222825b04d40968f9509e2513c38b87c302aa1f8485c4155826a3f92096c1551e6e04b41228f38825b16dc09641558b6e00e4663406f863604d41ae806f0b6e3aec2ae8245025b1cac39b828680df36a47568f051d7e5154633402f803a0d2400e80cb005e2b8403740cf8b061ba2037c30508d6007406591bd01960574005401d993601bc24d801d004211ac1828307026a0bfc180807522aa1fdc1499117057e0e141ce401d805e00740109341068e0bcc2358305026a4f4c42e406f805e00840379341069d01be037802f026a01ec1d6846b060a04d417f812d070901ee1ca809501260c6c0aa849111460e82037c021069d0076010801d00f60d3c0678f4d003a11ac03d802f00420944182830700de060c4118525163a4394a058ad716520d1c1ff8a65088e082c1c984b71d8101be09a8ba315ae40242f881971b363ac40378ed0832f44ec1f0894b1bb21d0c7d54155872a025418d8319021501ee1ca809506360074017813500f60eb418c407b872a0254049831b005e055403d88a3092105561ca802f008e062c00e80cf08d60c1409a84b7112a04b603a82bf0525033e7a6830708d6008406780cb09e500be010846b060e00bc0aa812c82f331146ef40cf8596086c067415589e6224406581791d19033e06790ff0d52014a096c02f08d604b48138135093e059c1978d0e825b00bc2358251026a0c6c1ca8047012a0fcc096832f03822d940aa840308b22da423485d716d505568158f4d1d9a3f4c816855d007219dc2c4412da04e00be2358155138205540108251026a032c7f3802f00fb12941a382f2805f11ac01080cb1fce0164183813506360e54096809300fa00bc12e8da505e621ec24d8e04805f13c409a802f0e321b2c86585b7258e1cec179930b0a1a47ac24d81f51f8501f67cd8f3b1b7613ac2db872105e63cac10191eb00fa07d20aac059004204d419782210196065c1c1837d0a4e0c6c0aa889a8443016419780210bae08ac235841b082a45541a48ade82ab088410a8db680eb0d9c179401f803e01d2005c00b02a90e5600592d4817b002c05e4269801609a21acc00b06b1000600580008673002c19c420b8016))) (q (q (ReplayFast.packedGroup 6 0x4d40178341075a01a402d86c1093a01148b98491023a16c4012402f806a016c0048031026a00bc3cb403580d6016402d8009026a16c401a8dd9203239547a6902b121613dc03687cc806b00d47a6405b874a162c004810c808f11f40734009801200de01880208013001c0044025810a4322004c203006200240128009068d00be24e801c801300c40238009003a168c6ac80b8801300c41838395012e024c8f5834900121b040644009805e0d240348395012a0c6c0798317006204d42d881d901461c1407b90f70f120e94004402f8062017c0178047267a03b401b402f83de017c09a840b005e016c0c48b170d8201bc624810080b700c402d402f9fee40047748ffd07e200ba02fc031003a0924018801d0b46356404380b901ea20c42368047026a125403e403180c216c402f83ad092a08ac24d8083040600c42a981fb00e2102c7fe90171d9e183443d83be80bf01fc02f83e10696137a042d0a91c1a20447c8407f80fe39cc041c00700c102066ec8f4d1022405203fc19b00c301842a9849c80c304d403f902b0102018403f81fb0b6240641c0890b1e99020603f8e5480c301842a983a500de395c07d407f80c2154c6b0855080c30d2c01881fb026a16c41a2805f202a143c8048fdd128d017e2a882ef016d00c602f807f05da00c410183a50aa604d412c858b04a60164040403180c200c404f80ef0aa60d2c9ee84c50a12119a03fc55300e201fa040c1fb15d5017e02f8553016a020409a834b195a01c481a900d11360e1c13c8e588103016403fc553205101ee0f98b1b024100f6356852f007a1a443468df30c8500f635685bf0faa1f4c3f387df007901e690b94790d22201203bc0051d9901d61a18ad880e70f8418740558d2e0152038c1351661015e04e805680df04d43a34069826a3102030c13509b10176155848480ab1a84168404d84b20184026404584b2557c2e7403f810e03c406f40378e0a1edc0ec40318d7204d42a783330b9d00b656c9009205207247d5401f860a4f4a00ec01d006e09f4002801f159e2b342fe86ad05c6284455e806d037205bc0c080c71575007e00e803704fa001400f8a4d176e0b84016813902762e9c65a8bdc803f00dc00e827d05c6007c5278bb9030a00b45d4813b196a2f7a00fc01f0062007201ec685233100c635685fd05c609f42d880050d9200c43ac87ed0ffa507485e86470676065443486150c32185c29687b5090e11cc3ff803d163a01149738be0807b2ebc46582b905ed00c613e87070df61a540188a40806f0074002803d007e073c1718037053100fe01f8237007a00fc002801f03220b0c1d6811901a61ad4133403f803a00f400f8005007e06b4170811f00aa086467383ad044901560d681b3023e0b1c022820d259232d40a3403f803a00f417185fd0d5a00fc02a811f03664da415a8413090e016202ac5fd003a0b8c35682b1036e186ca38866d05fa1d4410f826105ed00fe01f82b102de32d40d7403f807a001401f80458aee47fa01fc1b3023e55d416280d3082500f600f8005029a058c093803d02920daca9c403d8542049c002814d02da05bc0ab866d02c60bf41d481310b3600f465a8142807b1ab430d832d02e1007e00e8357003e00f4150827f02f500f6002833f0d5a17f4171803704fe0b24336816905be55d4ab4811f0366057c103811726d2030c06b8216806f0b4c336816903a21ab42fe95752ad2047c0d9815f051e0a9c9b487ff01ae076a00fc005067e1ab4141827d0dfe06d44688bb5107e030c52595752ad201748208be301ae2f6a00ec01d003e00745078037075a2aca01bc00503b20b940a88ab8803b00140ec803723fe007401e85fd007e1ab451b910f05ca047c9b49351170500fe00281d92aea113a01ec00503b228f40d38efd16c606140168b5102764d445c34037800a0bc416b8037147a069c5b1811f01ba04ec65a8b86806f007416b800503b217f43568037145a55d4ab4811f26d22d745ad820501ae2d6201bc00503b21ab42fe801d006e047c0f4822f0266208201bc00503b2011400ec1b3036a07a2002c03d003a001401b803f23fe0d5c1aa92c5012100fe01e801d000a0d7c175837102720b5c01b8357012200b458d84610bae0d6201bc03d003a001400fc2f315460a04166401d803e015401e82eb003a032c01b86a10b4e00fc00592bd059e0c9201fc069006e16b42d38055003a0bfc28a82eb07c602c41ba801f026a016401f82ba80d300dc2d3801d064a007c02a82eb052e032c01e83cd05f60f54000812f01fe475c09a8059007e138201bc055003a0bfc32880cb05d61af400f803d0cb23ae4034806f2556441428d8037101e0f8c005872500e501be02a82eb003a196417f85410a920c441f1827704a2007c09a80a480d3439428c8857207e082452a401d80aa008400f82eb026a0d3c87280b122ae016400e82ba803f01541758349007a00141798055026a01a4038806f255616b40328059065e01d400f856080e300f4002806905e61af402a81350386001c12c806110b901be01e810a80d31af409790f70d4e1d342d58c33239a175c955810a80ab01a402a86bd06060684a0f9051209901a6037802100d201541a790510a121af4a0f86631a2e092c186406f80aa463a034c0550cc101961498295002e4ea202ac0550d7a) (ReplayFast.packedGroup 6 0x4c02284a106fe2eba023c04717dd01860238a4f00c2011c35a81bd00260114a0b87af06f60ba442d8ba880c30a64023c0470522011c0e7808b0b06348c1504047808e2b34030807f00da1ebc3d687e70fbe01bc2db8075142201e62fe81eb014501d603687b10fae12a403a406f8bfa01ba03ac0bd038101be50882e50ec901b6a0b8a1080c301fc00ac1350029011e02392c5176e55d40354047837a08ec3d687df008e0184a238a4c80c3160c23f9194808f0234aba8098802707ec00e8079002600240238061011e2fa40378c15159d011e0fd806f008e02642c1813503f60074815404783f60074009813500f201b411e8009003a0204358804700fd004e03c807503f600740468a4d00da06e403d8be717de1abc048858300260e8c5e5407b83f601bc0fd807500f20234526806d003a3054566407980ea07ec0e78009051e01ec0378075039e07ec14c8009051e022c00e88d70d1a093203ac1fb00de01d404981fb003a04d48158583011d01d604f809500ea07ec03c8a49051e0b9c49e8bd9259e47bc0434079812a02ac03d852f03f6007403c40ab80f6027c04a86b30a5e009417388c522220a6c96781da813f0254297807503f6007404f807b01560f9c0f38262815700940758a44813f292414788ad1791025603a81fb003a022c04c8081037a0b9c062409183f601ba03ac63903f60254171809f0bfa02ac045809903720604048808705e201d46b540ab83f601bc09a809f003a08f204fca4f00c20a64456809d87462f3204ac6b30d5a0182049c08b00da0262047c29900da293a03dc1bd03760092037c06f177e07045e292c5175501e6171807880df01140048bc300d601bc14888ad07462eea022cb410192007459b8583008901de1a68077064a023c049807a80ef1554002813520560d2404a8077123e181c2f085e3017222748c58ec4812b11ac049c13504b21554002816b025e06940bb408f864a11ac03dc555000a04d4815834900ee247c03586530c9a15c405c81d30626041c1548a5080ef1554002878880eb2c7403a4047837a011a039c12900e5009611b809f00d601dc0df816301660094911810e80ef08dc035809f004a043c0b19235074608fa012c077037e08dc01281c300121b0c0d6830305d20ac40b781ae804b08dc03b81bf00f607a400e809f001206b4171944d004901de03b823680f708dc04f806b0b0601dc0df86af02c601ec06b83a305ea08fc2cb82b1090200243f987fb035a1d4419e87d70c3a16ec9898615035e14bc145814b05aa078c0f4407b80d601dc0df807b09160ac417a81b7026a027c2c186af09021fe43f987e7001206b430d85fb067a19042da902a80f701dc2eb81be80ef058c96282b0807b032435981b50bfa00f4057835110ce2d6a01ec2ad1a0d00b6004860d01c500a6064823d16a500962fe803c802b05cc815400b87c2002a004c1c30d860c0c004812f0012005407e82ef00ed00260e1835318ba1b0c177801505d60b5c00483490812487c3d183e315b213a2004c1c306a6317436182ef002a0704035846107c20014175813505ae18e4004836d0802103435387a303ee00b43288377205605ac50e802909d2046c012806d00f500b690f8a6680130bbc01082ef000a0bac31c802d019640c4004402d869e43940164015800e0bbc002804305de175c1d18005026a070c361808f0126005487d4093891604ba047c2ef0bae0e8c17581c30d86023c00a8443089219e4245800914361c0c9e180aa811f0bbc002813521f500ae09a82ba805300a401582b7001d021603e808712323a9a03ec24f010d0196047808500fa01949628094811f0b6c034c08f00d2024c962809c819f4b1450840a794163bd2051c2e521e5017e0d180a68017031c78980730146017a004c009001502f600480bc8003002400040c38012030a064c00905e5031e004894c817f002452c40b980120e4205bc0090ce102d60048c0a8163002416040ab801215b2053c00926f1029600494388147002409140a18012471204fc00905bd02760048a6881330024525409780122a7204ac0091839024e0048a96812300245ed408f8012288a046c00917d5022e0048144810b00245fb408380122ed2040c00917c901fe0048aca80fb002456e407180122cb2037c009178101a60048a9e80cb0024612406180122fb202fc0091979000e235812f081e017c09a8407081a07c409a8111072e04d4088800324b204ac082877e80bf103420780610df2496402f813524860442030c0cb081e0d3a02fc13503e1010e022804300be01940308381203240b431083411212408480a85d300de01a47a6406f86963762034c1c70a1e13ac633881126ba1c5a030c05f0692018472a404380be0d240308e5500be062c014804306920194275838106823d342798dd90102406480a81c7164615f431083090a1e15fc38b8713204202ac1de4061a6820182032c3492051017e1a49029068240547a6857900be0d2c18d8179014e409c2bf882910221f2c1be81b908ea49ea02fc05f1ca90186003834b0cc21c143db81cc80bf0e24813405b823e05f2022c135205500de00483b6804b2c1c2e08321004a1d9c2618604806b0af40324031801201ac54d8583152d00be004810a804b13d488f87ee801300dc02d8009026a00d415d83490012)) (q (ReplayFast.packedGroup 6 0x24a410d82a28037005c00c805304263672007c01b03f6003c00c8239026a11ac1a48087053a00f400b8e630e5e416201ec01706c1006e01e800f800e04d402d801b0006003c0fd80170032018402e8045071e199c0708049033e0d0c8564049802e0fda022c05b0036000c030801700b201141c380cc808b005c23c401b80b6001c0078063026a005c02280cb11fa1ba478982a50036388a022c00f026a07ec00b88cd00921cbc0224063802e014c06585d080b7001c09a800f0692016c0018063002e18da031c05b00061d340078349002e18441a4802b00c60a9427d8e9280c700ac00b801b1ccd017600b86128057005c015405b801e0d2400b94528093005c6d54045802e1b4a007c135008a003c001800709e214a40fd80170032412c02e877d069e1c6c18e873904b6517c14285b7071e0384333400f83f60064022800f0a5213c409a801700b60d3c18e825b10ba517a022c0190a522a0c1198045000e0bfc02488db0bda04d412c80db24b20632030c0170281011618081fb008a001c284852900323584119813500b612e473e405d802e40ac0e2872f1e65016e00b8900808b04d400380191b0a1df438d876d002e23f437480531e2616dc1528e2303ba0f442fe84bc807b005c47c8187010d00d600b801902c1005e02280170692006401e8035008b005c1a4801904722a0c119830105fe09ca01ec7b7002900d600b8349004b00d401240338032007e3db82390029005e0b5801f0066005c065933b057a009200fc033002e032c2f18019279a08ca00bc033003e005a01bc50100ee028200bc019006604d401b801527a609640ff87b71272005c99d80d10a0214e405040378066178c09a8019047247ec031817f04b100ce019800700f900ce03e8135006600dc0fd8045042600d401e404583f600648bd82cb006a09aa01ec019059607f46e78334806f017489d403380fa04d43a980332022011402d803d0452001401b405b80323644403404580fa04d480880450226105c09f875f018501160199011042600641198014807b3efc1578eb4806700646d082af1c0100b6108808680330d2c00c402b8aca40da00dc1dd00b100660f0802b0032006c015802d000611e2016c02b03c2006400d8360805700ac00381350056006c47f80cb14c200b40f0803303aa1c64365804522760f8401e80050c1900f60f08135003600ac01688ff019600cc53081d50e321b2c022913b07c2089c01e86390c1900f60f0870f006604d453081d50e321b2c1a2803c808b29840f08cc5119a16dc064930b044e3eca015c01b026a0784043802b01f2016c14e82a9245e1cbc37382791c45006e351813503c2006c89d83e1008a001c02e8b7f0c19017665f872f14d901160f0801b069a176c38c86cb22760f8404380850552183431c804509763c3a022c2a9069a04d4028401b8036001c022401b805a0784022801b002a0ba499d401b826a0d3400d404589ca021a016c1e1201200b4387402b826a40ac0f08087008a0aa4397870f1c4209e40e9401b83c202dc8aa8417027e030c02e801b0056077c113803480bb029c2db8ef7055e434a02dc3bb010d011604382a91d8d00f6429919728a100b609a838d04f23f72014c9bf0219009656c8015805a0094014803d002a01140ec80c90d5e0da43d787ad0fce1f7c0e080c9065e160c03c40458d7a0bac31580770cc500560228005019200f40148014808b00a43e8402d805200b4559403d957200a60148b6302d200b40d380c917221adc05d8b70805300b409a803d00b22dac9628028807b03240168025007a0d44a238b5c807b03242c181ed24120aca016c025001207642eb802d091604d41d1804500ba02c401e8b711716016c5bb405d801207642eb802d091604d41d1804508c2032402e81a716e22e2c5bb80af01ca10ea02ec00903b2175c016848b026a0e8c022805d00b240aa02ec0c900c2019c02e889280cf032408a835116b50186064827506a22d5202ec66b0d66165c0d48c1b105a1e8431d819904a9011606486b303822ae45588aab0b0619ac2cb84cf008a306a012ca3d004a03245078a2d06a201aa023c03b029a055c0b7816c806301ac009804700d2009409a8281205600c42c180ad144d011e00980090d86070c0358135004a011c8ff82e9000e02fc140902b00ba160cab08e4c808f01ac0128013019228f45fc8a0e808b224c31d8d750459004e033806100260114527806f008e293452491ff05d201b2037c009019e2922036c16f147d0186033806d00c201bc5f78be9053206e40098045159e47fc0b482e917520a341b280c1013901be0048be880c301bc023c061008d01be00980450aaa0bbc0369051010e0b6c5d4406d80ce01b4037866d04d201d4564824d038101d6033806d00de4b141478351177d01be04092c500fd01b6033806f00120234356806c80df019c004806f039e2b341a88bc280df1abc033806d802601148ff82d705d217f40b7829b157606e408f9569107e4da45d087ff01ae2e7a033cabd05a606d40338bb700c22ecc5dc80830d66004c0228a4123fe0b94174811f0bfa55a45cc936917621cfc5d780d70ffd019e5dc8009157a2ecc009804505de0b4c04181bd0d5e11fc47087af0f5a1bdc8b18a4125a6047c0c7806d05b62e64a1a816b02b206c4033878880db) (q (ReplayFast.packedGroup 5 0xbfc001813500120ba4026800b12a20032004c0cb0692003c061800901c60a0c19480368013002401940038002032c1a484170002032c0ae40018002000c35e9051003219848c78013261a04bc03681a100cd004e0108012800700040978017081a000c00991ff008204ac08191c30d4e021c09a8035003601541b1802d00be02d200dc05f0149005e0018001002601048f0803e8007000409a8013025e00740b5925900360f8437c82ff01b600bc01081fb0df2000c00380570576005c01a805b08f2017c443401d8696004a00dc1350002175c1b7848b06960e8c12c93d50576022200cd0510d7a000c1778c33002a1a9c66c8ad88027007c009823305d2000409a92590d4e0bfc06d846b004600a2009c4f30029000600080130036008400c86bd20a2463c03640198002004c010801b010e07ec01382e5026a00d402f8019006d006e0008013010a021c09a91ff0042018499d919101f2019402885b7053e0122009c0010472005400086288017011c19580730075000609a801300020074177860d00160144018802b0b6e006a005c00b0185007600080050026183400a802101d20bc2000c00100260bbc006c0330c1a0026018902c8003004c019801d0012000400680c7065204a40928a272572285200ec05d00662cec3ca852f018d004e0038135003a0c0417f825907c2004c0fd80390df2077c0124039826a007417f82590602004c0fd83e1069e4d14012c2bb00b20ab401c4013802a008456c804b069e477c8728a8f0306004c01e81750d56394c33a401d800e0c8c09a82ff0602010c01280530812175c00e930d008a182a00ec015000a007456c860b00d2223a012c30105fe0134174802480a7014c1a5806e805f018c017406fa8061ba4a168ca70f260d0442f404380860ab401940458672223a018c7950bfa5574300815a8053011412c402784b600c2011c25b0051007612d801c801f003c01340138046004a036c25b0461015e12d805680d7003c36640699102004a033c7630025018e955801280c34424009405f801e501a02ec00f1ea1016e0078f288093003c7b0404584da004a01ec26f002500de0078ea6806b003c7a64033801e3a6a016c00f1f2100ae0078fa28037003c7d04019812e047c03840179f26003e09a800f002a00ac00d800f002e006401681ff006e05da015c0330037003c00a802b00b2005c00c8213042a006c001846b0c3e199c6c58349070e2dca015c03d001e005c00c801b000611ac08d803504b2086c015805f0b0e0bfc04d826d01b500f60078014806b005c00c80d48037006c065803d0426085401a403d8036032c00b801900c6) (ReplayFast.packedGroup 2 0x20d3400080a9000a05ac001803e800b000c000834904ae45540358e7a800700041a680010006155400280348007000c097800308d6001c0008349006a08a409a825908460162003c2ff0006004400080cb069204d401a80db002a04ac0d586d9000e09641f7804e8007001c00080cb0602)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31268 : (runProg 6 (evenMask 217) (s31268,get4 s31268 0) p31268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h44 h76 h82 h86 h88 h90 h94 h96 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u78 := (R u96 (R u94 (R u86 Z1540 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31268 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R Z7510 u88 88),(R u1 Z3 1)⟩,⟨Z973,(R Z4897 u126 126),Z973,Z973⟩,⟨Z2169,(R Z5620 u102 102),Z2169,Z2169⟩,⟨(R u26 Z2981 26),Z6847,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4156 u78 78) u102 102),(R (R Z7681 u44 44) u108 108),(R u100 Z186 100)⟩,⟨Z1192,(R Z5032 u76 76),Z1192,Z1192⟩,⟨Z2365,(R (R Z5816 u102 102) u126 126),Z2365,Z2365⟩,⟨(R Z3202 u30 30),Z7015,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4502 u93 93),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 (R u94 Z1645 94) 96),(R Z5166 u78 78),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u113 Z2569 113),(R Z6212 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,Z7148,Z3452,Z3452⟩⟩,⟨⟨(R Z695 u30 30),(R Z4762 u78 78),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1934,(R Z5297 u126 126),Z1934,Z1934⟩,⟨Z2765,Z6700,Z2765,Z2765⟩,⟨Z3670,(R Z7264 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4002 u93 93),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u65 Z30 65)⟩,⟨Z989,(R (R Z4917 u76 76) u78 78),Z989,Z989⟩,⟨Z2204,(R Z5649 u126 126),Z2204,Z2204⟩,⟨(R u63 Z3036 63),(R Z6887 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4188 u78 78) u126 126),Z7766,(R u65 Z238 65)⟩,⟨(R u26 Z1292 26),(R (R Z5056 u76 76) u126 126),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5849 u126 126),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7043 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z472,Z4634,Z472,Z472⟩,⟨Z1737,(R Z5184 u78 78),Z1737,Z1737⟩,⟨(R u113 Z2634 113),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,(R (R Z7174 u82 82) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z744 79),Z4782,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2029,Z5438,Z2029,Z2029⟩,⟨(R u127 Z2840 127),Z6738,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3735,(R Z7291 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4056 u76 76),(R (R Z7592 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R Z1044 u22 22),(R (R Z4954 u76 76) u93 93),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2319,(R Z5699 u93 93),Z2319,Z2319⟩,⟨(R Z3092 u44 44),(R Z6914 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),Z4318,Z7817,(R u15 Z309 15)⟩,⟨Z1371,(R Z5094 u78 78),Z1371,Z1371⟩,⟨(R u49 Z2514 49),Z5959,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7081,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4712,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5221 u126 126),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u100 Z2681 100),(R (R Z6552 u44 44) u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3564,(R Z7201 u82 82),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z793 79),Z4834,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2105,(R Z5478 u102 102),Z2105,Z2105⟩,⟨Z2886,(R Z6763 u82 82),Z2886,Z2886⟩,⟨Z3793,(R (R Z7365 u44 44) u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4106 u76 76),Z7630,(R u65 Z128 65)⟩,⟨Z1133,(R (R Z4994 u76 76) u93 93),Z1133,Z1133⟩,⟨Z2348,(R Z5799 u102 102),Z2348,Z2348⟩,⟨(R Z3121 u108 108),Z6961,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z365,Z4444,Z365,Z365⟩,⟨(R u26 Z1408 26),(R (R Z5126 u78 78) u126 126),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2537 113),Z6028,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,(R (R Z7102 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4742 u76 76) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1894,(R Z5256 u93 93),Z1894,Z1894⟩,⟨(R u49 Z2717 49),(R (R Z6656 u44 44) u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3632,(R Z7224 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z941,(R Z4874 u102 102),Z941,Z941⟩,⟨Z2136,Z5499,Z2136,Z2136⟩,⟨(R u113 Z2946 113),(R Z6805 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3854,(R (R Z7448 u44 44) u108 108),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R (R (R Z7526 u44 44) u88 88) u108 108),(R u1 Z18 1)⟩,⟨Z977,Z4901,Z977,Z977⟩,⟨Z2179,(R (R Z5624 u102 102) u126 126),Z2179,Z2179⟩,⟨Z3005,Z6861,Z3005,Z3005⟩⟩,⟨⟨(R u1 Z201 1),(R Z4168 u78 78),(R (R Z7736 u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5038 u76 76),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2369,Z5824,Z2369,Z2369⟩,⟨(R u63 Z3235 63),(R (R Z7030 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4508 u93 93),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5171 u78 78) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6232 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,(R (R Z7158 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z727 15),(R Z4766 u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1944,Z5304,Z1944,Z1944⟩,⟨(R Z2778 u22 22),(R Z6717 u88 88),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3682,(R Z7270 u82 82),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z35,Z4024,(R (R (R Z7558 u44 44) u88 88) u108 108),Z35⟩,⟨Z1005,(R Z4922 u76 76),Z1005,Z1005⟩,⟨Z2235,(R (R Z5675 u93 93) u102 102),Z2235,Z2235⟩,⟨(R u127 Z3050 127),(R (R Z6896 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z249,(R Z4208 u93 93),(R (R Z7787 u44 44) u108 108),Z249⟩,⟨(R u26 Z1302 26),(R (R Z5064 u78 78) u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2454,Z5858,Z2454,Z2454⟩,⟨(R u127 Z3260 127),(R Z7049 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4644,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1765,(R Z5188 u78 78),Z1765,Z1765⟩,⟨Z2647,(R Z6400 u88 88),Z2647,Z2647⟩,⟨Z3517,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z750 79),(R Z4804 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2064 104),(R Z5442 u126 126),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2849 127),Z6746,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3756,(R Z7310 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4074 u76 76) u93 93),(R (R Z7600 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u86 Z1052 86),(R Z4962 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2329,(R (R Z5704 u93 93) u126 126),Z2329,Z2329⟩,⟨(R Z3096 u44 44),Z6929,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z334 79),Z4346,(R (R Z7843 u44 44) u108 108),(R u79 Z334 79)⟩,⟨Z1381,(R Z5098 u78 78),Z1381,Z1381⟩,⟨(R u113 Z2525 113),(R Z5975 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3319,(R Z7086 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z556 79),(R Z4720 u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5241,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u100 Z2687 100),(R (R Z6583 u44 44) u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3574,(R (R Z7206 u82 82) u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4840 u93 93) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2112,Z5484,Z2112,Z2112⟩,⟨(R u104 Z2897 104),Z6775,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3810,(R (R Z7389 u44 44) u108 108),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4117 u76 76) u126 126),(R (R Z7647 u44 44) u108 108),Z146⟩,⟨Z1154,(R (R Z4999 u76 76) u93 93),Z1154,Z1154⟩,⟨Z2352,(R Z5803 u102 102),Z2352,Z2352⟩,⟨(R u63 Z3125 63),Z6969,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z377 u40 40),Z4458,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u96 Z1425 96),(R (R Z5135 u78 78) u93 93),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2541,(R Z6115 u88 88),Z2541,Z2541⟩,⟨Z3393,(R (R Z7113 u44 44) u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z621 15),(R Z4746 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1912,(R Z5280 u102 102),Z1912,Z1912⟩,⟨(R u113 Z2732 113),Z6667,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3639,(R Z7234 u82 82),Z3639,Z3639⟩⟩,⟨⟨Z951,Z4879,Z951,Z951⟩,⟨Z2144,(R Z5505 u126 126),Z2144,Z2144⟩,⟨(R u113 Z2955 113),Z6815,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3861,Z7486,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3927 u93 93),(R Z7530 u88 88),(R u65 Z22 65)⟩,⟨Z981,(R (R Z4906 u76 76) u78 78),Z981,Z981⟩,⟨(R Z2183 u108 108),Z5635,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3016 u90 90) u126 126),(R (R Z6876 u44 44) u108 108),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4175 u78 78),Z7747,(R u1 Z213 1)⟩,⟨Z1277,(R Z5043 u76 76),Z1277,Z1277⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z5833,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3241 63),Z7034,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4600 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5175 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),Z6311,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,(R (R Z7165 u44 44) u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z732 15),(R Z4772 u93 93),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1990,(R Z5309 u126 126),Z1990,Z1990⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R Z6726 u44 44) u108 108),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3699,(R (R (R Z7283 u44 44) u82 82) u108 108),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4036,(R Z7562 u88 88),(R u1 Z39 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4929 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2240 u108 108),(R (R (R Z5679 u93 93) u102 102) u126 126),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6901 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z270 u22 22),Z4232,Z7793,(R Z270 u22 22)⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z5068 u78 78),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R Z2478 u40 40),Z5864,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3267 63),(R Z7054 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4672 u126 126),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1787 u36 36),(R (R Z5192 u78 78) u126 126),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2668 u36 36),(R (R Z6432 u44 44) u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3536,(R (R Z7188 u82 82) u88 88),Z3536,Z3536⟩⟩,⟨⟨Z758,Z4808,Z758,Z758⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5449 u93 93),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2859,(R Z6751 u82 82),Z2859,Z2859⟩,⟨Z3761,(R Z7319 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4088 u76 76) u102 102),(R (R Z7618 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R Z4979 u76 76) u93 93),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2339,(R Z5789 u102 102),Z2339,Z2339⟩,⟨Z3106,(R Z6949 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z343 79),Z4357,(R (R Z7847 u44 44) u108 108),(R u79 Z343 79)⟩,⟨(R Z1390 u95 95),(R (R Z5118 u78 78) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2529 113),Z5995,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R Z7092 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z573,(R Z4728 u126 126),Z573,Z573⟩,⟨Z1871,(R Z5246 u126 126),Z1871,Z1871⟩,⟨Z2691,Z6608,Z2691,Z2691⟩,⟨Z3589,(R (R Z7212 u82 82) u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4846 u93 93),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2121,Z5490,Z2121,Z2121⟩,⟨Z2912,(R Z6793 u88 88),Z2912,Z2912⟩,⟨Z3826,(R Z7403 u88 88),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4124 u78 78),(R (R Z7655 u44 44) u108 108),(R Z165 u36 36)⟩,⟨Z1171,(R (R Z5022 u76 76) u102 102),Z1171,Z1171⟩,⟨Z2357,(R Z5808 u102 102),Z2357,Z2357⟩,⟨(R u127 Z3162 127),(R (R Z6996 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4480 u93 93) u102 102),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5158 u78 78) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2545 49),(R (R Z6152 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3399,(R (R Z7132 u44 44) u108 108),Z3399,Z3399⟩⟩,⟨⟨Z643,(R (R Z4750 u76 76) u126 126),Z643,Z643⟩,⟨(R Z1920 u102 102),(R (R Z5284 u102 102) u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2743 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3645,(R Z7249 u82 82),Z3645,Z3645⟩⟩,⟨⟨Z964,Z4887,Z964,Z964⟩,⟨Z2154,(R (R Z5589 u93 93) u102 102),Z2154,Z2154⟩,⟨Z2965,(R (R Z6824 u44 44) u108 108),Z2965,Z2965⟩,⟨Z3868,(R Z7498 u88 88),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3978 u78 78),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u65 Z26 65)⟩,⟨Z985,(R (R Z4913 u76 76) u78 78),Z985,Z985⟩,⟨Z2187,Z5643,Z2187,Z2187⟩,⟨(R u63 Z3023 63),Z6881,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4181 u78 78),(R (R Z7761 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R (R Z1286 u90 90) u93 93),(R Z5052 u76 76),(R (R Z1286 u90 90) u93 93),(R (R Z1286 u90 90) u93 93)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5843,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7038 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4612 u102 102),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R Z1733 u36 36),(R Z5179 u78 78),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2623 113),(R Z6364 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3489,Z7169,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z738 15),Z4778,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 Z2006 104),(R Z5431 u93 93),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2815 63),Z6732,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3710,(R Z7287 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4046 u126 126),(R Z7566 u88 88),(R u1 Z43 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4934 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2301,(R Z5691 u93 93),Z2301,Z2301⟩,⟨Z3071,(R Z6907 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4244,(R (R Z7810 u44 44) u108 108),(R (R Z295 u78 78) u102 102)⟩,⟨Z1364,(R (R Z5072 u78 78) u126 126),Z1364,Z1364⟩,⟨(R Z2503 u108 108),(R Z5870 u126 126),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3295 127),Z7069,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4688,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u100 Z1799 100),Z5215,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2672 u36 36),Z6539,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3547,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z763 15),(R Z4812 u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2095,(R (R Z5453 u93 93) u126 126),Z2095,Z2095⟩,⟨Z2874,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2874,Z2874⟩,⟨Z3765,Z7340,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4095 u76 76),(R (R Z7625 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4988 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2343,(R Z5794 u102 102),Z2343,Z2343⟩,⟨Z3115,(R Z6956 u88 88),Z3115,Z3115⟩⟩,⟨⟨Z353,(R Z4366 u126 126),Z7852,Z353⟩,⟨(R u26 Z1396 26),(R Z5122 u78 78),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2533 113),(R (R Z6012 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3351,Z7097,Z3351,Z3351⟩⟩,⟨⟨(R Z587 u44 44),(R Z4734 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1886,(R Z5252 u93 93),Z1886,Z1886⟩,⟨Z2700,Z6616,Z2700,Z2700⟩,⟨Z3595,(R Z7217 u82 82),Z3595,Z3595⟩⟩,⟨⟨Z922,(R Z4870 u102 102),Z922,Z922⟩,⟨Z2131,Z5495,Z2131,Z2131⟩,⟨(R u49 Z2929 49),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3830,(R (R Z7418 u44 44) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4140 u78 78),(R (R Z7673 u44 44) u108 108),(R u100 Z177 100)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5026 u76 76) u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2361,(R Z5812 u102 102),Z2361,Z2361⟩,⟨Z3198,(R (R Z7004 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R Z400 u88 88),(R Z4492 u93 93),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5162 u78 78) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R (R Z6177 u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3436,Z7136,Z3436,Z3436⟩⟩,⟨⟨Z689,(R (R Z4756 u78 78) u93 93),Z689,Z689⟩,⟨Z1930,Z5292,Z1930,Z1930⟩,⟨Z2753,(R (R Z6684 u44 44) u108 108),Z2753,Z2753⟩,⟨Z3661,(R Z7255 u82 82),Z3661,Z3661⟩⟩,⟨⟨Z969,Z4892,Z969,Z969⟩,⟨(R Z2159 u44 44),(R Z5596 u93 93),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2976,(R (R Z6843 u44 44) u108 108),Z2976,Z2976⟩,⟨Z3876,(R Z7504 u88 88),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R Z7511 u88 88),(R u1 Z4 1)⟩,⟨Z974,Z4898,Z974,Z974⟩,⟨Z2170,(R Z5621 u102 102),Z2170,Z2170⟩,⟨(R u26 Z2984 26),(R (R Z6851 u44 44) u108 108),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4158 u78 78),Z7683,(R Z188 u76 76)⟩,⟨Z1201,(R Z5033 u76 76),Z1201,Z1201⟩,⟨Z2366,Z5819,Z2366,Z2366⟩,⟨(R Z3203 u30 30),(R (R Z7027 u44 44) u108 108),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4503 u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5168 u78 78),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2570 113),(R (R (R Z6213 u44 44) u82 82) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3454,Z7149,Z3454,Z3454⟩⟩,⟨⟨(R Z696 u30 30),(R Z4763 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1941,Z5299,Z1941,Z1941⟩,⟨Z2767,Z6703,Z2767,Z2767⟩,⟨Z3671,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4004 u93 93),(R Z7553 u88 88),(R u65 Z31 65)⟩,⟨Z990,(R (R Z4918 u76 76) u78 78),Z990,Z990⟩,⟨(R Z2212 u44 44),Z5650,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3037 63),Z6888,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4194,Z7767,(R u65 Z239 65)⟩,⟨(R u26 Z1296 26),(R Z5058 u78 78),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5850,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7044 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4636,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u100 Z1752 100),(R Z5185 u78 78),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2635 113),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3500,(R Z7176 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z746 79),(R Z4783 u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5439,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u127 Z2841 127),(R (R Z6743 u44 44) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3739,(R Z7292 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4062 u76 76),Z7594,(R u65 Z65 65)⟩,⟨(R Z1045 u22 22),(R (R Z4957 u76 76) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2326,(R Z5700 u93 93),Z2326,Z2326⟩,⟨Z3093,(R Z6915 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z320 15),Z4320,(R (R Z7833 u44 44) u108 108),(R u15 Z320 15)⟩,⟨Z1375,(R Z5095 u78 78),Z1375,Z1375⟩,⟨(R u49 Z2518 49),(R Z5963 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7082 u88 88),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4714,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5235 u93 93),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2682,Z6563,Z2682,Z2682⟩,⟨Z3566,(R (R Z7202 u82 82) u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4835,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2107,(R Z5479 u102 102),Z2107,Z2107⟩,⟨(R u104 Z2888 104),Z6767,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3794,Z7366,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4108 u76 76),Z7631,(R u65 Z129 65)⟩,⟨Z1135,(R (R Z4995 u76 76) u93 93),Z1135,Z1135⟩,⟨Z2349,(R Z5800 u102 102),Z2349,Z2349⟩,⟨(R Z3122 u108 108),(R (R Z6966 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z370,Z4448,Z370,Z370⟩,⟨(R u26 Z1409 26),(R (R (R Z5129 u78 78) u93 93) u102 102),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2538 113),Z6064,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3372,Z7104,Z3372,Z3372⟩⟩,⟨⟨Z618,(R Z4743 u76 76),Z618,Z618⟩,⟨Z1896,(R (R Z5257 u93 93) u126 126),Z1896,Z1896⟩,⟨(R u49 Z2719 49),Z6659,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,(R Z7225 u82 82),Z3633,Z3633⟩⟩,⟨⟨Z948,(R (R Z4875 u102 102) u126 126),Z948,Z948⟩,⟨Z2141,Z5500,Z2141,Z2141⟩,⟨(R u113 Z2947 113),Z6806,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3858,(R (R Z7479 u44 44) u108 108),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R Z7527 u88 88),(R u65 Z19 65)⟩,⟨Z978,(R Z4902 u126 126),Z978,Z978⟩,⟨Z2180,Z5628,Z2180,Z2180⟩,⟨(R (R Z3013 u90 90) u126 126),(R (R Z6869 u44 44) u108 108),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4172 u78 78),(R (R Z7743 u44 44) u108 108),(R u1 Z206 1)⟩,⟨Z1235,(R Z5039 u76 76),Z1235,Z1235⟩,⟨Z2375,Z5828,Z2375,Z2375⟩,⟨(R u63 Z3237 63),Z7031,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4510 u93 93) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5172 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2593 u82 82),(R (R Z6275 u44 44) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3460,Z7162,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4767 u78 78) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1946 u40 40),(R Z5306 u126 126),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2779 u22 22),Z6718,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3684,(R Z7271 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4028,(R (R (R Z7559 u44 44) u88 88) u108 108),(R u1 Z36 1)⟩,⟨Z1006,(R Z4924 u76 76),Z1006,Z1006⟩,⟨(R Z2236 u108 108),(R (R Z5676 u93 93) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3051 127),Z6898,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z251,(R Z4220 u102 102),(R (R Z7788 u44 44) u108 108),Z251⟩,⟨(R u26 Z1303 26),(R Z5065 u78 78),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5859 u126 126),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7050 u82 82),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4648 u126 126),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1782,(R (R Z5189 u78 78) u126 126),Z1782,Z1782⟩,⟨Z2656,Z6403,Z2656,Z2656⟩,⟨Z3519,(R Z7184 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z751 79),Z4805,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2065 104),(R (R Z5445 u93 93) u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2850 127),Z6747,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3758,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4076 u76 76) u93 93),Z7604,(R Z87 u82 82)⟩,⟨(R u86 Z1053 86),(R Z4963 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2330,(R Z5705 u93 93),Z2330,Z2330⟩,⟨(R Z3097 u44 44),(R (R Z6941 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z335 79),Z4347,(R (R Z7844 u44 44) u108 108),(R u79 Z335 79)⟩,⟨Z1382,(R Z5099 u78 78),Z1382,Z1382⟩,⟨(R u113 Z2526 113),(R Z5976 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R Z7087 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z557 79),Z4722,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5243,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2688,(R (R Z6584 u44 44) u108 108),Z2688,Z2688⟩,⟨Z3575,(R (R Z7207 u82 82) u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4842 u93 93),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2113,Z5486,Z2113,Z2113⟩,⟨(R u104 Z2899 104),Z6776,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3813,(R (R Z7390 u44 44) u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z153,(R (R Z4119 u76 76) u126 126),Z7648,Z153⟩,⟨Z1155,(R (R Z5000 u76 76) u93 93),Z1155,Z1155⟩,⟨Z2353,(R Z5804 u102 102),Z2353,Z2353⟩,⟨(R u63 Z3127 63),(R (R Z6977 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z378 u40 40),Z4460,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u96 Z1427 96),(R (R Z5136 u78 78) u93 93),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2542 49),Z6123,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3394,Z7114,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z622 15),(R Z4747 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1917,(R Z5281 u102 102),Z1917,Z1917⟩,⟨(R u113 Z2733 113),Z6672,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3641,(R Z7235 u82 82),Z3641,Z3641⟩⟩,⟨⟨Z952,(R Z4882 u126 126),Z952,Z952⟩,⟨Z2145,Z5506,Z2145,Z2145⟩,⟨(R u113 Z2956 113),Z6816,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3862,(R Z7489 u88 88),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3959,(R Z7533 u88 88),(R u65 Z23 65)⟩,⟨Z982,(R (R Z4908 u76 76) u78 78),Z982,Z982⟩,⟨(R Z2184 u108 108),Z5639,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3017 u90 90) u126 126),(R (R Z6877 u44 44) u108 108),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4176 u78 78),(R (R Z7754 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5047 u76 76),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R Z5834 u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3242 63),Z7035,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4606 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5176 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),Z6312,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,(R (R Z7166 u44 44) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z734 15),(R Z4775 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2001 u40 40),Z5310,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2806,Z6729,Z2806,Z2806⟩,⟨Z3703,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4038,(R Z7563 u88 88),(R u1 Z40 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4930 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2241,(R Z5683 u93 93),Z2241,Z2241⟩,⟨(R u127 Z3062 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z272 u22 22),Z4238,(R (R Z7803 u44 44) u108 108),(R Z272 u22 22)⟩,⟨Z1341,(R Z5069 u78 78),Z1341,Z1341⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5865 u126 126),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3269 63),Z7055,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4678,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1788 u36 36),Z5209,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2669,Z6455,Z2669,Z2669⟩,⟨Z3542,(R Z7189 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z759 15),Z4809,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5450 u93 93),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2863,(R Z6752 u82 82),Z2863,Z2863⟩,⟨Z3762,Z7322,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4092 u76 76),Z7622,(R u1 Z102 1)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R (R Z4982 u76 76) u102 102),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2340,(R Z5790 u102 102),Z2340,Z2340⟩,⟨Z3108,(R Z6951 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z344 79),Z4360,(R (R Z7848 u44 44) u108 108),(R u79 Z344 79)⟩,⟨(R Z1392 u95 95),(R Z5119 u78 78),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2530 113),Z6007,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,(R Z7093 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z576,(R Z4730 u126 126),Z576,Z576⟩,⟨Z1873,(R (R Z5249 u93 93) u102 102),Z1873,Z1873⟩,⟨(R u100 Z2692 100),(R (R Z6611 u44 44) u108 108),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3591,(R (R Z7213 u82 82) u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4847 u93 93),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2125,Z5491,Z2125,Z2125⟩,⟨(R u49 Z2920 49),(R Z6794 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3827,(R (R (R Z7406 u44 44) u88 88) u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4130 u78 78),(R (R Z7662 u44 44) u108 108),(R Z167 u36 36)⟩,⟨Z1174,(R (R Z5023 u76 76) u102 102),Z1174,Z1174⟩,⟨Z2358,(R Z5809 u102 102),Z2358,Z2358⟩,⟨(R u127 Z3164 127),Z6997,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4482 u93 93),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1469 u30 30),(R (R Z5159 u78 78) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2546 49),Z6155,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,Z7133,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z657 79),(R Z4751 u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1922 u102 102),Z5285,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2744 113),(R (R Z6680 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3647,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3647,Z3647⟩⟩,⟨⟨Z965,(R Z4888 u126 126),Z965,Z965⟩,⟨Z2155,(R Z5591 u93 93),Z2155,Z2155⟩,⟨Z2966,Z6826,Z2966,Z2966⟩,⟨Z3873,(R Z7499 u88 88),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3980 u78 78),(R Z7542 u88 88),(R u65 Z27 65)⟩,⟨Z986,(R (R Z4914 u76 76) u78 78),Z986,Z986⟩,⟨(R Z2188 u108 108),Z5644,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3024 63),Z6882,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4182 u78 78),(R (R Z7762 u44 44) u108 108),(R u65 Z232 65)⟩,⟨(R Z1287 u93 93),(R (R Z5053 u76 76) u126 126),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5845,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4616 u102 102),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R Z1734 u36 36),(R Z5180 u78 78),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2624 113),(R Z6368 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3491,Z7170,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z741 15),Z4779,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2007 104),(R Z5434 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2826 63),(R Z6734 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3713,(R Z7288 u82 82),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4048 u126 126),(R (R Z7573 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1023,(R Z4935 u76 76),Z1023,Z1023⟩,⟨Z2303,(R (R Z5692 u93 93) u126 126),Z2303,Z2303⟩,⟨Z3073,(R Z6909 u82 82),Z3073,Z3073⟩⟩,⟨⟨Z300,Z4248,(R (R Z7811 u44 44) u108 108),Z300⟩,⟨Z1366,(R Z5089 u78 78),Z1366,Z1366⟩,⟨(R u49 Z2509 49),(R Z5871 u126 126),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3296 127),(R (R Z7077 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4692 u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u100 Z1800 100),Z5218,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2673 u36 36),Z6540,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3550,(R Z7198 u82 82),Z3550,Z3550⟩⟩,⟨⟨(R u15 Z765 15),(R Z4829 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2096,(R Z5473 u102 102),Z2096,Z2096⟩,⟨(R Z2880 u40 40),(R Z6760 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3767,(R (R Z7357 u44 44) u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4096 u76 76),(R (R Z7626 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1129,(R Z4989 u76 76),Z1129,Z1129⟩,⟨Z2344,(R (R Z5795 u102 102) u126 126),Z2344,Z2344⟩,⟨(R Z3118 u108 108),(R Z6957 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z354,(R Z4368 u126 126),Z354,Z354⟩,⟨(R u26 Z1397 26),(R Z5123 u78 78),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2534 113),Z6015,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,Z7098,Z3352,Z3352⟩⟩,⟨⟨(R Z588 u44 44),(R Z4736 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1887,(R Z5253 u93 93),Z1887,Z1887⟩,⟨(R u49 Z2706 49),Z6623,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,(R Z7218 u82 82),Z3596,Z3596⟩⟩,⟨⟨Z925,(R Z4871 u102 102),Z925,Z925⟩,⟨Z2133,Z5496,Z2133,Z2133⟩,⟨(R u49 Z2932 49),(R Z6802 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3831,Z7420,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4142 u78 78) u93 93),(R (R Z7678 u44 44) u108 108),Z179⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5027 u76 76) u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2362,(R (R Z5813 u102 102) u126 126),Z2362,Z2362⟩,⟨(R Z3199 u30 30),(R (R Z7011 u44 44) u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z406,(R Z4496 u93 93),Z406,Z406⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5163 u78 78) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R (R Z6180 u82 82) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3437,(R (R Z7140 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4759 u78 78) u102 102),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1931,Z5294,Z1931,Z1931⟩,⟨Z2755,(R (R Z6687 u44 44) u108 108),Z2755,Z2755⟩,⟨Z3665,(R Z7256 u82 82),Z3665,Z3665⟩⟩,⟨⟨Z970,(R Z4893 u126 126),Z970,Z970⟩,⟨(R Z2160 u44 44),(R Z5617 u102 102),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2977,Z6844,Z2977,Z2977⟩,⟨Z3877,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R Z7522 u88 88),(R u1 Z5 1)⟩,⟨Z975,Z4899,Z975,Z975⟩,⟨Z2171,(R Z5622 u102 102),Z2171,Z2171⟩,⟨Z2986,Z6852,Z2986,Z2986⟩⟩,⟨⟨Z194,(R Z4164 u78 78),Z7684,Z194⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5035 u76 76) u126 126),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2367,Z5820,Z2367,Z2367⟩,⟨(R u63 Z3232 63),(R (R Z7028 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4504 u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1659,(R Z5169 u78 78),Z1659,Z1659⟩,⟨(R u113 Z2572 113),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3455,Z7150,Z3455,Z3455⟩⟩,⟨⟨(R Z697 u30 30),(R Z4764 u78 78),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1942,Z5300,Z1942,Z1942⟩,⟨(R Z2776 u22 22),Z6713,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3672,(R Z7268 u82 82),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4016 u102 102),(R Z7556 u88 88),(R u65 Z32 65)⟩,⟨Z992,(R (R Z4919 u76 76) u78 78),Z992,Z992⟩,⟨(R Z2214 u44 44),(R Z5651 u126 126),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3045 127),Z6891,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z244,Z4196,Z7768,Z244⟩,⟨(R u26 Z1297 26),(R Z5060 u78 78),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5851 u126 126),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7045 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4638,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u100 Z1753 100),(R (R Z5186 u78 78) u126 126),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2636 113),(R Z6387 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,(R Z7178 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z747 79),Z4800,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5440,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z2846 127),Z6744,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3745,(R Z7307 u88 88),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4064 u76 76),Z7595,(R u65 Z66 65)⟩,⟨(R Z1046 u22 22),(R Z4958 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2327,(R Z5702 u93 93),Z2327,Z2327⟩,⟨(R Z3094 u44 44),(R Z6916 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4322 u93 93),(R (R Z7835 u44 44) u108 108),(R u79 Z328 79)⟩,⟨Z1376,(R Z5096 u78 78),Z1376,Z1376⟩,⟨(R u49 Z2522 49),(R Z5964 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3317,(R Z7083 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z551 79),Z4716,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5238 u102 102),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u100 Z2683 100),Z6564,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3569,(R (R Z7203 u82 82) u88 88),Z3569,Z3569⟩⟩,⟨⟨Z811,Z4836,Z811,Z811⟩,⟨Z2108,(R (R Z5480 u102 102) u126 126),Z2108,Z2108⟩,⟨(R u104 Z2891 104),Z6769,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3799,Z7374,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4112 u76 76),Z7632,(R u65 Z130 65)⟩,⟨Z1142,(R (R Z4997 u76 76) u93 93),Z1142,Z1142⟩,⟨Z2350,(R (R Z5801 u102 102) u126 126),Z2350,Z2350⟩,⟨(R Z3123 u108 108),Z6967,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z375 u40 40),Z4454,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1410 26),(R (R Z5131 u78 78) u93 93),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2539 113),(R (R Z6083 u44 44) u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3380,Z7105,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z619 15),(R Z4744 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1897,(R Z5278 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2727 113),Z6660,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3635,(R Z7228 u82 82),Z3635,Z3635⟩⟩,⟨⟨Z949,Z4876,Z949,Z949⟩,⟨Z2142,Z5503,Z2142,Z2142⟩,⟨(R u113 Z2952 113),Z6808,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3859,(R (R Z7481 u44 44) u108 108),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R Z7528 u88 88),(R u65 Z20 65)⟩,⟨Z979,(R Z4903 u126 126),Z979,Z979⟩,⟨Z2181,Z5632,Z2181,Z2181⟩,⟨(R (R Z3014 u90 90) u126 126),(R (R Z6874 u44 44) u108 108),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4173 u78 78),Z7744,(R u1 Z211 1)⟩,⟨(R u26 Z1236 26),(R Z5040 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R Z2395 u102 102) u126 126),Z5830,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u63 Z3238 63),Z7032,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4512 u93 93) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5173 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R (R Z6276 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3462,(R (R Z7163 u44 44) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z730 15),Z4769,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1948 u40 40),Z5307,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u86 Z2783 86),Z6719,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3686,(R (R (R Z7278 u44 44) u82 82) u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4032,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u1 Z37 1)⟩,⟨Z1016,(R (R Z4925 u76 76) u93 93),Z1016,Z1016⟩,⟨(R Z2237 u108 108),(R (R Z5677 u93 93) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3056 127),Z6899,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z258,Z4224,(R (R Z7789 u44 44) u108 108),Z258⟩,⟨(R u26 Z1304 26),(R Z5066 u78 78),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5861 u126 126),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3265 63),(R Z7051 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4652,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1783,(R Z5190 u78 78),Z1783,Z1783⟩,⟨Z2662,Z6412,Z2662,Z2662⟩,⟨Z3524,(R Z7185 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z755 79),Z4806,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5447 u93 93),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z2852 127),(R Z6748 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3759,(R Z7316 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4085 u76 76) u102 102),(R (R Z7607 u44 44) u108 108),Z88⟩,⟨(R u86 Z1059 86),(R Z4964 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2331,(R (R Z5706 u93 93) u126 126),Z2331,Z2331⟩,⟨Z3099,(R Z6946 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z340 79),Z4354,(R (R Z7845 u44 44) u108 108),(R u79 Z340 79)⟩,⟨(R Z1388 u95 95),(R Z5100 u78 78),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2527 113),Z5980,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3321,(R (R (R Z7090 u44 44) u88 88) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z562 u76 76),Z4724,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5244,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u100 Z2689 100),Z6591,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3578,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4843 u93 93),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2115,(R Z5487 u126 126),Z2115,Z2115⟩,⟨(R u104 Z2902 104),Z6777,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3817,(R (R Z7391 u44 44) u108 108),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4120 u76 76) u126 126),Z7649,Z158⟩,⟨Z1167,(R (R (R Z5001 u76 76) u93 93) u126 126),Z1167,Z1167⟩,⟨Z2355,(R (R Z5806 u102 102) u126 126),Z2355,Z2355⟩,⟨(R u63 Z3128 63),Z6981,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z379 u40 40),Z4464,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1429,(R (R (R Z5137 u78 78) u93 93) u126 126),Z1429,Z1429⟩,⟨(R u49 Z2543 49),Z6139,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3395,Z7116,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z633 15),(R Z4748 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1918 u102 102),(R Z5282 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2738 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3642,(R Z7236 u82 82),Z3642,Z3642⟩⟩,⟨⟨Z960,Z4885,Z960,Z960⟩,⟨Z2146,(R Z5507 u126 126),Z2146,Z2146⟩,⟨(R u113 Z2958 113),Z6817,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3863,(R Z7491 u88 88),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3963,(R (R (R Z7534 u44 44) u88 88) u108 108),(R u65 Z24 65)⟩,⟨Z983,(R (R (R Z4909 u76 76) u78 78) u93 93),Z983,Z983⟩,⟨(R Z2185 u108 108),Z5640,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3018,Z6878,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z225 65),(R Z4178 u78 78),(R (R Z7759 u44 44) u108 108),(R u65 Z225 65)⟩,⟨(R (R Z1283 u90 90) u93 93),(R (R Z5050 u76 76) u126 126),(R (R Z1283 u90 90) u93 93),(R (R Z1283 u90 90) u93 93)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z5839,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3247 63),Z7036,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z455,(R Z4608 u102 102),Z455,Z455⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5177 u78 78) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),(R (R Z6331 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3467,Z7167,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z735 15),Z4776,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2002 u40 40),(R Z5311 u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2811 63),Z6730,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3704,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4040,(R Z7564 u88 88),(R u1 Z41 1)⟩,⟨(R Z1020 u82 82),(R Z4932 u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2295,(R Z5689 u93 93),Z2295,Z2295⟩,⟨(R u127 Z3063 127),(R Z6904 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4240,(R (R Z7808 u44 44) u108 108),(R u86 Z276 86)⟩,⟨Z1362,(R Z5070 u78 78),Z1362,Z1362⟩,⟨(R u104 Z2494 104),(R Z5868 u126 126),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3270 63),Z7058,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4680,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R Z1789 u36 36),(R Z5210 u93 93),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2670 u36 36),(R (R Z6475 u44 44) u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3545,(R Z7192 u82 82),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z760 15),Z4810,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2083,(R Z5451 u93 93),Z2083,Z2083⟩,⟨Z2866,(R Z6754 u82 82),Z2866,Z2866⟩,⟨Z3763,Z7333,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4093 u76 76),(R (R Z7623 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u86 Z1112 86),(R Z4984 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2341,(R Z5791 u102 102),Z2341,Z2341⟩,⟨Z3110,(R (R (R Z6954 u44 44) u88 88) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z346 79),Z4362,Z7849,(R u79 Z346 79)⟩,⟨(R Z1393 u95 95),(R Z5120 u78 78),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2531 113),Z6008,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,(R Z7094 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z579,(R Z4732 u126 126),Z579,Z579⟩,⟨Z1874,(R Z5250 u93 93),Z1874,Z1874⟩,⟨(R u100 Z2693 100),(R (R Z6612 u44 44) u108 108),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3593,(R (R Z7214 u82 82) u88 88),Z3593,Z3593⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4848 u93 93) u126 126),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2128,Z5492,Z2128,Z2128⟩,⟨(R u49 Z2921 49),(R Z6796 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3828,(R Z7408 u88 88),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z173,(R Z4132 u78 78),Z7663,Z173⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5024 u76 76) u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2359,(R (R Z5810 u102 102) u126 126),Z2359,Z2359⟩,⟨(R (R Z3175 u93 93) u126 126),Z6999,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4484 u93 93),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1470 u30 30),(R (R Z5160 u78 78) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2547 49),Z6163,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3433,Z7134,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z659 79),(R Z4753 u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1923,Z5289,Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R (R Z6681 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3649,(R Z7253 u82 82),Z3649,Z3649⟩⟩,⟨⟨Z966,Z4890,Z966,Z966⟩,⟨Z2156,(R Z5594 u93 93),Z2156,Z2156⟩,⟨(R u26 Z2969 26),Z6828,(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3874,(R Z7500 u88 88),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3984,(R Z7543 u88 88),(R u65 Z28 65)⟩,⟨Z987,(R (R Z4915 u76 76) u78 78),Z987,Z987⟩,⟨Z2189,Z5647,Z2189,Z2189⟩,⟨(R u63 Z3025 63),Z6883,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4184 u78 78),Z7763,(R u65 Z233 65)⟩,⟨(R u26 Z1290 26),(R Z5054 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5847,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7040 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4618 u102 102) u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R Z1735 u36 36),(R Z5181 u78 78),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2632 113),(R Z6379 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,Z7171,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z742 79),Z4780,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2009 104),Z5436,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2834 127),Z6735,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3716,(R Z7289 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4050 u76 76) u78 78),Z7574,(R u1 Z45 1)⟩,⟨Z1037,(R (R Z4936 u76 76) u126 126),Z1037,Z1037⟩,⟨Z2304,(R Z5694 u93 93),Z2304,Z2304⟩,⟨Z3082,(R (R (R Z6912 u44 44) u82 82) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z305 15),(R Z4250 u126 126),Z7813,(R u15 Z305 15)⟩,⟨Z1369,(R (R Z5090 u78 78) u93 93),Z1369,Z1369⟩,⟨(R u49 Z2510 49),(R Z5872 u126 126),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7079,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4696,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1808,Z5219,Z1808,Z1808⟩,⟨Z2678,Z6548,Z2678,Z2678⟩,⟨Z3551,(R Z7199 u82 82),Z3551,Z3551⟩⟩,⟨⟨(R u15 Z767 15),Z4831,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2099,(R Z5474 u102 102),Z2099,Z2099⟩,⟨(R Z2883 u40 40),(R Z6761 u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3773,Z7359,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4098 u76 76),Z7627,(R u65 Z126 65)⟩,⟨Z1130,(R (R Z4990 u76 76) u126 126),Z1130,Z1130⟩,⟨Z2345,(R Z5797 u102 102),Z2345,Z2345⟩,⟨Z3119,(R Z6958 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z356,(R Z4424 u93 93),Z356,Z356⟩,⟨(R u26 Z1398 26),(R Z5124 u78 78),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2535 113),Z6019,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3353,Z7099,Z3353,Z3353⟩⟩,⟨⟨(R Z589 u44 44),(R Z4738 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1892,(R Z5254 u93 93),Z1892,Z1892⟩,⟨(R u49 Z2707 49),Z6624,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R Z7219 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z926,(R Z4872 u102 102),Z926,Z926⟩,⟨Z2134,Z5497,Z2134,Z2134⟩,⟨(R u113 Z2940 113),(R Z6803 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3832,Z7422,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4144 u78 78) u93 93),(R (R Z7679 u44 44) u108 108),(R u100 Z180 100)⟩,⟨Z1188,(R (R (R Z5028 u76 76) u102 102) u126 126),Z1188,Z1188⟩,⟨Z2363,(R Z5814 u102 102),Z2363,Z2363⟩,⟨(R Z3200 u30 30),Z7012,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4498 u93 93),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5164 u78 78) u102 102) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6195 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3445,Z7144,Z3445,Z3445⟩⟩,⟨⟨Z693,(R Z4760 u78 78),Z693,Z693⟩,⟨Z1932,Z5295,Z1932,Z1932⟩,⟨Z2756,(R (R Z6688 u44 44) u108 108),Z2756,Z2756⟩,⟨Z3666,(R (R (R Z7260 u44 44) u82 82) u108 108),Z3666,Z3666⟩⟩,⟨⟨Z971,Z4894,Z971,Z971⟩,⟨Z2167,(R Z5618 u102 102),Z2167,Z2167⟩,⟨(R u26 Z2978 26),Z6845,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3878,(R Z7508 u88 88),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3883,(R Z7523 u88 88),(R u1 Z8 1)⟩,⟨Z976,(R Z4900 u126 126),Z976,Z976⟩,⟨Z2172,(R Z5623 u102 102),Z2172,Z2172⟩,⟨Z2994,(R (R Z6858 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z200 1),(R Z4166 u78 78),Z7685,(R u1 Z200 1)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z5036 u76 76),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2368,Z5821,Z2368,Z2368⟩,⟨(R u63 Z3233 63),(R (R Z7029 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4506 u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5170 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3456,Z7151,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z726 15),(R Z4765 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1943,(R Z5302 u126 126),Z1943,Z1943⟩,⟨(R Z2777 u22 22),(R Z6714 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3680,(R Z7269 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4020,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u65 Z34 65)⟩,⟨Z1004,(R (R (R Z4920 u76 76) u78 78) u126 126),Z1004,Z1004⟩,⟨Z2230,(R (R Z5673 u93 93) u102 102),Z2230,Z2230⟩,⟨(R u127 Z3049 127),Z6893,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z247,(R Z4206 u93 93),(R (R Z7771 u44 44) u108 108),Z247⟩,⟨(R u26 Z1298 26),(R (R Z5061 u78 78) u93 93),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5852 u126 126),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u26 Z476 26),Z4640,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R Z1763 u102 102),(R Z5187 u78 78),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2645,(R Z6399 u88 88),Z2645,Z2645⟩,⟨Z3510,(R Z7180 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z748 79),(R Z4801 u93 93),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5441,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z2847 127),Z6745,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3746,(R Z7308 u88 88),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4072 u76 76),Z7596,(R u65 Z68 65)⟩,⟨(R Z1048 u22 22),(R Z4959 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2328,(R Z5703 u93 93),Z2328,Z2328⟩,⟨(R Z3095 u44 44),(R (R Z6927 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4336 u102 102),(R (R Z7836 u44 44) u108 108),(R u79 Z331 79)⟩,⟨Z1377,(R Z5097 u78 78),Z1377,Z1377⟩,⟨(R u49 Z2524 49),Z5972,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R Z7085 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z555 79),(R Z4718 u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u100 Z1854 100),Z5240,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2685 100),Z6568,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3572,(R (R Z7205 u82 82) u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4837 u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2110,Z5481,Z2110,Z2110⟩,⟨Z2896,(R (R Z6774 u44 44) u108 108),Z2896,Z2896⟩,⟨Z3800,(R (R Z7388 u44 44) u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z141,(R Z4116 u76 76),Z7644,Z141⟩,⟨Z1153,(R (R Z4998 u76 76) u93 93),Z1153,Z1153⟩,⟨Z2351,(R Z5802 u102 102),Z2351,Z2351⟩,⟨Z3124,Z6968,Z3124,Z3124⟩⟩,⟨⟨(R Z376 u40 40),Z4456,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1414,(R (R Z5134 u78 78) u93 93),Z1414,Z1414⟩,⟨(R u113 Z2540 113),(R (R Z6084 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,Z7106,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z620 15),(R Z4745 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1911,(R Z5279 u102 102),Z1911,Z1911⟩,⟨(R u113 Z2731 113),Z6663,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3637,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3637,Z3637⟩⟩,⟨⟨Z950,Z4878,Z950,Z950⟩,⟨Z2143,Z5504,Z2143,Z2143⟩,⟨(R u113 Z2953 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3860,(R (R Z7482 u44 44) u108 108),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3903 u78 78),(R Z7529 u88 88),(R u65 Z21 65)⟩,⟨Z980,(R (R Z4904 u76 76) u78 78),Z980,Z980⟩,⟨Z2182,Z5634,Z2182,Z2182⟩,⟨(R Z3015 u90 90),(R (R Z6875 u44 44) u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4174 u78 78),Z7746,(R u1 Z212 1)⟩,⟨(R u26 Z1241 26),(R (R Z5041 u76 76) u126 126),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z5831 u126 126),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3239 63),Z7033,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4596 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5174 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6296 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3463,(R (R Z7164 u44 44) u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z731 15),Z4771,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1977,Z5308,Z1977,Z1977⟩,⟨(R u86 Z2792 86),Z6721,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3697,(R Z7282 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4034,(R Z7561 u88 88),(R u1 Z38 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4928 u76 76) u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2238 u108 108),(R (R Z5678 u93 93) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3057 127),Z6900,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z262,Z4228,(R (R Z7790 u44 44) u108 108),Z262⟩,⟨(R u26 Z1308 26),(R Z5067 u78 78),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2477 u44 44),Z5863,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3266 63),(R Z7052 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4668,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R Z1786 u36 36),(R (R Z5191 u78 78) u126 126),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2665,(R (R Z6431 u44 44) u108 108),Z2665,Z2665⟩,⟨Z3525,(R Z7186 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4807,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5448 u93 93),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2855,(R (R Z6750 u82 82) u88 88),Z2855,Z2855⟩,⟨Z3760,(R Z7317 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4086 u76 76) u102 102),Z7609,(R u1 Z91 1)⟩,⟨(R Z1075 u93 93),(R (R Z4965 u76 76) u126 126),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2338,(R (R Z5707 u93 93) u126 126),Z2338,Z2338⟩,⟨Z3101,(R Z6947 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z341 79),Z4356,(R (R Z7846 u44 44) u108 108),(R u79 Z341 79)⟩,⟨(R Z1389 u95 95),(R (R Z5101 u78 78) u126 126),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2528 113),Z5992,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3323,(R Z7091 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z567,(R Z4726 u126 126),Z567,Z567⟩,⟨(R (R u100 Z1868 100) u108 108),Z5245,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u100 Z2690 100),Z6595,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3579,(R (R Z7211 u82 82) u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4845 u93 93),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2116,Z5488,Z2116,Z2116⟩,⟨(R Z2907 u88 88),Z6778,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3823,Z7395,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4122 u78 78),Z7650,(R Z164 u36 36)⟩,⟨Z1168,(R (R Z5021 u76 76) u102 102),Z1168,Z1168⟩,⟨Z2356,(R Z5807 u102 102),Z2356,Z2356⟩,⟨(R u63 Z3140 63),Z6993,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4468 u126 126),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u96 Z1438 96),(R (R Z5157 u78 78) u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u49 Z2544 49),(R (R Z6151 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3397,Z7129,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z634 15),(R Z4749 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1919 u102 102),(R Z5283 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2739 113),(R (R Z6676 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3644,(R Z7237 u82 82),Z3644,Z3644⟩⟩,⟨⟨Z961,Z4886,Z961,Z961⟩,⟨Z2153,(R Z5508 u126 126),Z2153,Z2153⟩,⟨Z2961,Z6819,Z2961,Z2961⟩,⟨Z3866,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3976 u76 76),(R Z7535 u88 88),(R u65 Z25 65)⟩,⟨Z984,(R (R (R Z4912 u76 76) u78 78) u102 102),Z984,Z984⟩,⟨(R Z2186 u108 108),(R Z5642 u126 126),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3019 63),Z6879,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4180 u78 78),(R (R Z7760 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R Z1285 u90 90),(R Z5051 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2401,Z5840,Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R Z7037 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z459,(R Z4610 u102 102),Z459,Z459⟩,⟨Z1712,(R Z5178 u78 78),Z1712,Z1712⟩,⟨(R u113 Z2622 113),(R (R Z6332 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,Z7168,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z737 15),Z4777,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z2004 104),(R Z5312 u126 126),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2814 63),(R Z6731 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3706,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4044,(R Z7565 u88 88),(R u1 Z42 1)⟩,⟨(R Z1021 u88 88),(R Z4933 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2300,(R Z5690 u93 93),Z2300,Z2300⟩,⟨Z3068,(R Z6905 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u86 Z285 86),Z4242,(R (R Z7809 u44 44) u108 108),(R u86 Z285 86)⟩,⟨Z1363,(R Z5071 u78 78),Z1363,Z1363⟩,⟨(R u104 Z2495 104),Z5869,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3272 63),(R Z7068 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z512,Z4684,Z512,Z512⟩,⟨(R u100 Z1796 100),(R Z5213 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2671 u36 36),(R (R Z6476 u44 44) u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3546,(R Z7194 u82 82),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z762 15),Z4811,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2086,(R Z5452 u93 93),Z2086,Z2086⟩,⟨Z2872,(R Z6756 u82 82),Z2872,Z2872⟩,⟨Z3764,(R (R Z7338 u44 44) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4094 u76 76),(R (R Z7624 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z4987 u76 76),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2342,(R Z5792 u102 102),Z2342,Z2342⟩,⟨Z3112,(R Z6955 u88 88),Z3112,Z3112⟩⟩,⟨⟨Z349,Z4364,Z7850,Z349⟩,⟨Z1394,(R Z5121 u78 78),Z1394,Z1394⟩,⟨(R u113 Z2532 113),(R (R Z6011 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,Z7095,Z3327,Z3327⟩⟩,⟨⟨Z586,(R (R Z4733 u76 76) u78 78),Z586,Z586⟩,⟨Z1885,(R Z5251 u93 93),Z1885,Z1885⟩,⟨Z2695,Z6615,Z2695,Z2695⟩,⟨Z3594,(R Z7215 u82 82),Z3594,Z3594⟩⟩,⟨⟨Z917,(R Z4869 u102 102),Z917,Z917⟩,⟨Z2130,(R Z5493 u126 126),Z2130,Z2130⟩,⟨(R u49 Z2926 49),(R Z6798 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3829,(R Z7409 u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4138 u78 78),Z7665,(R u100 Z174 100)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5025 u76 76) u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2360,(R Z5811 u102 102),Z2360,Z2360⟩,⟨Z3194,Z7000,Z3194,Z3194⟩⟩,⟨⟨(R u104 Z397 104),(R Z4488 u93 93),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1471 u30 30),(R (R Z5161 u78 78) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2548 49),Z6167,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,Z7135,Z3434,Z3434⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z4755 u78 78),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨Z1929,(R Z5291 u126 126),Z1929,Z1929⟩,⟨Z2750,(R (R Z6683 u44 44) u108 108),Z2750,Z2750⟩,⟨Z3651,(R Z7254 u82 82),Z3651,Z3651⟩⟩,⟨⟨Z967,Z4891,Z967,Z967⟩,⟨(R Z2157 u44 44),(R Z5595 u93 93),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u26 Z2972 26),Z6840,(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3875,(R Z7502 u88 88),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4000,(R Z7544 u88 88),(R u65 Z29 65)⟩,⟨Z988,(R (R Z4916 u76 76) u78 78),Z988,Z988⟩,⟨Z2203,Z5648,Z2203,Z2203⟩,⟨(R u63 Z3031 63),(R Z6884 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4186 u78 78) u126 126),Z7764,(R u65 Z237 65)⟩,⟨(R u26 Z1291 26),(R (R Z5055 u76 76) u126 126),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5848,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7041 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4620 u102 102) u126 126),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1736 u36 36),(R Z5183 u78 78),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2633 113),(R Z6380 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,Z7172,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z743 79),Z4781,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2013 104),Z5437,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2837 127),Z6736,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3733,(R Z7290 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4052 u76 76) u78 78),Z7576,(R u65 Z62 65)⟩,⟨Z1038,(R Z4953 u76 76),Z1038,Z1038⟩,⟨Z2318,(R Z5698 u93 93),Z2318,Z2318⟩,⟨Z3086,(R Z6913 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z308 15),(R Z4252 u126 126),Z7815,(R u15 Z308 15)⟩,⟨Z1370,(R (R Z5093 u78 78) u102 102),Z1370,Z1370⟩,⟨(R u49 Z2511 49),(R (R Z5934 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3298 127),Z7080,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4710,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1817,Z5220,Z1817,Z1817⟩,⟨(R u100 Z2679 100),(R (R Z6551 u44 44) u108 108),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3563,(R Z7200 u82 82),Z3563,Z3563⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4833,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2104,(R Z5477 u102 102),Z2104,Z2104⟩,⟨(R Z2884 u40 40),(R Z6762 u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3774,Z7361,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4100 u76 76),Z7628,(R u65 Z127 65)⟩,⟨Z1132,(R (R (R Z4993 u76 76) u93 93) u102 102),Z1132,Z1132⟩,⟨Z2347,(R Z5798 u102 102),Z2347,Z2347⟩,⟨(R Z3120 u108 108),Z6959,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z359,Z4440,Z359,Z359⟩,⟨Z1404,(R Z5125 u78 78),Z1404,Z1404⟩,⟨(R u113 Z2536 113),Z6023,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,Z7101,Z3357,Z3357⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4739 u76 76) u93 93),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1893,(R Z5255 u93 93),Z1893,Z1893⟩,⟨(R u49 Z2713 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3620,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z940,(R Z4873 u102 102),Z940,Z940⟩,⟨Z2135,(R Z5498 u126 126),Z2135,Z2135⟩,⟨(R u113 Z2943 113),(R Z6804 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3847,(R (R Z7429 u44 44) u108 108),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z4154 u78 78) u102 102),(R (R Z7680 u44 44) u108 108),(R u100 Z183 100)⟩,⟨Z1189,(R Z5029 u76 76),Z1189,Z1189⟩,⟨Z2364,(R (R Z5815 u102 102) u126 126),Z2364,Z2364⟩,⟨(R Z3201 u30 30),Z7014,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4500 u93 93),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5165 u78 78),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u113 Z2568 113),(R Z6196 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3451,(R (R Z7147 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z694 u30 30),(R Z4761 u78 78),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1933,Z5296,Z1933,Z1933⟩,⟨Z2764,Z6695,Z2764,Z2764⟩,⟨Z3668,(R Z7263 u82 82),Z3668,Z3668⟩⟩,⟨⟨Z972,Z4895,Z972,Z972⟩,⟨Z2168,(R Z5619 u102 102),Z2168,Z2168⟩,⟨(R u26 Z2980 26),Z6846,(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3879,(R Z7509 u88 88),Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31268 ok31268)
