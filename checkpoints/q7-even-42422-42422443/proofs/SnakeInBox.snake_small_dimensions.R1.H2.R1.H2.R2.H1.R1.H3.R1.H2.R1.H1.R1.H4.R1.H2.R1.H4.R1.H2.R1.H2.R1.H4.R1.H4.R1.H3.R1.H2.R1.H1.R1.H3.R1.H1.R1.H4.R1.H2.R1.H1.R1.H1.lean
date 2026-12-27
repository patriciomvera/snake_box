import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s24368 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 57349) (lf 57349)) (node (lf 100617059377319) (lf 10469572636) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717255) (lf 630578720997998600) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 945863683014803464) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033271307) (lf 107214866432044) (lf 5033271307) (lf 5033271307)) (node (lf 33538124898317) (lf 16912449580) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916741) (lf 122608701046804) (lf 14295916741) (lf 14295916741)) (node (lf 16712114409) (lf 1098986070614114316) (lf 16712114409) (lf 16712114409))) (node (node (lf 1243039678521843730) (lf 113262784528460) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 9076653869361651925142) (lf 14630469696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605901) (lf 891817741525762098) (lf 68725718605901) (lf 68725718605901)) (node (lf 8657969249) (lf 6789167521225479897124) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572230797) (lf 1116988373152940048) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728707) (lf 954876376337989704) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1044950569250971730) (lf 1990819) (lf 1990819)) (node (lf 3522875) (lf 1044942878038360120) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 1335312) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 8265096193911231774748) (lf 7046766631) (lf 7046766631)) (node (lf 44535523123217) (lf 945830694914506760) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 8560235080896750436360) (lf 16443662515) (lf 16443662515))) (node (node (lf 42333143965709) (lf 878304193596047406) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664227982) (lf 123151745384492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 1098959680724262932) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315707) (lf 7453223277486374420500) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159251) (lf 963886881576763476) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 16107044940) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977949) (lf 108864806051910) (lf 123709890977949) (lf 123709890977949)) (node (lf 3457287) (lf 7674692301558441803812) (lf 3457287) (lf 3457287))) (node (node (lf 270359) (lf 102259682131984) (lf 270359) (lf 270359)) (node (lf 127007486173319) (lf 1117005965339246668) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781927) (lf 882782501905465352) (lf 16577781927) (lf 16577781927)) (node (lf 3375437) (lf 909835989533933638) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221601413) (lf 878297595318222876) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402149) (lf 116559507521576) (lf 128104447402149) (lf 128104447402149)) (node (lf 132506252353743) (lf 860280996711710732) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104664576213) (lf 7305649320498383061004) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745222795) (lf 14362894422) (lf 11745222795) (lf 11745222795)) (node (lf 7583834157) (lf 100067235512366) (lf 7583834157) (lf 7583834157)) (node (lf 16711950551) (lf 1004423674189283364) (lf 16711950551) (lf 16711950551)) (node (lf 17249050845) (lf 8560117993903508357140) (lf 17249050845) (lf 17249050845))) (node (node (lf 1319049) (lf 85766202163216) (lf 1319049) (lf 1319049)) (node (lf 68723570860077) (lf 138554572243056) (lf 68723570860077) (lf 68723570860077)) (node (lf 778327) (lf 127556503011423) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 9002920925262728740900) (lf 3391773) (lf 3391773))) (node (node (lf 1826959) (lf 113254932774928) (lf 1826959) (lf 1826959)) (node (lf 58829979639883) (lf 1135043453861691468) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355080093864) (lf 6125057697579801018376) (lf 136355080093864) (lf 136355080093864)) (node (lf 3408215) (lf 1044950575425060946) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208417415) (lf 878297596123529256) (lf 11208417415) (lf 11208417415)) (node (lf 90067113590792198824411146) (lf 95661806960684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 133605361361107) (lf 1004423672578670604) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781975) (lf 882806691430072332) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 113262784528448) (lf 5570207763) (lf 5570207763)) (node (lf 1089971177395601554) (lf 8855446057362144362542) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733373595) (lf 945860936248999974) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056439) (lf 7674737328758622568468) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 4295327760) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 123151745384512) (lf 516155) (lf 516155)) (node (lf 15101206689) (lf 936859779543466058) (lf 15101206689) (lf 15101206689)) (node (lf 3326247) (lf 945863685028069414) (lf 3326247) (lf 3326247))) (node (node (lf 1368227) (lf 1008923970718318608) (lf 1368227) (lf 1368227)) (node (lf 51132727140365) (lf 9298167937122211463254) (lf 51132727140365) (lf 51132727140365)) (node (lf 16913400042) (lf 882798994580127752) (lf 16913400042) (lf 16913400042)) (node (lf 3514795) (lf 8560235120479169036368) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 138548935098396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125297862) (lf 860278797419986952) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194321) (lf 7453376393276635529224) (lf 16175194321) (lf 16175194321))) (node (node (lf 11476770955) (lf 113262784528428) (lf 11476770955) (lf 11476770955)) (node (lf 33538124849165) (lf 123151745286188) (lf 33538124849165) (lf 33538124849165)) (node (lf 134704470319301) (lf 909808494965243924) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249018041) (lf 7748569336651822268428) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537312403) (lf 119859854393420) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136297) (lf 16912449600) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057749) (lf 1004418177570586674) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050849) (lf 7674611236765148987428) (lf 17249050849) (lf 17249050849))) (node (node (lf 121506840682637) (lf 524304) (lf 121506840682637) (lf 121506840682637)) (node (lf 116561454579844) (lf 1008922871206674504) (lf 116561454579844) (lf 116561454579844)) (node (lf 7852564517) (lf 1044956072647655516) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 909834889485434940) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 13086752784) (lf 872488965) (lf 872488965)) (node (lf 3825541157) (lf 9298167905236374257692) (lf 3825541157) (lf 3825541157)) (node (lf 44535388905489) (lf 1004423672310235144) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846315699) (lf 6789068428839538032652) (lf 16846315699) (lf 16846315699))) (node (node (lf 81000834017446539126980612) (lf 927848737299611694) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154485265) (lf 981897974504865836) (lf 3154485265) (lf 3154485265)) (node (lf 12618104422856248672278) (lf 860288694903832612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298289549712696230074) (lf 8560027921910960783380) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905047) (lf 1135023667417153620) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 123159127523406) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218709) (lf 122609104093258) (lf 139103322218709) (lf 139103322218709)) (node (lf 3293449) (lf 9002857874867945439268) (lf 3293449) (lf 3293449))) (node (node (lf 1319063) (lf 116553870213136) (lf 1319063) (lf 1319063)) (node (lf 1035945575395639430) (lf 1008922871206674508) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500755017) (lf 9002641686692668473352) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408207) (lf 1044943978355294278) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7231862348606289805445) (lf 107212853215260) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168319113) (lf 92363809095720) (lf 101716168319113) (lf 101716168319113)) (node (lf 131956429430990) (lf 107764958461964) (lf 131956429430990) (lf 131956429430990)) (node (lf 138554908754132) (lf 8560027917512914272268) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 13892968591) (lf 107214598045750) (lf 13892968591) (lf 13892968591)) (node (lf 7583637521) (lf 116559910174766) (lf 7583637521) (lf 7583637521)) (node (lf 1843413) (lf 1099000915631702052) (lf 1843413) (lf 1843413)) (node (lf 139104664395965) (lf 7453331363877431509012) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269787) (lf 92361929850896) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 102259682246714) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 134155385471092) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 9002947946860493013028) (lf 3359007) (lf 3359007))) (node (node (lf 6509830173) (lf 123151745384464) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 8855446074954330406990) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 882795696045195272) (lf 7181262891) (lf 7181262891)) (node (lf 3359067) (lf 1099005865581510760) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 107213658587176) (lf 1122313) (lf 1122313)) (node (lf 102816082649227) (lf 1116988373152940076) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092909203) (lf 1098955282677751820) (lf 133605092909203) (lf 133605092909203)) (node (lf 2039929) (lf 7453331359479384997900) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 123158389325888) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 116560447045686) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 1098983323579875366) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023663) (lf 7748569341049868779540) (lf 2023663) (lf 2023663))) (node (node (lf 18143888187405) (lf 123151745122320) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564855) (lf 981901273039798336) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 1044946171204460618) (lf 942181) (lf 942181)) (node (lf 3326251) (lf 8117504232420335550502) (lf 3326251) (lf 3326251))) (node (node (lf 10773096719422698307588) (lf 1008926169741606928) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1695823) (lf 9298167939321234718810) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 8117369107938839773192) (lf 1957999) (lf 1957999)) (node (lf 3178857) (lf 9003056058540317540434) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 981870486714122268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 107764958429192) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731804368) (lf 9002902895471056437256) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11476885643) (lf 123156241842220) (lf 11476885643) (lf 11476885643)) (node (lf 7449468967) (lf 113254932742188) (lf 7449468967) (lf 7449468967)) (node (lf 16443482325) (lf 1004417076045676564) (lf 16443482325) (lf 16443482325)) (node (lf 8389615707) (lf 8560235083095773691916) (lf 8389615707) (lf 8389615707))) (node (node (lf 117108525670533) (lf 138551552344140) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 14630469704) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 122608701341752) (lf 68725987057693) (lf 68725987057693)) (node (lf 3162371) (lf 6936804524210208047140) (lf 3162371) (lf 3162371))) (node (node (lf 121508719730837) (lf 14630469648) (lf 121508719730837) (lf 121508719730837)) (node (lf 56630687948871) (lf 1135024762163740744) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 1099000919389798492) (lf 6912794663) (lf 6912794663)) (node (lf 3342663) (lf 1044942878306795580) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 116561319460880) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 92364077367336) (lf 57728185999397) (lf 57728185999397)) (node (lf 62128917192777) (lf 860268902083624972) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727597867123) (lf 7748299120674179547148) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9463480452) (lf 1116999921649516590) (lf 9463480452) (lf 9463480452)) (node (lf 7583686697) (lf 1008922871206674476) (lf 7583686697) (lf 7583686697)) (node (lf 14430134423) (lf 891817740586237988) (lf 14430134423) (lf 14430134423)) (node (lf 14020102025499227619420) (lf 9002758786880050085908) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12416376969) (lf 1008926176385433690) (lf 12416376969) (lf 12416376969)) (node (lf 9224227824150620029082) (lf 138552693194836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008927827197329564) (lf 122609506746448) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3260685) (lf 990899681167638564) (lf 3260685) (lf 3260685))) (node (node (lf 1269911) (lf 136347495432208) (lf 1269911) (lf 1269911)) (node (lf 57729259986953) (lf 1008923970718318668) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 6789068426640514777096) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342673) (lf 990902981850005578) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4765048839) (lf 954870333855924252) (lf 4765048839) (lf 4765048839)) (node (lf 828755251310133384) (lf 92364077596712) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 63228026216531) (lf 891789698409218060) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 6789167508031340363788) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731789) (lf 1080971125167358006) (lf 2214731789) (lf 2214731789)) (node (lf 11216124835160998084624) (lf 963865983540789294) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 1794139) (lf 1004403883113906214) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 8560136008302017871892) (lf 1007727) (lf 1007727))) (node (node (lf 10537361555) (lf 92363808899088) (lf 10537361555) (lf 10537361555)) (node (lf 12685099164) (lf 113254932742208) (lf 12685099164) (lf 12685099164)) (node (lf 12986944728738600452128) (lf 1004417079401119814) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178789) (lf 8560280132286187012132) (lf 3178789) (lf 3178789))) (node (node (lf 1319069) (lf 963883575726948368) (lf 1319069) (lf 1319069)) (node (lf 1053962173398212802) (lf 8265123246295321624660) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925291) (lf 7748371176069194350600) (lf 1925291) (lf 1925291)) (node (lf 3539291) (lf 9002947965552190685254) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9740205152082650513412) (lf 963877533915988008) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1053937981793255562) (lf 589868) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929206032956583854226) (lf 860278798225293332) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259417144) (lf 8560136003903971360780) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161207443) (lf 13086851144) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 116560715481146) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 107763548807210) (lf 1810525) (lf 1810525)) (node (lf 1958079) (lf 8117513229723985657876) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569877) (lf 11677319184) (lf 51131384569877) (lf 51131384569877)) (node (lf 8657575993) (lf 1117024657037197376) (lf 8657575993) (lf 8657575993)) (node (lf 106994141370981130044981282) (lf 990906280049344592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195187) (lf 936856486041747498) (lf 3195187) (lf 3195187))) (node (node (lf 10773348923200854310916) (lf 1117024657037197328) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100949364644900102929465358) (lf 105015306608690) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 8560117987306438590472) (lf 16175194343) (lf 16175194343)) (lf 3342697)))) (node (node (node (node (lf 1335431) (lf 107212852920336) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 963856087936237596) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434573) (lf 909832137216704520) (lf 62127843434573) (lf 62127843434573)) (node (lf 7718199347) (lf 7748569334452799012872) (lf 7718199347) (lf 7718199347))) (node (node (lf 42332338626571) (lf 138551552344108) (lf 42332338626571) (lf 42332338626571)) (node (lf 131403384971407) (lf 131948912115756) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443416725) (lf 1004423673115541524) (lf 16443416725) (lf 16443416725)) (node (lf 16980599019) (lf 9003056020057410568204) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237139) (lf 1008919577168183374) (lf 1237139) (lf 1237139)) (node (lf 33539064487979) (lf 14227767372) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718491165) (lf 107764756766780) (lf 68725718491165) (lf 68725718491165)) (node (lf 3260675) (lf 8560118002699601379364) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615939732) (lf 16912449552) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217785703672605851654) (lf 954876376337989708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 6051162634893771505672) (lf 15638257831) (lf 15638257831)) (node (lf 3195211) (lf 9002947960054632546364) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074084997) (lf 123158389325840) (lf 11074084997) (lf 11074084997)) (node (lf 7046766601) (lf 783718698434543656) (lf 7046766601) (lf 7046766601)) (node (lf 101553901350691461298487368) (lf 738667311078342668) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 13724918087124272316500) (lf 6272631652368769122316) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1171471) (lf 1597512) (lf 1171471) (lf 1171471)) (node (lf 4362444841) (lf 1008926169741606956) (lf 4362444841) (lf 4362444841)) (node (lf 9076798001593970114710) (lf 936838888822538276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599005) (lf 7305739396888977145876) (lf 16980599005) (lf 16980599005))) (node (node (lf 1319061) (lf 1080987068958376032) (lf 1319061) (lf 1319061)) (node (lf 35738222026797) (lf 131956025983066) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135030266232471708) (lf 120959433957468) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3277077) (lf 7674755351953225105444) (lf 3277077) (lf 3277077))) (node (node (lf 1237135) (lf 116553870278672) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 1008926169741606988) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 7453151213295266594824) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277139) (lf 990906280384888912) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208302727) (lf 1080971123422527516) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468488) (lf 9298113868637915480104) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438020455122562727954) (lf 1004413776973873164) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130775) (lf 7674611223571009454092) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 1008913531397734458) (lf 1204243) (lf 1204243)) (node (lf 102816619585683) (lf 1135002771931004974) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 122608701194278) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105591) (lf 945863683820109844) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 95660598984720) (lf 12550627475) (lf 12550627475)) (node (lf 138551150198940) (lf 136347495497792) (lf 138551150198940) (lf 138551150198940)) (node (lf 15101305041) (lf 1004423676470984774) (lf 15101305041) (lf 15101305041)) (node (lf 3309861) (lf 8560118003799113007142) (lf 3309861) (lf 3309861))) (node (node (lf 319523) (lf 1008922871206674448) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 8265123247394833252438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 6789149491433807593480) (lf 16846250155) (lf 16846250155)) (node (lf 3408225) (lf 8117504252211544850506) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11342520453) (lf 1135014319756378152) (lf 11342520453) (lf 11342520453)) (node (lf 4094009387) (lf 14630469676) (lf 4094009387) (lf 4094009387)) (node (lf 51132995624981) (lf 1004403881905946644) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775456441) (lf 936856484028481548) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7748434236364146507923) (lf 119859854393416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 622656) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 1044928579018416170) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067521) (lf 6936723459416915230756) (lf 8658067521) (lf 8658067521))) (node (node (lf 86322065875085) (lf 954858784151683088) (lf 86322065875085) (lf 86322065875085)) (node (lf 680003) (lf 117653516157000) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1098992666073096272) (lf 1990891) (lf 1990891)) (node (lf 3506487) (lf 909834889216999480) (lf 3506487) (lf 3506487))) (node (node (lf 1368103) (lf 981870486713892892) (lf 1368103) (lf 1368103)) (node (lf 114912858300559) (lf 122608834625599) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943791) (lf 8560136001704948105224) (lf 16040943791) (lf 16040943791)) (lf 3277173))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 96218610196615) (lf 10469605404) (lf 96218610196615) (lf 96218610196615)) (node (lf 113813078204559) (lf 860268901815189512) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 990899679288590344) (lf 1974385) (lf 1974385))) (node (node (lf 5033517067) (lf 13086752812) (lf 5033517067) (lf 5033517067)) (node (lf 4094009381) (lf 4832362540) (lf 4094009381) (lf 4094009381)) (node (lf 16443416787) (lf 891817739512496148) (lf 16443416787) (lf 16443416787)) (node (lf 16712114361) (lf 7674737324360576057356) (lf 16712114361) (lf 16712114361))) (node (node (lf 1243039678052057092) (lf 116561319460940) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653869361651826838) (lf 15033172032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398229021) (lf 1004411580500721714) (lf 51133398229021) (lf 51133398229021)) (node (lf 8657838145) (lf 6936741473815424745508) (lf 8657838145) (lf 8657838145))) (node (node (lf 121508719730843) (lf 1135002771930857488) (lf 121508719730843) (lf 121508719730843)) (node (lf 14228693186) (lf 963883575726948424) (lf 14228693186) (lf 14228693186)) (node (lf 1089999768120737954) (lf 1044957723190165586) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3277117) (lf 1098986073566904376) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1597587) (lf 1597456) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 9298113862040845713436) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750412305) (lf 1004418174752014344) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 9003001974662858768392) (lf 16577880275) (lf 16577880275))) (node (node (lf 42334217707533) (lf 107214061174830) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 138546787221548) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002017000365523092) (lf 860278799299035172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846250203) (lf 7674584206371291693076) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 1008922875703066708) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648923) (lf 16912449612) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766869) (lf 108864805265478) (lf 139103053766869) (lf 139103053766869)) (node (lf 3178761) (lf 7748479277853414228004) (lf 3178761) (lf 3178761))) (node (node (lf 221207) (lf 4832362512) (lf 221207) (lf 221207)) (node (lf 1035945575865442498) (lf 1135020364117164108) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15503777959) (lf 7674476113383164837896) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 936857587298205766) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074183301) (lf 13087506460) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335497) (lf 117659019165736) (lf 101716168335497) (lf 101716168335497)) (node (lf 131956429430990) (lf 765688908842614796) (lf 131956429430990) (lf 131956429430990)) (node (lf 1135043461982863572) (lf 7674584201973245181964) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 13892706443) (lf 14631329882) (lf 13892706443) (lf 13892706443)) (node (lf 7583670289) (lf 102266258800686) (lf 7583670289) (lf 7583670289)) (node (lf 1843415) (lf 1044925280483532836) (lf 1843415) (lf 1843415)) (node (lf 17249050813) (lf 9002839851673342902292) (lf 17249050813) (lf 17249050813))) (node (node (lf 1515681) (lf 954848888546885648) (lf 1515681) (lf 1515681)) (node (lf 68723570860061) (lf 954863182198341686) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 127558315704424) (lf 778319) (lf 778319)) (node (lf 3473693) (lf 7748569349845961801764) (lf 3473693) (lf 3473693))) (node (node (lf 8191210140627507527822) (lf 116553870311440) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99739700883462732043010058) (lf 7896161339924160348238) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355549880488) (lf 6272631650169745866760) (lf 136355549880488) (lf 136355549880488)) (node (lf 3424599) (lf 1098993770953605202) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355901063) (lf 878301994170105896) (lf 13355901063) (lf 13355901063)) (node (lf 90068884532267570048622626) (lf 95662612267052) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 133604958691475) (lf 1044940126306500620) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577781943) (lf 7674674273965792755724) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570224147) (lf 116561319460928) (lf 5570224147) (lf 5570224147)) (node (lf 1089973376418857106) (lf 9150666020136072118318) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407855819) (lf 1004418176765280294) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056431) (lf 9002902902068126203924) (lf 2056431) (lf 2056431))) (node (node (lf 1286173) (lf 4832198672) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 954876376337989696) (lf 516151) (lf 516151)) (node (lf 9445746397716005126304) (lf 1004417079669555274) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162411) (lf 990899681301856294) (lf 3162411) (lf 3162411))) (node (node (lf 1400995) (lf 1080981565829988368) (lf 1400995) (lf 1400995)) (node (lf 1495245659191222346) (lf 9150666042126304673878) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 1966314) (lf 8117333079141820743688) (lf 1966314) (lf 1966314)) (node (lf 3162467) (lf 9003056057440805912656) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 8486322024707362447522) (lf 85766739329052) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8191291231262545068174) (lf 1004393985495842824) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17248952553) (lf 7674737322161552801800) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624254603) (lf 116561319460908) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 131948912050220) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 1004413777510744084) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712016057) (lf 8117504218126684389388) (lf 16712016057) (lf 16712016057))) (node (node (lf 117108525670547) (lf 123156241842252) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023593) (lf 622664) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555767837) (lf 1004423675128807474) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249018097) (lf 8560054952304818077732) (lf 17249018097) (lf 17249018097))) (node (node (lf 121508719763613) (lf 589840) (lf 121508719763613) (lf 121508719763613)) (node (lf 1630279) (lf 981902372551442504) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1044956066809110620) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 936856487249707068) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 13086818320) (lf 1409359877) (lf 1409359877)) (node (lf 2751766537) (lf 783718697226567720) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192781) (lf 1044940126038065160) (lf 62128917192781) (lf 62128917192781)) (node (lf 16309182643) (lf 6936642381429482881036) (lf 16309182643) (lf 16309182643))) (node (node (lf 81000834017453136196747268) (lf 954870335063883822) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7583686701) (lf 1008919572671741996) (lf 7583686701) (lf 7583686701)) (node (lf 12618104422856248573974) (lf 107764958658596) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 9002749779680795328532) (lf 2072701) (lf 2072701))) (node (node (lf 10134659209) (lf 1008923977362178134) (lf 10134659209) (lf 10134659209)) (node (lf 102816351084699) (lf 131955220676686) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218653) (lf 114362363281471) (lf 139103322218653) (lf 139103322218653)) (node (lf 3326217) (lf 891820489365307428) (lf 3326217) (lf 3326217))) (node (node (lf 1319055) (lf 117653516058640) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 1080980466318344268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 6051198663690790535176) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457359) (lf 1098987173883838534) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 107212853280796) (lf 1105927) (lf 1105927)) (node (lf 128105521160357) (lf 927833887450071080) (lf 128105521160357) (lf 128105521160357)) (node (lf 16107962577) (lf 107761535541260) (lf 16107962577) (lf 16107962577)) (node (lf 138555110105300) (lf 9002749775282748817420) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 927837190347636870) (lf 107214598144054) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7583834129) (lf 95662343979054) (lf 7583834129) (lf 7583834129)) (node (lf 2040021) (lf 860285396503117862) (lf 2040021) (lf 2040021)) (node (lf 16980353213) (lf 7674692292762348781588) (lf 16980353213) (lf 16980353213))) (node (node (lf 3959660571) (lf 783718697226534928) (lf 3959660571) (lf 3959660571)) (node (lf 68723570745373) (lf 8265096210403906191418) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827023) (lf 909835989198389318) (lf 1827023) (lf 1827023)) (node (lf 3440927) (lf 8117513238520078680100) (lf 3440927) (lf 3440927))) (node (node (lf 4362346513) (lf 131948912148496) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 9298167932724164952142) (lf 129207314800843) (lf 129207314800843)) (node (lf 1958123) (lf 7305649318299359805448) (lf 1958123) (lf 1958123)) (node (lf 3391835) (lf 7674755370644922777670) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40134926016521) (lf 107213658619944) (lf 40134926016521) (lf 40134926016521)) (node (lf 129205167055019) (lf 12214255660) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206034056162730178) (lf 860277698713649172) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528440393833) (lf 7674692288364302270476) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013707411) (lf 131954482479168) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796951) (lf 12482773050) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675162) (lf 1098969576328912934) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023647) (lf 8117504222524730900500) (lf 2023647) (lf 2023647))) (node (node (lf 33537319477261) (lf 131948911886352) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564847) (lf 1080980466318344256) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 1044957722653294666) (lf 876647) (lf 876647)) (node (lf 3211569) (lf 882808892466626602) (lf 3211569) (lf 3211569))) (node (node (lf 10773348923201055662114) (lf 1135026961187029008) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 44535523139655) (lf 105012756471820) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 9002812823478508863496) (lf 7584211023) (lf 7584211023)) (node (lf 3211625) (lf 9003056064037875679324) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 1008892084880998428) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 107761267105800) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 7748542312855034740744) (lf 1990771) (lf 1990771))) (node (node (lf 13624369291) (lf 123158389325868) (lf 13624369291) (lf 13624369291)) (node (lf 25841409253391) (lf 116553870278700) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832803989) (lf 1004418175557320724) (lf 14832803989) (lf 14832803989)) (node (lf 8389615675) (lf 9002956940865608237068) (lf 8389615675) (lf 8389615675))) (node (node (lf 954848892909928580) (lf 954876383787122766) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622825) (lf 15033172040) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556749) (lf 1004411580903374904) (lf 68725718556749) (lf 68725718556749)) (node (lf 3187075) (lf 882806693040685092) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730829) (lf 15033171984) (lf 121508719730829) (lf 121508719730829)) (node (lf 56630687883271) (lf 1008926169741606984) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040927463) (lf 1099005860212703327) (lf 16040927463) (lf 16040927463)) (node (lf 3424585) (lf 1098986073835339836) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483200005) (lf 117660831105040) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 954855485616783400) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750363153) (lf 666609717040283660) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727597867093) (lf 8117234002149041668108) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10470137994) (lf 1135014320159031342) (lf 10470137994) (lf 10470137994)) (node (lf 4362461201) (lf 1080980466318344236) (lf 4362461201) (lf 4362461201)) (node (lf 16577650887) (lf 1004411579561197604) (lf 16577650887) (lf 16577650887)) (node (lf 14020102025499227422780) (lf 8117333085738890510356) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1237129) (lf 1080983770423492698) (lf 1237129) (lf 1237129)) (node (lf 9224227824150619963546) (lf 123159664394326) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9298167940976811344028) (lf 115461875818578) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3293453) (lf 1044942876696182820) (lf 3293453) (lf 3293453))) (node (node (lf 1269903) (lf 138546787123216) (lf 1269903) (lf 1269903)) (node (lf 57729796874249) (lf 1080981565829988428) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803303) (lf 6936642379230459625480) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162451) (lf 1044946177378549834) (lf 3162451) (lf 3162451)))) (node (node (node (lf 79187223900077411688054791) (lf 963877533110681628) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1044936279962468516) (lf 8265069178910537269288) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 102158438020456222141603906) (lf 1004411577950584844) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986667575) (lf 6936741460621285212172) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957261) (lf 107214866481210) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 1008901980485582894) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 860290894061338662) (lf 51133398278219) (lf 51133398278219)) (node (lf 974959) (lf 891820488291565588) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 927833887449874448) (lf 10537361547) (lf 10537361547)) (node (lf 16912982202) (lf 116553870278720) (lf 16912982202) (lf 16912982202)) (node (lf 12987084341976450695200) (lf 945864786217418822) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195173) (lf 9003001990056021557284) (lf 3195173) (lf 3195173))) (node (node (lf 15100813469) (lf 1008919572671741968) (lf 15100813469) (lf 15100813469)) (node (lf 981897982089117834) (lf 8855446078252865290324) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943819) (lf 8117306057544056471560) (lf 16040943819) (lf 16040943819)) (node (lf 3277149) (lf 8560235114981610897478) (lf 3277149) (lf 3277149)))) (node (node (node (lf 9740205152083120300038) (lf 981891932425502760) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1053944578863022218) (lf 622636) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206034056095482002) (lf 1004393986301149204) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554793) (lf 9002857861673805905932) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013756563) (lf 113262784528456) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 131953878499386) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555817045) (lf 122608701227050) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445859000902036996286) (lf 8560280123490093989908) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569869) (lf 95661806960656) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 1135039055815114816) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 990906273606893648) (lf 1925351) (lf 1925351)) (node (lf 3227955) (lf 1044942877098836010) (lf 3227955) (lf 3227955))) (node (node (lf 11275640994) (lf 1135039055815114768) (lf 11275640994) (lf 11275640994)) (node (lf 100949364644900102929432590) (lf 105015709261880) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 882808890184925192) (lf 16175194319) (lf 16175194319)) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 107213658325008) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 981870486714155036) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523155985) (lf 909801897895477256) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577896691) (lf 8117504215927661133832) (lf 16577896691) (lf 16577896691))) (node (node (lf 42333143932939) (lf 11678277678) (lf 42333143932939) (lf 42333143932939)) (node (lf 855780147877691534) (lf 113254932774956) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206597) (lf 1044940126843371540) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599003) (lf 6789140490831622602772) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237127) (lf 1008919579315667022) (lf 1237127) (lf 1237127)) (node (lf 33539064487963) (lf 14362001484) (lf 33539064487963) (lf 33539064487963)) (node (lf 105180088500219139439820828) (lf 122608701374524) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3285391) (lf 882808892063973412) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939724) (lf 100060390408208) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821732469624815622) (lf 963883575726948428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 6272523563778688778248) (lf 16040911047) (lf 16040911047)) (node (lf 3244363) (lf 8560280145480326545468) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 131954482479120) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999369) (lf 100066832859176) (lf 57728185999369) (lf 57728185999369)) (node (lf 101553310987325458780586000) (lf 1004392886252634124) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13724936101522781798484) (lf 6789140486433576091660) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1140973575) (lf 1597516) (lf 1140973575) (lf 1140973575)) (node (lf 3020234769) (lf 1135026961187029036) (lf 3020234769) (lf 3020234769)) (node (lf 15101255893) (lf 1004418176631062564) (lf 15101255893) (lf 15101255893)) (node (lf 16980598973) (lf 7453313349478921994260) (lf 16980598973) (lf 16980598973))) (node (node (lf 12416360585) (lf 1135030262339436640) (lf 12416360585) (lf 12416360585)) (node (lf 35738222026781) (lf 138553095848026) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 120959433171036) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 7748542328248197529636) (lf 3293461) (lf 3293461))) (node (node (lf 1564823) (lf 123151745351696) (lf 1564823) (lf 1564823)) (node (lf 50033081294923) (lf 1135026961187029068) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355549880550) (lf 7674512142180183867400) (lf 136355549880550) (lf 136355549880550)) (node (lf 3293523) (lf 1044949475913433168) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355786375) (lf 1135014318951071772) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962452104) (lf 8265105207707556298792) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 102158438020456222074355730) (lf 936825694683004940) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130743) (lf 7748398199865981878284) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 1135014320964337722) (lf 1543675923) (lf 1543675923)) (node (lf 133603213631667) (lf 95662612480046) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439179) (lf 1004411579695415334) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105583) (lf 990899680093896724) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 360464) (lf 14698111123) (lf 14698111123)) (node (lf 16912982172) (lf 138546787188800) (lf 16912982172) (lf 16912982172)) (node (lf 17248821469) (lf 1044943978019749958) (lf 17248821469) (lf 17248821469)) (node (lf 3326245) (lf 8117414160427787976742) (lf 3326245) (lf 3326245))) (node (node (lf 352291) (lf 1080980466318344208) (lf 352291) (lf 352291)) (node (lf 51132727140427) (lf 8855419057754612645974) (lf 51132727140427) (lf 51132727140427)) (node (lf 15772246187) (lf 6936723444023752441864) (lf 15772246187) (lf 15772246187)) (node (lf 3440993) (lf 8117513259410799607882) (lf 3440993) (lf 3440993)))) (node (node (node (lf 92368171745412) (lf 107214061027372) (lf 92368171745412) (lf 92368171745412)) (node (lf 3020251149) (lf 15033172012) (lf 3020251149) (lf 3020251149)) (node (lf 64327135158293) (lf 1004406080929234964) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130745) (lf 945863683283238924) (lf 16712130745) (lf 16712130745))) (node (node (lf 1220629) (lf 123156241842248) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 13825065024) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398294605) (lf 1098971775352168490) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658034801) (lf 7748380198661611896868) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386186389) (lf 963865983540641808) (lf 103914386186389) (lf 103914386186389)) (node (lf 1614019) (lf 119852807848008) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 990907373118521426) (lf 1925315) (lf 1925315)) (node (lf 3277113) (lf 936856486981271608) (lf 3277113) (lf 3277113))) (node (node (lf 30239724216359) (lf 1008892084880769052) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967751) (lf 120959097626716) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911055) (lf 9002857859474782650376) (lf 16040911055) (lf 16040911055)) (lf 3309941))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 127005338443943) (lf 119857237147676) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717199) (lf 1004384089891045384) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584161873) (lf 1044942874817134600) (lf 7584161873) (lf 7584161873))) (node (node (lf 9597722763) (lf 13086818348) (lf 9597722763) (lf 9597722763)) (node (lf 3020201997) (lf 5100797996) (lf 3020201997) (lf 3020201997)) (node (lf 14295916693) (lf 1004411578487455764) (lf 14295916693) (lf 14295916693)) (node (lf 17249018089) (lf 8117459182130410602508) (lf 17249018089) (lf 17249018089))) (node (node (lf 10182981046450943836164) (lf 117658683621452) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515577) (lf 16107044928) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 909832140035276850) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050873) (lf 882798996459175972) (lf 17249050873) (lf 17249050873))) (node (node (lf 88521223348365) (lf 12214255632) (lf 88521223348365) (lf 88521223348365)) (node (lf 13222035588) (lf 1008919572671742024) (lf 13222035588) (lf 13222035588)) (node (lf 7852597349) (lf 1098993765584724050) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 8117504242315940200504) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 107214597963792) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 8265123215508996046876) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750395977) (lf 990896930509520904) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 9003056017858387312648) (lf 16577880243) (lf 16577880243))) (node (node (lf 42334217805837) (lf 107214061240366) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154485289) (lf 954876376337989676) (lf 3154485289) (lf 3154485289)) (node (lf 1761367) (lf 1004393987374891044) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 7748371182666264117268) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 1008922877850550356) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393267) (lf 117661569302606) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733455517) (lf 122608835657798) (lf 121510733455517) (lf 121510733455517)) (node (lf 3211529) (lf 8117414159328276348964) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614215221262) (lf 5100797968) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 963883583311200390) (lf 963886874261880908) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870068535266164902) (lf 7748263089678137262088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457357) (lf 945864786552963142) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221666949) (lf 878301993364799516) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160359) (lf 123156577386536) (lf 128105521160359) (lf 128105521160359)) (node (lf 15034097870) (lf 860285394758287372) (lf 15034097870) (lf 15034097870)) (node (lf 138555110105330) (lf 7748371178268217606156) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 11745222791) (lf 15033983072) (lf 11745222791) (lf 11745222791)) (node (lf 4362412049) (lf 11677466670) (lf 4362412049) (lf 4362412049)) (node (lf 2040023) (lf 1044957720103157796) (lf 2040023) (lf 2040023)) (node (lf 16980549853) (lf 882808890990231572) (lf 16980549853) (lf 16980549853))) (node (node (lf 1515657) (lf 1008892084880637968) (lf 1515657) (lf 1515657)) (node (lf 35738221912093) (lf 100060658991158) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843423) (lf 134153573490804) (lf 1843423) (lf 1843423)) (node (lf 3490077) (lf 8117504231320823922724) (lf 3490077) (lf 3490077))) (node (node (lf 2214830097) (lf 117653516156944) (lf 2214830097) (lf 2214830097)) (node (lf 99740291179273090748661770) (lf 8265096221399022469198) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 6789140484234552836104) (lf 1925227) (lf 1925227)) (node (lf 3473751) (lf 1044956072983199836) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13356032135) (lf 878304193193394216) (lf 13356032135) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 1008901980485435436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361377491) (lf 1044912086343999500) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 882808890453360652) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 117660831105088) (lf 5570453523) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 9298239972726016966702) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410684874907) (lf 1004423674323501094) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056415) (lf 7748542319452104507412) (lf 2056415) (lf 2056415))) (node (node (lf 15944730714125) (lf 5100634128) (lf 15944730714125) (lf 15944730714125)) (node (lf 516143) (lf 1008919572671742016) (lf 516143) (lf 516143)) (node (lf 843877) (lf 945866978798223434) (lf 843877) (lf 843877)) (node (lf 3195179) (lf 1044942876830400550) (lf 3195179) (lf 3195179))) (node (node (lf 1466531) (lf 1117010363385823248) (lf 1466531) (lf 1466531)) (node (lf 12249052440094493458444) (lf 9298239994716249522262) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2064618) (lf 8560054936911655288840) (lf 2064618) (lf 2064618)) (node (lf 3309923) (lf 8560280157574954451026) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 954848888547180572) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125297806) (lf 860280996443275272) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175145169) (lf 7748524298456525225992) (lf 16175145169) (lf 16175145169))) (node (node (lf 11476787339) (lf 117660831105068) (lf 11476787339) (lf 11476787339)) (node (lf 3154468903) (lf 136347495432236) (lf 3154468903) (lf 3154468903)) (node (lf 134704470319253) (lf 936853735786283028) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445854497302812360888) (lf 8560226075896518934540) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537312389) (lf 123158389325900) (lf 10537312389) (lf 10537312389)) (node (lf 1405189058262908968) (lf 13825065032) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 68725987057741) (lf 107764958822456) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249018081) (lf 6936777502612443775012) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386137229) (lf 622608) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834058006599) (lf 1008923970718318664) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 1044957723861254236) (lf 7047274567) (lf 7047274567)) (node (lf 3211591) (lf 945863686504464444) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 13086851088) (lf 2483101701) (lf 2483101701)) (node (lf 7046766629) (lf 11274649640) (lf 7046766629) (lf 7046766629)) (node (lf 53331750395921) (lf 1098953083654496264) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 882786900220477452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85771370446980) (lf 981891932828155950) (lf 85771370446980) (lf 85771370446980)) (node (lf 4362461225) (lf 1117005965339246636) (lf 4362461225) (lf 4362461225)) (node (lf 14430134471) (lf 107763146154020) (lf 14430134471) (lf 14430134471)) (node (lf 68727732084797) (lf 882796796362145812) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12416376981) (lf 1080981571400237142) (lf 12416376981) (lf 12416376981)) (node (lf 138001260109995) (lf 119860995244116) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053717661) (lf 114362364190800) (lf 139103053717661) (lf 139103053717661)) (node (lf 3178765) (lf 909834887874822180) (lf 3178765) (lf 3178765))) (node (node (lf 1564833) (lf 123151745286160) (lf 1564833) (lf 1564833)) (node (lf 57729796874311) (lf 1135023662652096588) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487820840) (lf 6272559592575707807752) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211601) (lf 936859786321461322) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2617319431) (lf 107212853313564) (lf 2617319431) (lf 2617319431)) (node (lf 128104447385737) (lf 1008898681950699560) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728595) (lf 122608700981260) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 6936723446222775697420) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 927848737836482614) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161132335144) (lf 95662612414510) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 2040033) (lf 1004400584578973734) (lf 2040033) (lf 2040033)) (node (lf 9445872513900345000124) (lf 7748479269057321205780) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107144219) (lf 11274616848) (lf 6107144219) (lf 6107144219)) (node (lf 11658900736126696652828) (lf 8265105217603160948794) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1843297) (lf 1004413780866187334) (lf 1843297) (lf 1843297)) (node (lf 3473695) (lf 8560235096289913225252) (lf 3473695) (lf 3473695))) (node (node (lf 6509830161) (lf 138546787221520) (lf 6509830161) (lf 6509830161)) (node (lf 120410416439435) (lf 8265105231896812109908) (lf 120410416439435) (lf 120410416439435)) (node (lf 2056427) (lf 7453223270889304653832) (lf 2056427) (lf 2056427)) (node (lf 3473755) (lf 7748542346939895201862) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740061023700435124228) (lf 927848736896958504) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 837765199679471754) (lf 12482723884) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8043744303020015894674) (lf 738671709124853780) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926621122665) (lf 7748479264659274694668) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161191059) (lf 136352529055808) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 12482838586) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 1099000915765919782) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023615) (lf 8560226080294565445652) (lf 2023615) (lf 2023615))) (node (node (lf 33537050976269) (lf 136347495268368) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575929) (lf 1080981565829988416) (lf 4362575929) (lf 4362575929)) (node (lf 942183) (lf 1098989367538212938) (lf 942183) (lf 942183)) (node (lf 3244337) (lf 7674692304856976687146) (lf 3244337) (lf 3244337))) (node (node (lf 88255274378863047984037892) (lf 1080987063388209168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 61028331806791) (lf 122606687084582) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449731119) (lf 882806691161636872) (lf 7449731119) (lf 7449731119)) (lf 3260777)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 1134992876326420508) (lf 2751782949) (lf 2751782949)) (node (lf 44535523156041) (lf 122608700948488) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679251) (lf 8560199052099731406856) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624500363) (lf 136350381572140) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 119852807815212) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416773) (lf 990873288056496148) (lf 16443416773) (lf 16443416773)) (node (lf 8255135803) (lf 8560280119092047478796) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 963883583041880142) (lf 1237015) (lf 1237015)) (node (lf 136351858475176) (lf 16912449608) (lf 136351858475176) (lf 136351858475176)) (node (lf 51132995575837) (lf 1098979471933562936) (lf 51132995575837) (lf 51132995575837)) (node (lf 3219847) (lf 7674674287159932289060) (lf 3219847) (lf 3219847))) (node (node (lf 6936696433977169445004) (lf 16107044880) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217821735768226848834) (lf 1080987063388209224) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577798375) (lf 1099005867393450088) (lf 16577798375) (lf 16577798375)) (node (lf 3457353) (lf 8117477222917199183932) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9463472261) (lf 119859854393360) (lf 9463472261) (lf 9463472261)) (node (lf 3825541129) (lf 1008898681950535720) (lf 3825541129) (lf 3825541129)) (node (lf 62127843385361) (lf 1004384090159480844) (lf 62127843385361) (lf 62127843385361)) (node (lf 13724936103172250681444) (lf 8559955859918876213260) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 85771370446980) (lf 1335360) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583834159) (lf 1135023662652096556) (lf 7583834159) (lf 7583834159)) (node (lf 14430036119) (lf 909832139095752740) (lf 14430036119) (lf 14430036119)) (node (lf 16980599029) (lf 8117369114535909539860) (lf 16980599029) (lf 16980599029))) (node (node (lf 1515671) (lf 1135026965952036954) (lf 1515671) (lf 1515671)) (node (lf 9224227823600260169882) (lf 131955757547606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520860) (lf 115461875032146) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3457297) (lf 7674737337554715590692) (lf 3457297) (lf 3457297))) (node (node (lf 1564827) (lf 5100863504) (lf 1564827) (lf 1564827)) (node (lf 12101532530700077023240) (lf 1117010363385823308) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 132506789404841) (lf 882786899952041992) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195219) (lf 1098989372907094090) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9597689991) (lf 981891931620196380) (lf 9597689991) (lf 9597689991)) (node (lf 1044928033423917192) (lf 8265096200508301541416) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102157552558725185994768402) (lf 909832137485139980) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130803) (lf 882798994848563212) (lf 16712130803) (lf 16712130803))) (node (node (lf 5435957257) (lf 927848738104918074) (lf 5435957257) (lf 5435957257)) (node (lf 11289920813158002606098) (lf 1080959575597252654) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 67626072694859) (lf 107764958674982) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138689183988937637950) (lf 909834886801080340) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 1008898681950502928) (lf 12550643867) (lf 12550643867)) (node (lf 138551150198940) (lf 123151745351744) (lf 138551150198940) (lf 138551150198940)) (node (lf 106390194929471084095471648) (lf 1004418178912763974) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227941) (lf 9003056033251550101540) (lf 3227941) (lf 3227941))) (node (node (lf 1843361) (lf 963886874261880848) (lf 1843361) (lf 1843361)) (node (lf 1053955576127045770) (lf 9150593983432754987092) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943787) (lf 8560027915313891016712) (lf 16040943787) (lf 16040943787)) (node (lf 3318163) (lf 9003056051943247773766) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152083120300036) (lf 1008913530189774888) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8633913991695749628042) (lf 13825065004) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1744981) (lf 860280997248581652) (lf 1744981) (lf 1744981)) (node (lf 16712130805) (lf 891820487754694668) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161240211) (lf 116561319460936) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 138550948364346) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817037) (lf 891817740988891178) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658067577) (lf 9003056024455457079316) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280084) (lf 95662343831568) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 113254932774984) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1004423677142073424) (lf 1990887) (lf 1990887)) (node (lf 3326259) (lf 945863685833375794) (lf 3326259) (lf 3326259))) (node (node (lf 92370051022980) (lf 10469343260) (lf 92370051022980) (lf 92370051022980)) (node (lf 114912858300615) (lf 105015977697340) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194287) (lf 7674692286165279014920) (lf 16175194287) (lf 16175194287)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 13086588944) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 1008892084881031196) (lf 3825541159) (lf 3825541159)) (node (lf 53331750412361) (lf 936823495659749384) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846332147) (lf 9002947931467330224136) (lf 16846332147) (lf 16846332147))) (node (node (lf 42334217674763) (lf 13087653934) (lf 42334217674763) (lf 42334217674763)) (node (lf 1071961176664260774) (lf 116553870311468) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330671253) (lf 1044916484390510612) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980598971) (lf 6936714443421567451156) (lf 16980598971) (lf 16980598971))) (node (node (lf 1499287) (lf 1080977173353726030) (lf 1499287) (lf 1499287)) (node (lf 94905178124558541550665754) (lf 14630469708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890978005) (lf 1004411581171810364) (lf 123709890978005) (lf 123709890978005)) (node (lf 3293443) (lf 7305757420083579682852) (lf 3293443) (lf 3293443))) (node (node (lf 8117414155484147122316) (lf 100060658843664) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768159698950) (lf 981897974504865868) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 6789032397843495747592) (lf 16040911015) (lf 16040911015)) (node (lf 3260747) (lf 9003002003250161090620) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000375941) (lf 136352529055760) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335525) (lf 11274813480) (lf 101716168335525) (lf 101716168335525)) (node (lf 101553901283135817486237712) (lf 860278797688422412) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13724936103172250566740) (lf 6936714439023520940044) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5301739535) (lf 13826023502) (lf 5301739535) (lf 5301739535)) (node (lf 7583670313) (lf 1080987063388209196) (lf 7583670313) (lf 7583670313)) (node (lf 16711868629) (lf 990896932388569124) (lf 16711868629) (lf 16711868629)) (node (lf 17249050869) (lf 7674674278363839266836) (lf 17249050869) (lf 17249050869))) (node (node (lf 1220745) (lf 1135030264486920288) (lf 1220745) (lf 1220745)) (node (lf 68723839311931) (lf 131956428636256) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 122610312052828) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 8117477209723059650596) (lf 3326229) (lf 3326229))) (node (node (lf 1826967) (lf 131948912115728) (lf 1826967) (lf 1826967)) (node (lf 58829174317131) (lf 1080987063388209228) (lf 58829174317131) (lf 58829174317131)) (node (lf 1117024664621465768) (lf 8117233999950018412552) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3342675) (lf 1098992671441977424) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208351879) (lf 92369915838504) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 9298167911833444024360) (lf 1400875) (lf 1400875)) (node (lf 120410953392339) (lf 1004417075508805644) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880279) (lf 8560054939110678544396) (lf 16577880279) (lf 16577880279))) (node (node (lf 1812111379) (lf 13086818368) (lf 1812111379) (lf 1812111379)) (node (lf 837769598262853778) (lf 8855392014166615818286) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003542139091) (lf 1004413778718703654) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105567) (lf 1044942875622440980) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 100059182366736) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 113254932774976) (lf 1564735) (lf 1564735)) (node (lf 15101304993) (lf 1098987168514957382) (lf 15101304993) (lf 15101304993)) (node (lf 3162407) (lf 8560136018197622521894) (lf 3162407) (lf 3162407))) (node (node (lf 417827) (lf 1135023662652096528) (lf 417827) (lf 417827)) (node (lf 44535388921869) (lf 9150566962934502342742) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980517099) (lf 882796795556839432) (lf 16980517099) (lf 16980517099)) (node (lf 3473761) (lf 8560235117180634153034) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1138699) (lf 1597484) (lf 1138699) (lf 1138699)) (node (lf 33538124898341) (lf 16107044908) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045589) (lf 107764958527508) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956283625) (lf 990899679557025804) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1243008891726479364) (lf 123158389325896) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 7010591510958326464662) (lf 14227767360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605909) (lf 107764958773298) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034785) (lf 8117315080136474017828) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572230805) (lf 1008901980485435408) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630403) (lf 123151745384520) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1004423677276291154) (lf 1925283) (lf 1925283)) (node (lf 3359035) (lf 945863686236028984) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120685952419553314) (lf 102265050841116) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 114912858267791) (lf 127556167467103) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911023) (lf 891820487486259208) (lf 16040911023) (lf 16040911023)) (lf 3342709))))) (node (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 127005875314855) (lf 123155772080156) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532684431) (lf 860277697908342792) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194345) (lf 1098986070345678856) (lf 16175194345) (lf 16175194345))) (node (node (lf 10403029131) (lf 13086851116) (lf 10403029131) (lf 10403029131)) (node (lf 4094009357) (lf 116553870213164) (lf 4094009357) (lf 4094009357)) (node (lf 121510330785989) (lf 909832138022010900) (lf 121510330785989) (lf 121510330785989)) (node (lf 141303956185273) (lf 7748542315054057996300) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1243039678521843716) (lf 117660831105100) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 66524816023607) (lf 16643981376) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555767885) (lf 945860937054306354) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249050865) (lf 7305676355290286866468) (lf 17249050865) (lf 17249050865))) (node (node (lf 103914654638221) (lf 12482723856) (lf 103914654638221) (lf 103914654638221)) (node (lf 116561454579844) (lf 963886874261880904) (lf 116561454579844) (lf 116561454579844)) (node (lf 7047258149) (lf 1099000918718709842) (lf 7047258149) (lf 7047258149)) (node (lf 3506497) (lf 891820490975920188) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 107214866432016) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 9298140883638609985564) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843418185) (lf 990866691188293640) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846315731) (lf 6051198665889813790732) (lf 16846315731) (lf 16846315731))) (node (node (lf 80999653353768227677749252) (lf 107214061273134) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362461229) (lf 963883575726948396) (lf 4362461229) (lf 4362461229)) (node (lf 12618104422856248672326) (lf 860280998322323492) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846119099) (lf 8117306064141126238228) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 1080980471888609364) (lf 14429642887) (lf 14429642887)) (node (lf 103916399583387) (lf 119860592590926) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 111063828521034) (lf 139103053766813) (lf 139103053766813)) (node (lf 3227913) (lf 8560136017098110894116) (lf 3227913) (lf 3227913))) (node (node (lf 1319067) (lf 113254932676624) (lf 1319067) (lf 1319067)) (node (lf 1035941177349128326) (lf 981901273039798348) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908841) (lf 8117197971152999383048) (lf 1908841) (lf 1908841)) (node (lf 3359055) (lf 990900782826750022) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221798021) (lf 878304192388087836) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402121) (lf 7896026211044618059816) (lf 128104447402121) (lf 128104447402121)) (node (lf 16107839694) (lf 860288693293219852) (lf 16107839694) (lf 16107839694)) (node (lf 136355885498580) (lf 8117306059743079727116) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 13892706439) (lf 16107724912) (lf 13892706439) (lf 13892706439)) (node (lf 7583834153) (lf 11677532206) (lf 7583834153) (lf 7583834153)) (node (lf 16711950549) (lf 1098968476817285156) (lf 16711950549) (lf 16711950549)) (node (lf 16980549821) (lf 7305757411287486660628) (lf 16980549821) (lf 16980549821))) (node (node (lf 828750302433935496) (lf 1134992876326060048) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 68723839311917) (lf 8265096208204882935862) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827035) (lf 134153572876383) (lf 1827035) (lf 1827035)) (node (lf 3522845) (lf 8560226089090658467876) (lf 3522845) (lf 3522845))) (node (node (lf 4362346525) (lf 119852807847952) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233316286277107722) (lf 8265105228598277226574) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449960491) (lf 6936714436824497684488) (lf 7449960491) (lf 7449960491)) (node (lf 3490135) (lf 1098999268511744092) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7305658333200028598407) (lf 107213658521640) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 1080959575597105196) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410953375891) (lf 1044957718492545036) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 7305757406889440149516) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10134659219) (lf 119859854393408) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 12214337590) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1044940128051331110) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056383) (lf 8117477200926966628372) (lf 2056383) (lf 2056383))) (node (node (lf 33537051025421) (lf 116553870049296) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564859) (lf 963886874261880896) (lf 1564859) (lf 1564859)) (node (lf 876645) (lf 1004423676739420234) (lf 876645) (lf 876645)) (node (lf 3244331) (lf 1098986072358944806) (lf 3244331) (lf 3244331))) (node (node (lf 1351717) (lf 1135024762163740688) (lf 1351717) (lf 1351717)) (node (lf 1495245659191222284) (lf 8855446081551400173658) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 2064624) (lf 9002776794681489833992) (lf 2064624) (lf 2064624)) (node (lf 3342691) (lf 9003002015344788996178) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 85767007830044) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125265038) (lf 860285394489851912) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17248952529) (lf 8117459179931387346952) (lf 17248952529) (lf 17248952529))) (node (node (lf 13624270987) (lf 119859854393388) (lf 13624270987) (lf 13624270987)) (node (lf 7449468971) (lf 5100863532) (lf 7449468971) (lf 7449468971)) (node (lf 14832804037) (lf 936830092729516052) (lf 14832804037) (lf 14832804037)) (node (lf 2056315) (lf 8117513225325939146764) (lf 2056315) (lf 2056315))) (node (node (lf 14295474325) (lf 131952334995532) (lf 14295474325) (lf 14295474325)) (node (lf 12416639145) (lf 14227767368) (lf 12416639145) (lf 12416639145)) (node (lf 53332555702301) (lf 107764488331320) (lf 53332555702301) (lf 53332555702301)) (node (lf 17248952545) (lf 7748434241857140441124) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506572181645) (lf 13825064976) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687899719) (lf 1117010363385823304) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274535) (lf 1098999263142862940) (lf 7047274535) (lf 7047274535)) (node (lf 3227975) (lf 990899682778251324) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 113262784528400) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 92363272060968) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843418129) (lf 1099000913752653832) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007157) (lf 7674512144379207122956) (lf 2007157) (lf 2007157))) (node (node (lf 85771370446980) (lf 1080971124630487086) (lf 85771370446980) (lf 85771370446980)) (node (lf 3154452497) (lf 1135020364117164076) (lf 3154452497) (lf 3154452497)) (node (lf 16577650899) (lf 122608701177892) (lf 16577650899) (lf 16577650899)) (node (lf 68727329235005) (lf 8117315071340380995604) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237141) (lf 1008926174237950042) (lf 1237141) (lf 1237141)) (node (lf 9224227824150620029098) (lf 123159530176596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232520916) (lf 114362363404368) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3244301) (lf 936856485639094308) (lf 3244301) (lf 3244301))) (node (node (lf 1826977) (lf 131948912050192) (lf 1826977) (lf 1826977)) (node (lf 44535120453641) (lf 981902372551442508) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807456308923179341512744) (lf 6567707497755597504520) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244369) (lf 945866985576218698) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4764803079) (lf 927848736091652124) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160329) (lf 1080956277062369320) (lf 128105521160329) (lf 128105521160329)) (node (lf 50033618231379) (lf 891817738975625228) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 8117315066942334484492) (lf 8121147479) (lf 8121147479))) (node (node (lf 44531361882121) (lf 954870335600754742) (lf 44531361882121) (lf 44531361882121)) (node (lf 11216124825265393434640) (lf 954858784151830574) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 136354475983060) (lf 860288695038050342) (lf 136354475983060) (lf 136354475983060)) (node (lf 1056879) (lf 8117414150532183326740) (lf 1056879) (lf 1056879))) (node (node (lf 6107389979) (lf 92363272028176) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021021) (lf 5100863552) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450695248) (lf 936857580520210502) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3490079) (lf 9002956954059747770404) (lf 3490079) (lf 3490079))) (node (node (lf 6510092321) (lf 954876376337989648) (lf 6510092321) (lf 6510092321)) (node (lf 129206509461643) (lf 8855401042256591503444) (lf 129206509461643) (lf 129206509461643)) (node (lf 1925323) (lf 7674584199774221926408) (lf 1925323) (lf 1925323)) (node (lf 3490139) (lf 7748569368537659473990) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79791760605864921497911300) (lf 954870334661230632) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053944579064422562) (lf 524332) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8929188018558074372242) (lf 1004392886789505044) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306077753) (lf 8117414146134136815628) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013723795) (lf 138551552344128) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 12482871354) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 107764958707754) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 9002947938064399990804) (lf 1958111) (lf 1958111))) (node (node (lf 51129237020685) (lf 138546786959376) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362543137) (lf 1080987063388209216) (lf 4362543137) (lf 4362543137)) (node (lf 942187) (lf 945870277333106768) (lf 942187) (lf 942187)) (node (lf 3162419) (lf 891820489767960618) (lf 3162419) (lf 3162419))) (node (node (lf 10773348921001831055364) (lf 1135030259721961488) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 61028197556295) (lf 105014769737770) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 7674674271766769500168) (lf 16175194347) (lf 16175194347)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 954848888547278876) (lf 31338833174565) (lf 31338833174565)) (node (lf 53331750412365) (lf 1004411577682149384) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679219) (lf 9002920909869565952008) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 136352529055788) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 123151745351724) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295802005) (lf 990873288258060308) (lf 14295802005) (lf 14295802005)) (node (lf 16980599027) (lf 9003001976861882023948) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 981897981551394894) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 13825065036) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 107764958855228) (lf 68725718556701) (lf 68725718556701)) (node (lf 3227907) (lf 7748461263454904713252) (lf 3227907) (lf 3227907))) (node (node (lf 8117288054694580748428) (lf 16643981328) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98530627489893313900199942) (lf 1135030259721961544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257863) (lf 5460866824533992112136) (lf 15638257863) (lf 15638257863)) (node (lf 3162443) (lf 8117504244514963456060) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 123156241842192) (lf 10000343173) (lf 10000343173)) (node (lf 7046897705) (lf 1080956277062205480) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192721) (lf 860277698176778252) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724936103172250681428) (lf 9002677717688710758412) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10470137988) (lf 1597504) (lf 10470137988) (lf 10470137988)) (node (lf 7583686673) (lf 1008923970718318636) (lf 7583686673) (lf 7583686673)) (node (lf 16577650839) (lf 909817291058266148) (lf 16577650839) (lf 16577650839)) (node (lf 139105067245789) (lf 882806691966943252) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10805747849) (lf 1080987066810892384) (lf 10805747849) (lf 10805747849)) (node (lf 1548349) (lf 123159932829786) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703452) (lf 122609640964178) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3178773) (lf 8560181053094384680996) (lf 3178773) (lf 3178773))) (node (node (lf 1826971) (lf 113254932742160) (lf 1826971) (lf 1826971)) (node (lf 1477237857751474184) (lf 1135024762163740748) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 136904835915945) (lf 7305577260705321746440) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227987) (lf 945870284111102032) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10134560903) (lf 1008913529384468508) (lf 10134560903) (lf 10134560903)) (node (lf 8560118005452542083208) (lf 9150539916047970631720) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 102158438002440724053245970) (lf 909804096918732812) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130791) (lf 7305676342096147333132) (lf 16712130791) (lf 16712130791))) (node (node (lf 82209907356971112272592904) (lf 981891933633462330) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11289920815357025861650) (lf 1116988373153087534) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357961242) (lf 107763280371750) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105595) (lf 936856484565352468) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 1080956277062172688) (lf 14698127515) (lf 14698127515)) (node (lf 138551150198940) (lf 131948912115776) (lf 138551150198940) (lf 138551150198940)) (node (lf 12987084341976450596896) (lf 990900782491205702) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3260709) (lf 882806693174902822) (lf 3260709) (lf 3260709))) (node (node (lf 303139) (lf 981901273039798288) (lf 303139) (lf 303139)) (node (lf 1053962173196812426) (lf 9298167936022699835476) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250187) (lf 9002749773083725561864) (lf 16846250187) (lf 16846250187)) (node (lf 3375457) (lf 7748569370736682729546) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11342520455) (lf 1080971124227833896) (lf 11342520455) (lf 11342520455)) (node (lf 3020251173) (lf 14227767340) (lf 3020251173) (lf 3020251173)) (node (lf 64327672045651) (lf 765693306889125908) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130793) (lf 909834886264209420) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161436819) (lf 117660831105096) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 589888) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 909832139498405930) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067553) (lf 6789149506826970382372) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280076) (lf 95662612267024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 116553870311496) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1044949469739343952) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 891820490707484728) (lf 3424567) (lf 3424567))) (node (node (lf 11074289796) (lf 85766202294300) (lf 11074289796) (lf 11074289796)) (node (lf 131405666967755) (lf 13154902111) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943823) (lf 8117414143935113560072) (lf 16040943823) (lf 16040943823)) (lf 3178869)))) (node (node (node (node (lf 1597579) (lf 107214061027344) (lf 1597579) (lf 1597579)) (node (lf 2751782921) (lf 1134992876326453276) (lf 2751782921) (lf 2751782921)) (node (lf 62127843434569) (lf 945860934235734024) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662547) (lf 8117513223126915891208) (lf 16443662547) (lf 16443662547))) (node (node (lf 24740957921293) (lf 878301994572759086) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664260750) (lf 119852807847980) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007206549) (lf 1044957719029415956) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315739) (lf 882795696850501652) (lf 16846315739) (lf 16846315739))) (node (node (lf 1761431) (lf 1135020368882270286) (lf 1761431) (lf 1761431)) (node (lf 94905178124558541550600218) (lf 15033172044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218715) (lf 1098981670956818492) (lf 139103322218715) (lf 139103322218715)) (node (lf 3350935) (lf 7453331372673524531236) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615890572) (lf 954863182198259728) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127008023109831) (lf 1008919572671742028) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 6936606350433440595976) (lf 16577781959) (lf 16577781959)) (node (lf 3342667) (lf 9003056046445689634876) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074117765) (lf 107212853051420) (lf 11074117765) (lf 11074117765)) (node (lf 92919941079177) (lf 11274911784) (lf 92919941079177) (lf 92919941079177)) (node (lf 101553901350691461298487312) (lf 1004393985764278284) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 139104933028083) (lf 882795696313630732) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301985295) (lf 14228676692) (lf 5301985295) (lf 5301985295)) (node (lf 4362444817) (lf 1135030259721961516) (lf 4362444817) (lf 4362444817)) (node (lf 1761493) (lf 990882084351082532) (lf 1761493) (lf 1761493)) (node (lf 141304224719069) (lf 8117396136133673811988) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1515669) (lf 10469212176) (lf 1515669) (lf 1515669)) (node (lf 33539064438813) (lf 138553498501216) (lf 33539064438813) (lf 33539064438813)) (node (lf 778331) (lf 127556503724136) (lf 778331) (lf 778331)) (node (lf 3375389) (lf 8560199067492894195748) (lf 3375389) (lf 3375389))) (node (node (lf 1564815) (lf 136347495497744) (lf 1564815) (lf 1564815)) (node (lf 58829979623499) (lf 1135030259721961548) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957033582760) (lf 9002677715489687502856) (lf 131957033582760) (lf 131957033582760)) (node (lf 3359063) (lf 990907379896516690) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355835527) (lf 107213658357800) (lf 13355835527) (lf 13355835527)) (node (lf 32438747504683) (lf 11677319212) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605092925651) (lf 945832893937762316) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880247) (lf 7748434228663000907788) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 13086851136) (lf 3422724115) (lf 3422724115)) (node (lf 1089973376620322978) (lf 8855401021365870575662) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139083) (lf 1004417077253636134) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105535) (lf 1098986071150985236) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 102258474057744) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 116553870311488) (lf 532543) (lf 532543)) (node (lf 17248821457) (lf 1099000917913403462) (lf 17248821457) (lf 17248821457)) (node (lf 3211559) (lf 936856485773312038) (lf 3211559) (lf 3211559))) (node (node (lf 1351843) (lf 981902372551442448) (lf 1351843) (lf 1351843)) (node (lf 51132458688525) (lf 8855446079352376918102) (lf 51132458688525) (lf 51132458688525)) (node (lf 16913400042) (lf 8560036922513145774088) (lf 16913400042) (lf 16913400042)) (node (lf 3490145) (lf 9003056054142271029322) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2885787659) (lf 107214597963820) (lf 2885787659) (lf 2885787659)) (node (lf 24741897609229) (lf 16643981356) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832804051) (lf 107762072412180) (lf 14832804051) (lf 14832804051)) (node (lf 17249018101) (lf 1044942875085570060) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182981046450943836164) (lf 131954482479176) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 14362001472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294557) (lf 107764085678130) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034753) (lf 8560036937906308562980) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914386186381) (lf 1080959575597105168) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663171) (lf 131948912148552) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1044950575089516626) (lf 1990851) (lf 1990851)) (node (lf 3506491) (lf 990899682509815864) (lf 3506491) (lf 3506491))) (node (node (lf 88859811084653856798556166) (lf 10469507100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405666967695) (lf 860264503768612872) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040714415) (lf 936856483760046088) (lf 16040714415) (lf 16040714415)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p24368 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x150425344a98a8212a2255c54109550fce2a183f287870ddc1e143c786ee0f1a22cc37908b1154e29e85528a9f14f42a745518a7a154285bc547217d42be0e790b6a1370d9c857438786f60e1a80ec547203942460f0909a9fe70dec7f9438986f60e227adc1e31eb541de1b39090a0b7168c82d505d8b9241da82cc37f20b14156315905ca0a70dfc829505186fe4152820c3752081407e2a39050a0270dac80f40e986ce03a2801c52720050a8e0229012853b0dac14e41f386d60a8a0efc1df03e510462a5841084db078c136427183c609c2137c1e304dd139e2a384e687070dec1c143d986fe0f621e9c37f07a50f461bf83d08817152c20544098a961022207c54b081d0bfe1b482fe86070da4181446b870211aa19ac36706690cbe1b3832e841f0784107421183c20842139c1e304e53ffe0468ffe85bb079416e42e183ca0b82239c38108e511b61c0846c8413078410443a986fa0ea225cc54909710bf61b482fc86030da418042e583ca0b9216fc1e505bd0b8e0f282e284eb078c13a43a786fa0e9a1d1c37d07450e961be83a487ab0dfc1ea43d786fe0f5a238c38108e113be2a384ee89d7151c27544e98a8e13a2276c54709d93fe61bf8ff88ac715142b143ab86fa0eaa85cc311217142661c09098a107078c841504583ca4112817c369205d433e020900c8943011425050cd8bea1842865c0df05aa419c08250c982f6070a7b3c5750c891f1e3bc87e10f8d1dde40187769d5b3ab47b350c78e761fea862c05d217a0832861c5a10b321a32860c5dd0b0542fe0af901c875701942d183aaa17b03140608024a17715dc00d820ca1730da432d811d060142de29e87030aa542d615d82bd135d3d8634d85270d9911be1c0846e9d5b3d8423d8eac82eb071c19d814b02e942ce23d8fbe9f8311ec7e041a18dfa1504858844f0f921f2c409880d0fae1f042a981a109511d1e3c48746a163053c34a844f09ad42be34e832e8aaf14f42ab438780760e1a856c5490a8a133a855c5990b8117be2f885ef0b0542a61b4811d05f920064018800a14f429c854817102e6365a854cdbd02da369a2dec5990b79429e6d98d9f02de37da237c62b01ee11ba7adc37f0bb6160a757c03f016d393e7578e4f02da3d6a198c367066142960d381b1028d1da63c28768a14706bc0de81468713011c1c450a1a12a427e0e881b10331427684b909b80b2083a84cc5470a9211aa84bc5a10b3a1bca16ac1dd05a942560e8814695af0adc56b5093870203b423750918d3a0cc2824c7072091423e1c0846ea11b163402785b100e21fbe3f787298faa1ca2845c11d060542261be8597074d082e0f0859904150cce1b38332a10f0d9c34e8332a10b05540cd50838bb6025413950818a56112a150c36b054109860ed807f04c141fe14e907d8bfa17e42c1507b83b601fc133409f936a283c04f8a8ea0f30f841ee8fb09b3b034c06a8d9ca0ef076c041826683ef077c0fb507581c200cc23d902720e74084081473b8faa1cea0fbc03f03ed41c6364906f8922192a39ec7850e7941b602380b6a0d715cc2ba86a8a003168c80050698b322a7a833c76f0e6d419654f87050de5418e1be854b0a920eaa830c08304c91dbe402876e85630ac41638972a0bf160c31f85dea0bb03dc23942ed86c60bb282dc2f12001416604583d2a0af1f643a0c80d0e812a7e34c86970b0507d627c8a9e816f077c0fa40b38166003405b420d83c2083282ac08b07a940060f09000881b152c064840ca0a7022c1eb50518d3e1184275504f8b9e178a826c7870fbf1f843ef504b86ce1a94824c5ef0de5411e2a383670d4e1bca822c62b01ee0b820cfc61b0b06195c323419d833a069c0cf50438b0e07ba820c59100a20e6a81fc1ed207b01bc392c753100e1c9281dc04f00e140e634e86f2a06f08cc0f650358d96179a819c1910a6d40c619381c2a05f19940948300a05b180c2234385803e00341c2502b8c16181c379502988f6038408250278b1207c2812c3790c2a038422c5023820a40863ab87398fe61ce280fc5f50541407634d84eaa03716ec80cc677202f1a14379501586fe176c04a83d481d31a9419740e781d2039c0e1475da02a1d72206c5ff08190a7e1b5829e9ffb152c2ff84108f2f07947fe47618a96103238fc71f0ec11e2e40287968e271c4c3c55015900a1fa23d2c7f50f4912861bd84a08ec720143b147b9823e070a38dc71b0f711fae2c683988e2b1c543f5478d8e2a1e323b8c79b0ffe1eda3afc75f100e1dc2250c4a1070d0a6e1b5829a8ecb1d7c4038764a027125c808c37b070d403e402875ca01b0dec1c247678ffe1d9a805c1df03ed1cd63fa8734a013048c0938024a00f04940908024a00b046c08c8024a0071a6c0ab84eaa00301941074fff83c20a541364ffd81d618841704ffb9efe0f7c7bc4ff982a6055c1eb4b95835606cc0cd41ed83ae07b25bfcb7f11d620a415b88a296ff3fe445782b31075107e5bf8419083e2df421b89b4883f10c420f8b9e96ff2e545de89cb08662dfa5cac9d3172a10b44de49d3884a10a420a89d28833109c215841917093fe615a82cb103d3fde36f86dd1feb017403081c293030ad416589809fe701041c44ff1807a044a7f7cfef1fe200a40168e269fe33fbc6d580311b2d3fbe015802f006636627f6c1cf06e5) (q (ReplayFast.packedGroup 6 0x1b2c8bf4c09849e328c0fb8367035a06d46698c09032a27f419c89f498130d9c19d834514d92016127804319451f1e3978754849f1f1c670917b049e30240168cd5027e31c44028ce90eb21cec081918788ea0e0a674d17b19c21a2c66a87c7049e3024016821303de07a42c4828319d2334c24a91858d8e192a8bdd17b19a93fc60c78ff0a3071b1432551818d8a19228bfc19706a145f64ff89fd067a28228bdc7c703ce332c12a516d811209b2810c10320421e22670c7c7042633548b684750902125424b8ce119d231c48b7c0e122dd45e6019916aa2db06ec0d6916ca2ef04f41285175895a424a8b9c597075145c624a8386a2df00cc2c4916ba0e607ba673c1f10c722b063f287568f8f1f1c1b4836b1581333e00780b695832b9c51d82ad1581332e01d900c94871b1c1a9480586ce0da406c80df05ba332a3e3d16f060a45ac6518ccf0cd204fc3458145098a31c46738c090066161c11988051486194c08b82ef0f8e12aa8b7cccf037606b42658cd522db40441c38045028d45ae8368cd4999f0da44cb8315199e0c1c1848a3ca2d304fc346516786d20dac02c8208a2cb0d84349874e95db2bdc19e8aec88d315d41d384688c53078c0f0829c88d311a425c46258c5218928b1c5590889456e01981e88f8b02840e281768f7f17442ef47ab817a1f143df87ab0fae0fcc367915aa2c301c48afc72503dd45760b086a709d53f6627a83bb082e3f627fbc6db1fee0a828adc1cd0866155a177c653022e0bba8acc75b0e99455e8ab823904563c628abcdf1045a371282bc50509fe2f5a2a9d0570aa5455627b851113f1454e09484b881e303d407881c2944f143428784f5144d288e286850f0a0e288a8a8c00b002a02d28a7c36702aa070a8a6c1550665452e35086a50b0545262ff80c9081d451e04491458ba209c2843c34f210d26de20b842d084a26da8a1c15520ed45063108646a27f0ea420840ad806a02b289ec10f033144b62ff912ca2773fb422351398bb209ca090c12105f944de3d587dca26b03ac16e513388e6128a898d0bd054144be1c0837f09d144b606482a0a25710348418feca2531b5c36d84ed224f06cc3b051258e8a1dfa891ce8b050a3d123a5c04d0b1e1d2a890c03d0159447e1b0877d0e3a0c7408a82d30601135e0a684d6a23b06cc276511b84020a7414d86e903720c0a7f6c0c91fd943c60e990f0a2030d9c880511980c612d42cf83a8a22f15e432351158072402a583c7c30fb529fe3e587d8932f265c53f8b06a18b1c24862511383a20652888d0d70f7e1f5c2ab510f823e12e2879c14b21e544360a881530049442e0ac81c2a1e70d0c87947a98f961ea2843c155210d44260a8810b0331441e349833d0d65441632e86f2a2070eec2f683f0a2031a8419886258c4a1bca021c043201543fe38a8752a1fb1a9419950fb8e221d440f850f982960cec0bb50f78e3a1f5c2a850f58086051a879c693063d43c63878562a1df17441374e59850a3962876c1cf0e06155a3dcc5490f7129fe15f8a7e8f9b053c86e87cd0f4a0f8a875c7950fb943a61238146a1cf04340848024a1cb080418181b92025438e29284cea1c30a6c15085f904e5437e0dc8146a1bb1a541dd84d8a00f401c18150db83aa158a86cc6a709dd435e1c68653022e12aa86ac11d0601434e3e4873ea1a3166410650c583a614ac2b150bf82ae13b285ac5eb07e142c62d183a8a13b07440878196a11b058435384eca1170c7c12e829e8fbf1e1c3ef8556a0af415c0bb507fa09a155283ac08b016941a60bb90570aa9418634d84eca09300e405b5043871a0ed2813c5f5053d3fb62ff829e902f1f9c3ec405780aa015c0e1474b80121d2a40ac1a50fc5204e2f9840e902317cc308480d8bea0a720d0c64f0341202e1b4908a900f0dac83f480587624232401c1e121391ffe0f090c48ff30ae485a47f58a7e42c234cc69920910ac616482b08fe7078483447eb83ae41d23f0c5c920c11f561ba87ea8f9f00cc813478983ae410a0f4c1d703d1098e0ed826284cf076c133426583b609921e4c3770791155629e8554872b0dd41ca439b86ea0e6a177c36305dd07f60ec81fc83ff07640ff43c586ee0f120f7c1d703dd07ae0eb81ea83e3075c0f842d783ba0b5a1afc35f1fd90dce1af837288af0de422b439786ea0e5a1ccc37507310e761ba839c88a70de4229445b86f2116a22ac37908a9136629f84d887e3150c1f847818f121e020d2c7e103491d163f087448f0b1f843e7475b8f0a1d6a395c7850e551dd63c2877480131f5400447338faa1cca3ddc7d50f75014e3fa80528f571fd43d547958fea1e523e1c8030f851e4e40187928fcf203440547cb901a1f2a3d1c80d0f451d3e409874e8e3b204c38e47c990261f223dfc8130f7d1e9e40987a68efb204c3be47e58fe61fe23e9c7f30fa51e0e3f987828ef71fcc3bd47af8ffe1eba3cdc7ff0f351db63ff876c8e5f1ffc39747ad900e1eb23b5c8070ed515c640285708e23201438847b3900a1eca36ac8150da91f8e40b86d48e9f204436a45718fc615c23a6c7e70ae11d2e3f28570834b1d3c0d247498e9a0692390c74b03491c763a481a480a71c8402940098e3a002238cc71900111c5e38b80088e231c44004449d808a1274808431d86c20c7218fc361063d135e29f84d6894f) (ReplayFast.packedGroup 6 0x185c10a8d0083fb0d9c52141fb99fa069463e81fd01be00cc68b8ac918ea159c2b48c7119de09f418c915b05ae07ec3b9876704c52b2667e8c7d01be00cc23a907283fb069410a803301be069462a81fc958732ac4dd81a5158633f46248c7d18e200cc06f8cef1592321c14681fc9a0b00740584cb18b12185c0f782d50ebf1dbc3a841fd99621d440f785690aca0b543af81fc9963403c3b78cb095932b2462489bb19fa06941748d0d1a0a351434191849a0b11f469c81931a0931566388c5495933124696836b159134b66388d2199de0a340d24d018066162468081ee9a0f1a0c8384d0586ce0d42680c3670eb21d5c39d87e5020a45b431d4cf795fa2b241538a7699eb039430c84589587345c62489bb19fa06941b3836b18e22b0c6774cd58b9e179263acc750349334e3ac873b01f932f619e8a6e95870c641468ac2996b1cf40814cb183fa15b416a49bb937630646554c9b87ea458a646c0150161321e10a81a499071b2c2f249bb9906312463e82d319a634cc6388cef04ee1fac4dd4c8386ce0da489a4c75842a07ba635c66f0c71318e007801d015d31561468cee988f134c1e34c2b8c0a16ba608c2a9057e2b52136c58d0b5d093e30f908e8413038408141a5849e06941048c4706d20dac2cc820b0426091c12091931a4232ac6088d45005a09b40f487590e5230ac81d426d84ee09b46774c2b875e30ac6964c4f8ab20662623c36906d61664108820b0426091c1208cab002a002c0588589182200b40f787590e52012c62480cd00d93116306844a98630db44c44c2b8d020d3630685ba8413093c104834c983f256c52f82b314dd082660f8208984b15cc2f24209841208f480581bb035a43d2104c36906d6082400580b684db0d9c1b4836b04de463c1364c1f847e459a60cc1f718910d360d2834d1a7e161c655434d834a0d341274c0d86d628ae51582b3145d301e2b985de9807190c5ffc5790bbd2b3e16582b7159d2d262e790508dbf1b14321434d9956464c1a686df1a412b6e0278bfe8dbf1b7c3768d3f1a8a2d246088adb1a1a2d1634687838cde265a1a6d19306d20dac5a280331a4234fc5a4858d1822459c02c8adb0426084468681ef0ae615d43ab87530f061c5460186ab0d8e1b1468b834d1a71300e2ef86450c0619a42d6434d82e20db4141834c97ff08cc8b04b45a326348469f8c7d168a1b1c68b8b4918222b6c6868283170b0db45374b49846600b41d8804f22c12d1669f91931a422d24608802d16892d261b4836b00b208442ba84990c912d162c68233076207bc3a987150b5e16c430186690bbe15e43224adb8486459a50cd0ff0b59283e16f82dd0aea005c10849bb86ce0da46a28cd519f909d61b3836b0bb6025413a41a5849e0da41b581a50b321de6108839b801640320d2c24f034a0da41b582a3219e40341c1800b004e00ec02384750902123c1048c2b18062ffc6038c1f184a084c3c480e102de408a1aec00f20210bbe2b983d4834b26ec2a080690736093c8c983670de206fc1ae81ad036a0da41b582a3219e40341c1800b001a003c01380470902123c8ca82090422065c10985730aea166413a83d705ca2e142088c19181a28645a78b4915b62d145bd8a0f16ea194c08b814f0d2a071c2f681a50ef21f8c1b882ee981b06b40da81971aae354c6068c0f89a6286a50cc38d07622e746bf84d31b1126ee034839b049e464c0dd81ad036a0a8c8678383028e123c8ca84bf09920c140cb8baf16f22ec44dd8a19181a13e41d88d88981b313c641816f1aad26ee1b4836b0416433c1228c47019a27121cdc24f13760e0c1cd900c863b0c7482e41a58a8602fc0d247d581be40821cdc47523260d9c1b4836b001600340078027008a00ec02380410412084410985730aea162c2cc827505ca1f541cd8d5b19ea320c6588d010b0e09fc06f81ed0eb21cec082816f091e355a1cdc36706d609d41cd8c9b191a300c6358c750b0e0ec4027827f03da1d443a987130e2a0e642d783e920590e6e1b3836905ca0dac13a84750736301c6068c0f04fe037c0f487590e7604140b7848f18490e6e1b3836905ca0dac13a919507ae30641ef8081188a0e6c1d8848f1b110e6e0eb804f06ea0d9c1b482e518621c4c388839b01c2037c25284731a0d31162478cbc81371d443ac87110e76026c08247d586ce0dac13a8c63189e2ffc61b8b850762013c1ea878907d21d4438987d48f771eec3ac4c318e461d4403780a322b526ee4dd83829833321c6a58cf7183232d4682837503b609fc03f804f01be00248ad4b8598c630c46278c4518aa2ffc61b8c4106ea077406f804f01061e24004c0090eb126ee20981bf0de2464c20786df035a26dc2478562936f26dc4e98b85083626ea8cac6e7036a120424784eaa3270da41b591918b460194108518f8ae60054108518d8b9e414a8c5c3f5202946262c68394a2ff12b48bec05b075145ee3638356a2db058c355835699d3123c8084ce189363fca669c36706d203de07b862b05c9328e2e785de98e30d9c1b5916c987b0d9c1b590ee900b06341a8424f900a093a604c1bb035a051a127c36718120d4c604824f194607dc61e8c7106ce06b40da8cd3032a05b48be4cd58c420b7a604c24f194607dc61e8c7119aa334c0b681ad036a065460489fe99ab07dc1b381ad036a))) (q (ReplayFast.packedGroup 6 0x89c0ff4d5b8b0e40da24fc1910a8a151c24f8d5a992717441394c918b1e1634645cca5075632ca642cc8b190a36e4648480f891e136224dc5450a8e126c6e9880e99231cc464883dd07d60eb42a58b74990b32146f58c808913122464c8c8b19263202639c5490a96163c2c68c7307563212649c3df0a92151c2a58d831926134c6f58c85175e2e741c68b7a9bd715242a5839a9b1b12046ca44898912363424b8c7a9b1b12243988d491b1a19bc09f8d109bd315242a5858f0b1a379666c83ab1a49363636e86eb22d2265a6afc5490a9633b41d58d5e9a8701148084c7b8dba1bac6c64ba799ca0eac6ac4489891231ec2508d3d1a520f7c62980970dca15140d781b70a8e34dc2698ba7177214242858bbb14361b1c0cd4c7b990227e61c38d42891312646458de513f2122464049f99932025c0d781b7032e324c26985450a8e27e455c817322aa31ec3638aba9bcf161c01881f09bcb12646f2900b008e32026f2c28518dd378e3108dd781d60b8a670c6c71a01203e6708545035e06dc2a384a1101d374e364852e9a73185469c90289b9b01046744db98a8a152c22247198e361c62390c7c30e4136be24288089b5b016c8314d8d827e1a348564d83890235ae2a385491b29350e8518c9f8d0642b2633c5490a960e4a607c6110bbd280e58f8a0309f22c72398c73118ce433c6a147318e62350c24a8d890d2235ac6c683df012e15240d781b70a8e4044250800f193e065c236816f181e360a6c4c6c5092236226abc6c50a8a151c24f852e8e631cc46c68d57093a350a6abcd57012e13662a281af036e151c29884d903293656808800f08d9331624783828e6336543488d6b01020f7c6dc8cc51b5e327c0b780ab0e621ce46d64db9805e327c6d7cdaf1a8536de2ba82e09b5f1a446ca8daf1b06125c23b8d6b0dca2e9a6d7c48b101133166a18d53050a33126d6c02f02de11f40834dab8af211ca6c4c5450a8e14ba6bfc5470a9602542ed83d89ab71b242994d57891e350a6a9c0472019352e2a3854b07a6003480846cf8d9e155269fc04303ee065a3a6c5490a8e1d3269cd0c70c750e6e1cd83a499eb0a340ff48098a92151c4044c538c3e4262407c1950a612026076846c8e9b0e0482a46f598a60eac61f46918a8e152c31cc5cf07a113662a285470d9614ba1c9c05b07490e46353816106650e3e03290b0863b1c1c81c4165861e0c0a07fd06705ad026e01d8047008a009c006838308ea33d430a809b02ca36ac070848f1ba605bc07f8dcd07ae13443a440ff808e00ec0228dab091e374c0b780e10c2a11d40138d7f0f7a1cf407f416599ea18541c18475004e075c2c4838f072231f43a682d3072609fc3e787510eb21d5c3b187b30e761f9422c90290c7618e40b2816f0dea1a44359880f10121e143be831d09b10e4e3a68027071e33d41c184750722026c30a8041007601140068d3907261cec8148d5304e60c8424790a6872716243fd83928e9b009c1c78cf50b120e0c23a83910136185401d800d0fd609fc3a68d398b1218540b781050bca1cec35587fb0c7532d618b82728e9b11d43a68d5304e60c5c16b876f0fee0e4a623c05103fd1d362478de887230e3c67a8589013618541c1847500760114013800d050a07c43a887b308b213441eb8db909a60e421e3c68b0b810e3e67a838301360034022803b0c2a03840728daf0b12009c1c781f10eae1f9423a8589072718ec35585e4871f0a2413f8db31a7236b204dccf5070600ec0238045004e17142e7809b01c236ac6dc838f0ea21e2c6238391891e36f21c7c589071d026e1c18cf50b9e185423a803b008e0114013800b013636ac6dc81d70b1202041c88751071d0e462b985c506f21ecc2b8871108ae12941c98d4a871f07c413f85d11b59026e67a8383196a34fc2c480470076356c2e785730b8a185423a802700160de43de87fd0e9a115c31c84a50cd20ea41e3858d07260e441c7809b0f9e07bc13f82130b8217446f2409b8ae61d4404d871116ea02042fb8409069a38521e3c00b0ae612941d485cf08ea00ec0138e09078e355a65ac02708ea32d269fc0470076173c2e286151b9a35fc3db879b1a7e311e04083df188d35fe23a803b008e11642698d3e9ab7075c0ed85d11b85355e2478e0e9aa7123c6f14d3f891e374a67ac03b1aae385c0238dd7008a36fc070838308ea009c007800d089a173c1eb84d11ab61d8c3d9845919ea15bc2b486131bd631f46fd8d3f1aa6379c83d831705c5356e1c1803b008a36fc07080270e6e11d46ad81049aaf00ec0228dbf070611d40138d57078f0204070816f07be134c08287370f161ecc1e3856f08b1356e0b78d57891e388a6a9c27f1bce174469c4c7d851231f23a4cd530209014e02987489aa711643d987369a970ea46db4ba7889a13c45d34d45851207c269fc5d11a6645741394d39864209ca699c6cb1a0134b60b690289a1b1a6c2734ba789ce134c1ef8ba69a0317442f24cfd8ba2178a643c6610b0531f60b6902303e131d62e783d498ab176c1eb4ac9a1fe07b2561c143026a070a521c52f02ae14e24ddc52f0a72055c277477386420b8a3b3c58d0762013c1cc475f85e2083a2b3ccb50f7909f6332915284c700541ea41fd81ca0b5c3af81f083f72b0c23a8cab137633f46248c7d03f6037c0d281fd1a8a) (q (ReplayFast.packedGroup 6 0x13841eb42eb811209ca16ac1490366422a11fc7f514fe15420e0c1c721f105a630b82d480e3014c2d3816900e22c9c3f883b11c1d02ae019902303dd01c60558169195e00cc02980711b7234c41d68c9e82d312540b480fb13f105a62d38c348157169c64280ab192231cc11e81de815733642d380ab091230fc0b481c119b2169c0558b27093212247f98c3e8383169c0558b27190a329436e86eb19da04fc3468cd1046219bc66c8497070e095c52b40ab99b236e40e08ce30156123c672805319be08fc3488cdc847f151c2a583eb09a60f6c5ce40ab8156014c2a58db919be0eb46a58cdd07d62e020e0cd8319b102ae11f80330b0e02ac02981c1182a0ec456d41c188ea08fc01985870156014c2a28549028a344411881ef03821d4c38a858700e215142a585b10b5a0eb43018e14847f02ac11f8caf05d611d42a4854719b234dc11e8ccf08d90bae23a80fb037a1524375854719b234dc1c090552132428c180857520f508fe055847508f211ec6578cd91a9234f46488c730d06460a055c475070e11d402985490a8e02ac11f8ff31b2a0bac611847b093630ba175c0fb1fde11d41758cbb08f627e466442eb8762161c56d423f847e11d407d89f905d6364423d8d7c85d711f423c8d86847f11d46b540ab88ea0e22029c23f00a6354c05542d38d960d6a0e0c669099d02ae2a4854b1915014e17581c11abe0b4c2d48053181600b411985870b4e31ec59380ab08f645aa175c053181600b42c38bf905a616a40e08d5f00a6302c01685a70eb21cec11f84971a722c9a0e0c053181608cc2d382eb164e07040f38499027e096c52042eb81f60bac23a89f9047d0bae0298c0b046602ac016902085a715242a3838120aa1fec16982eb08ea11b41ae823e85d7014c6058233005a1f52169c5a71b5e2c9a121c34f0d9908fe2a4854b1bc907c60758112838315242a581c1075634942d384890dea2c9c23a88090b52152c2a481c1075612846af84771ab2373469241c18b4e122437a8cd902d311d47f940ab81c2037c0b485a90c561fea029cc672076319c11f8d1d0c0a1b7420985a70dde184466d80ab00a615cc0388c911966161c0e0822d05061bd481b8d4d048607c4593424386ee075c2a485470a9612342d48b2b166a2ce40f583c108a2456211fcc670c0a1b7420985a70dde184405580530ae6151c11f8489164e1bd4246849f206e16a46ac8d4d09a62ce211fcc6719b6324465986dd0826169c377861103e300cc30280710a8a152c5958b3d083a327a0e0c0530aea169c2c3848902d200cc144816d19a607c20b4c5490a8e036407084730b5102ee0c691208157357c36e86eb0b4e05145a28d1280a7014c3fd82431a2636b436e86eb0b4e34948b8906680a736b466d805900d22fb403886ef038206f429d86eb03ba0b4c0a28d130602083c1088213047e32cc14f85871afe35341bb862f1abe1b9406f803303de1d443ac876f0e66314c2d486190ae20b5416b8cb505d61bd414280810e220ef405580a9029605a405d8052996b35fc6a6837701121dbc0ee857105ae171465a46e599b608fc659858704260b4c0ee80710b4e122459386f5091a02242d486190dca063405646e5811235fc6a683770dca06dc68e8331050607ac3a885710b8a09ca317cd130dba1bac2d3862f1689327e2c3822d185643fc0f742439b5a090a648c23f20911fee2a4854b0ff51c8639084aa80e316342c785a700e205146058ce10b1a163c64f8d5f1bd215942a48547005633346488bf90eb21cec69c8d8d0b5134e6070847b020533362c7858d00e237a42c59063199a336a681c1710d5e34e264fcde900e2125464f4ccd847a41b25fcc23303dd2fb62a4854b17f20eac5f6475f958207ba121ccdb048601643af47fb9a060eac66640718ff631cc03845a98a92152c67183ab1aa901c6838858f0b1a344c3fd8c0b047601c42b285a7190a2c9c6488797005a0b9c0f787570ef60c342d487f0a0e3163c2c68d130dba1bac2d39067968a357a639c0fb2145305e11881ee8ff701c43a6858d18ce355409e8c7320ce305c070858f1a26040c39d87fb20e2357c8b88de8a0e315942b68c6a982f305c0198c90982f163c2c685a7190a00bc37a90cf1bd101c62c7858d0b1606f4375830100e231cc8398cdb20e200cc0158c91182e41ee11f9090a0e7162c831507180e231cc0de86eb060216342c7858b2146319c66d8d032122084c11f8c910faa419e23a83871bd101c60de86eb0602163c2c68d130aca162c2d380fb190a3244118813d181600b40f787590e52418c66d8071076640ea038c0710096096c10750638a92152c1d14c0b8a92152c60b83ab181540ee6dc8d509a2715242a58d130756334237ac5490a961bd281cc04d00e207fc807872299e715e42f24ce1827e2c9a648c5490a9632423f8cb27190a1fc42508cae8fe32c9c39890390cd2161c2508de9045a16c43f8875b03d60a0c13b8d1b19c233ca81ccb270a8a152424c84ce891b12344044c3589422c9e2448c35219e32021dec5470a960efc1de8b269857161c1168c2aa06f151c2a5808b07b140b61708334990b122464281f7186932160fb82a31899314e2418c5289131a442448c850926355c63d4e178062161c142822d03d938562218d309c1f04f460a4e098d9614d26e9c58f009a) (ReplayFast.packedGroup 6 0x14a43664ad18a4242fa567cfbd0ab23f1a4bccacf12f22daa4f9c9e305662b924bcc2b315b90ad64d489db056a25e24d9c5cb0bbd25ce0e689729307260c4d949f184b6094c03b8210930b26244cb8307130927b64db85a913691c86329838d022e1c824f1cb73056e2b62404c6f7101126c63038d869357229415988dc9307260c15a89f292f7278c4d5897a92fb26c44be49e393c60adc1598b6c936326c41658ad293c72b441658ade92fb25f44f649ab93560ad44f149b196de0acc5704981936226045b882b315c526064c08ad6936326c44f84ad3856e2b4a4bec97d056a26b24d8c981136123f647e8e2111e610944804cbd8dc61ba46b543b5997a0ed21b9c6ff06e53976016903e9caf00b481e81e89ca3166c1d14e3b8c663f1a710c41d082e23c247ec90d1236105447e4e0f8a3214145dc49718de21b8c37786db12e138362e983d49bd3021c04281c298231bc43778297053230425b2c6f10dde37a43d4903096c3255420e895296bb017c1d34b558baa09c24b8d097042117e656585f916aa17d45ae82bf12e12d762fa8ac496ab17e415482a713112d465aa8b5116ba10745a74b5596ca2d8420a8b5494ff29fc79082791e1137fe28684f7163937f628790689bd317541374a39802a031487049d38a4a274a2c9c5930b7d259651c89649bcb119431645f98bf2307a6e9d11504b118062ba85790c011b562a18b2b0d2a1b526d7c2b310f52a36291901e94db27d419d8a6c85ff0c0417f8125041929a65348a8c9a7334e44b74dad842209426cac21104b136360f081e505fd1b563e586d49b0f164c2dd4acb8b96178a1d5c5fb0755274e23087f0911b080c033487f87020df4446827d10fd225680582509127225444b85829123224444985828bf317d42fc85e2893f127c4e9497595960a9c4ba4acb95960aa44d14a6992da0acc5344a2b945625a2532ca6505522b4a0e0c0a50381360e0ab81969aff032c0e1497595960afc4ba4aa38a0e142455147a9811a09c205fcb2b0f5202fa6b5c4ef036212e25a8c417084a2d4254dc22d042a377a548ca9115362aac20a8aa09537109454d4a91952e2a4420b8a8e9537107454d4a858472087c1158efe94cb26b4531c2a712f9298629390be94732a141598a6294572a241598a6492e71bf42ab4959803a253e00b80ca854b28ac4a5894f05720a944b9494f92c20ab44ac494b945625244a582a7129d28ae51582bb058a0abc5304a2b94560afc1548a389abf143c0508e8a8953045c2544d5b996643826aacd551c7609dc7284d55850a09ec7804d4d84f638fa6a5c4fb07763ec269cc5110692327a338c3070ce134b628a8e7c99173ccc1158e0486bf1c0c83f835e8e031c042ab4a678556322c5334d1d87623caa093c1270421304660881c29a27457c03647ef809e1fbc136432b8656070a54ecab50a1a2a72545c02d15b60ec4027903c94cf25ac53382b31515340e094830299db366c72b83b11cb933963ad81ec99c710c44b44c478b22311a611c1d101650c8e07983228ed71dac3a981ec946f1f1c0f642c98eca0b2451b8c2312d5337e16082c31351336601a8cd9006a31cc14d4957846e087477f42ab92ae0b0416182ab12e5337666e8df10442376266ec239043e3d6266dc235043a37024dec9bd05820b0c4d147f9811602c23b2c7650ff20b04161894e99b303040584cd187623902667c16106693336032820c997737041108dd499670304659475d8b1e374c3ae85ae982306cc65d829a96af018c25a83a886470c8c1714a4f857e26524dec9bd057e2d5a4abcc11135e0a9c4bf4765949e1fe44ab41ff8eca07fa664c08702fe02d265ed0eb0aad32ee193809121c132d619382729967022414d47df839e1f7a635cc6b12b5329629680b2993f42bc826835e8fbf1c0c3ef835e8fdf1fbc0374c8b99160adc15a8960991729841658958990b064c0594c7d81e211ca0b2c20102c90fde1fb90148ce319443384c7b80b64222527c2bf0576293a164c2c912c20b1c4a442c985920b2c5174c73811202c2635c2cb14dd314e07782e0987f2a0465e8a6c986b00d40584c2f80b60e9a611c2c5151507f630c81fc98171614635423f89e608fa5fcc4791a052fb60188c7c8f5710843d54803a2ce200a317c5930c5d2ef62c38bf8973b00cc0f7431d86ce0c725c0c02f1a592ce627c9056966b03147fb40bf817e440a595c14f21b92b6e0168d5a82cb04740b247e1890a45d20edc1db0fc11f3e0eb87ce86bf1c0c1af47fb80721fea541c547200529fe14182771ed9295e1d68f2a94830d4c4fcc35b02aa0cd24e9d157045208dc6ea49cb8322044a4e4c5930b2a1bca4e0c089010a0a7a404c555226e0fca3fdc24d016d1fc60ab84ea8fab1ba4371862d0bdd1bd62bb85ba8dcb1b941d983ad1c191b967e983af1c4111a603183a4835306c40d481968247005c09184688c5f172c2c1462b8b360e9a2d8c05f038516a64e985a9139210845cf45a9886610744e045718ae210cc2188425139515c62b889ed084e27222b8c43508522ef224fc23522ad126e16182cb1505114624d849f0762114224fc49b1bfe0eb4702449b9bfa11441d98fa2891b3d1c1d78f3688a33eec1d983af1f510f0631282e2877b07841be85a3153d0eae2fb8582834f158c0d381ab09da1b8c3b0435d8126)))) (q (q (ReplayFast.packedGroup 6 0x2a5454b83dd07c2349c69d85cf0a3e179210dc169195a086c6098bbd195a08cc01680730b0a15043a887590ea61c4c3948715215a348c21f8d35095a2de41c78cd70b1e01342d7842f00dd10fe3ac87290ea21ecc29f85410c2a116c00280d500dd086e656816900e610fc69a876f18fe1ec43a88713215a348c8bf86050b4611d466b821b028a18c468747b18066161411681ee8edf12143028c2a887f01cc21f872a844b15cc2f1416980e60eb41d98c211a46304c11281688c0b45fc25685750b4611bc849908f19ae33fc63f80d9043600cc65882e919d505a62c284130c0a0514687866f046e1fb43d885ad0fd21dbc5e68d3522fe12b42ba85a308de423c66b8cff01b205a25e6c47b0e551ec602d858b075245fc3d847ed828a343c2d387ed1a6a185422987b30fee302a3f6c5410a7a45fc256859b179a3ea45e74225875a0ecc6108d23182601cc2c284751a2a34d48bf858b0b46335c0a28d0f0cde089430285ad0fda1f9431e86ab184918c633785850eae1d4c3f28715181618f42c585730b0a1aac31885df0c0616b268ac4750c2a114c3d987f7181633ae0a28d0e984340348678ccb0706300404d848118410d7e01e835e9857348c2c690ad0e261fa46154ca18a822de25eac5430a7e422a0b4c2e902d1114e29f85410c2a114a3d8cd350a7a04f40a284c5097e130c63f8d0f08f619bc5ea472b827a31fa21fc47b01c2115401985668873022c01240739a8e01cc1c190cf091e31a41f08d8e80e7351c0398ccb185901ce21f85430a7a42dc21c8d15087e1ec439580d5046a01ca528c08501161d8221cc43f028a30b48588d930872328411c8a50887342c421c8d929943084c8588d93028a30b43d8875b194233ac11e8bbd198d328621f87b10e5641d46508145185a00ac6a3804d00de033c8678c68a16341d46508145185a00ac21f85430a7a42c4109824519d60354026843b00de1cac3d850b1828a30b421f85430a7a42c43c787af216f035421d50b1887e150434590030b8233ac2cb90411ab942b62a18541231110e621f853d0a8610e2853c2311739422e04083c2887f351c83a8ca1199630b41d983af1b2635742cb900d001601041d48c69095a033c6c2843f230e115221fc5430a7a1ed43d6843f0c0616ec25e8382a0ff05bc28d44558a7e150407084548873181421c50759a8e350c24b8d4696eb013c1cb435f831a41d20e7c1cf06bd27b64f689b716fa108c5ba507b86d2196c37950738bea1c9262ac09518a9419e0329066a0e316cc2c14ff58e1e17cc2b181ab081d34160078d049ee73fd41084f6fa19e0a8c0cb4de19ede3dcc1d88de0927f41a44ad80a5127d41a605080a313e934766e48d1d1e65419e2d183a6a0c7130c3335057865244e2818c5f5202640c414e50558ae617023e2cb2b21a61f12826c14b21e644943e24b0f962a40fc5874ce78b12339a81fc633132d40de80a903707a940f631386230de540ee32e86f30c4e12e281bc0c1053d121e2438382859b0a141665031818209ca3b5d0890b2e2d740329012859b1dac16650238496077a810c599041d191630e861b0de5131e32284c70c91400e12290aa9fef1a7419a4fe9a0a61a942ed83329fbf195c32a85829fa71c2c86086550c7e1a327e7c3111015059632d81649f8311042f98fa98e1e18424bcc6cb032d01d60cb809703f501ce03a800100e50ad64bc82b49f070e8c7288f818b3e1bca7bac9c90b752ace55985c29edb0e3c15085ff1ca13d76086810906d642f40e1815321cd3d663148025217a01641504f559f923f0476e4cdf842a08a47ac40198022006403d488d80ee2232669cfdf1fd6134c7f44c6b823a051a5b5c03319a607ba53ecc6b14f92ace12885990b75276e2ba85ba85830b045b582cb057e2aca160c2c11351126e4de896309362a62160c9db0582259a5b5ca8719be2daa79bcaf7068e2c52527ca4f160a0b0c4c44a4f8582293a795c57516b9017e1d4805f0ec13c0602d807a9dff175c1e84ef98b9a178272bc5b3153d37c62da8a9e80e301c439847258b72041e385861082030334142872500d9000e0838003020137be07080df1ee92db65b68f80834313cc0d04ddf8c122b2a091c65d02452ef60168bbc93a71a7c4e94a618d362982681c6651a0533362d18ccc9b830d3c8a145938c0e164a674c03b19d124ce4968933089e249a65dc05b0c55083602c820c8dcb1b947f08fcf0762386254dd0b718e9086675682191bdd2a165428a9b19751c9639281e8844708ac72b42178446085c6ea8dc1044a371210bcdf10462085c6ef4df19df237c2111cf010476088c1178efe9e033c0477b82271e313c0611982191eb108362ce820c9df3086c6ec4e219f0611ec7be4e019b6a381c23d8e009bfb185c31d4df98c2a18ea6edcdfd1bf2371c10d8dda9bfb37f479382271df137f610c82331eb937be75682271eaa3f04754490fa21e133a218cdef084a10c44874def9216109c49b4d6b9bc23dc41d98f7296e737cc7c883b31f152d5614b8b5496e300b481e81ee96df1f1c0f44b6d9ef60eb47bb4ae58de21bbc571c0f108d90f962aa83e50f461f62563caf705662b1a570c14504a92b7e230853893e7123c1c449e393e60b2c4f14add839a2b7220bc82f082e20b256ec0a11bf92b6615988b695af398c0668dee95a7) (q (ReplayFast.packedGroup 6 0x861bf8771082611d448c8471095a00841d5840e9233130c48c492f8bf60e7c20749198ee214f429f892f0826047c3b7840f073e18123b8c771008a187c23a853b023e1dbc322838317ed1dc6209840d008a187c3108613230e349c67f89190ee20f7462547718a7e15046938d351896039422d877117a9246629f8541228e433c6938d3519e2039422d87710b9118161bf860482b7056c012490b8e1616e43798019079924160d9840309dd01ce2f98e570de50116039853f0a7a0114508472b8812102c374851b837212e204fc1b309dd0116485804500e6027c39585f3070214f448c84310a351cae2a0853d08261024256872a813f24144858073008a14f42098a95086a0df404f87610fee06cc49d81a78d3613ba04fc90b008a01cc4828a95034e11d404f85f3070635042628d86952b104c2a0853d17c22e3434d84ef176206cc21387610be62f7a4f3c5410a7a2cca4f2c40908161b8c88e497d89ce13a43719126924b058486c490b80e614f42a18b28834f01cc02285430a8214f4485897d034e2f1c5e28bcb08ba148c68641a7834e25f403980450a7a12fc3ddc41312462e2449287f70be61eea4bec0730a7e150429e8bd9097e2f42485c0730a7e14f459b890580e6150c29e8b290826011403981a70a7a2414204837d0fee23ee47d88370852242a482c6ab06bd1eee5e984271751146e23283aa834f150429e872b00e7133426180730a82069c28d851f0a3a1eec509897d00e618cc482497d8a822e3c21489e4920b01cc2a08b910852279a3ddcbb5176e18cc5d2451b8a7e15045c58baf0a8214fc28d41a7898614fc2a087bb008a104c4829129034d241626189d08e1b1c3481f8bc08fef10243b084ad073e06cc1e684ee8e1b18cc59144e189661bca21accbd08110f3634f86a30b050d7e2f989b2808b10d4261809f06be35041af809f09c20f3404f835f1b1601cc29e83e10e1a36042408ba9202211f40228c9c8e1b14f41e6809f06be362c1f0843500e611dc25f8ba886bf10d41af843f897e0e0a1afc37f086a0d7c2a1853d173e14fc5dc83cb17ee14f44858543173e14fc5dc853b087d0d7e21a83cd00e614ec29e84130e1a0f84482808b219e2fdc8c68c7506be12b425784e3229240ac4be435f811631d48c685cf17ee0dfc29d853d1a6a11dc1af8923087d0d7e69a847708a61ecc3fb84a303ee32b44ef835f1a31277e2c484770d5e37e2482c37f0a76312c5f589048e1b10d41e6837f0a762fec3868905a01a003400885cf18ea10fc1eb470d879a34ea21ac435123113868678c64886b150421a84e109922e1a270c413079a10d4270842721b6150438784c9179d13862a084c9174910d64e883cd06fe027c039853f0a761504209847509c2277c54a8905175e2ed45bc83cb0e1a19dc2b181ad138a10d45d985f320e21a7c3794a958a82278620981d5099a158c5c7870f084e2f8a4efc4130c6607542b1870f0e122edc5c8842717c927462a1854117362e0c2a0854308522742270cd8b08fa35046a18c9c879b0f3429f8541123213843ddc7bb175d24662a0853d0e57277c5d844e189b613841e680730a86150428e838312322f0c5c18d231a6a0ebc23d872b182524661e684e10a3a0e0c4f0807309be156c28f8919152a17cc2668d86952b14ec2a08413081e06fc37986771426279c2148b910c662e3a4f3c9e70c662792509cb87085227524f0c09f1a8124662a08b1a89c30f3429f85410a7a24645d884e1175d24661e685410a7a246427089df971a10a44f044e189c2137c1e6809f0a7614742ae855b0706277c201840114262d5c5fb81c2942714ec2cb859f17fa1bca4efc53b07463e0c2cb8bfc92330f3429f85410f772e2c28dc42913bd0f3604f853f0a7614f420985cf079a1eec1e883d7001a023c8068d4117ee2464207851b0aba28465c989ed977210a44f449198a7e14ec29e86db0dc617cc7ba84c10fdb2e4c5dc842717cd1eee1e687b18b9e024c1eb476f8dd2100425c451b896a100c0e1441997a6109c5c443cd898601cc3b783cd0832146a1e6c76f013e136c6628bf71a82137c2e7837f0a7614f41e684310f621eea218c43111f51eee1bf87ad201212e42cb8401202e16ea3d8cbf70a76004421f44198a8614f420c8bc88edf1dbc23a84e109be136c2e7809f00e60e0c6a08d3508f631fc3d88bf706fe14f42628139027a1ee46098403121e348c3d683af11f51ec65fb837f0a8614ec29e891920561eb62ca865d0b051dbe26184bf0a7a2ea45c4842913b1146e2a1853d173e12ec28f84c117322e8c3198ba0887716a44f6416997aa05bc3ce87d30a35027e0b4843b013d1ca62e685cf09cd18162e785828877461c039843b201a00ec0238383091e12046138cbf1af62ef43dd84528877403403980410876114c30283e118be18c624083828c0b14f45bb8ca109762df221dc047008230843da87ad0f7a1d6c2a1853d177a30e41f080cf087517262a1853f010617241e4421b8a8214f45a68ab706822f8204fc1690436027c0fb8c4a887f178c2f285f30e0e1a6c379865d190d027e29f853d087e027c5c98b7d07ba02941f08d27142634ec2e785270bc9027e29f86050b9a173c69383dd16f62b4404f4605887e104c2f290c5013e104c862853f014a0f84508851f1a7510fe29f853d151e) (ReplayFast.packedGroup 6 0x55c89748a3a1e2074c5ca908511452d2e28984fb12692d1e7e28e0307623e9a451c01f0af61824139829f15aa20a444182a911452b5656a881d054e207a56ac2bf1b5d285e45582b7124d284600f80130161279627a8902924303247fe48cf919e09f449044d39d923b3c2698ecc92ab3fcc6a18196929728444aa42f783a2453a00cc0190592285c63382f70ae6167c2d19031063a309217bcc67003230bc896900115aa3fb42e889e50192252c139812906d60bdc0a2830085ef050417b4b3d83a2360a52fc517143927961c7912d0725252e0068f0092171bcc2718ae6855f1b0435c86f28033252c157894b00b601ec01c8ccd003225f2039c3f518e9006659e8c7b0b2e285c00c8c6706fa17044f280732056242c8a58a5e967b252c02d807b0072069410e8215028a32a252fd06b14bd2b9e81e847095bb18442cb85c095ab167c332917c952b1aec612415f8296143c19f80a502bd27962cf865922f925f60a2895792fa255c4f24a8b89ba1aa252cc50d0a0e296252fc4c522f9293627184a2942f17cc65d4a138b9617343794a11857e29324f6cde91afd26de2fa89b693cf29bc4ad82c5145926be14a910b19250cae83e85830ba20a7a17bc2f7065526568968e0d202a0a721e7c0c3079d25fe31f858292f32cf42168994856317444bc40a9810202a2157c2b112fe0abc15689ae92ff25fc1628ad493cb25f477b82211e3127862fc89d18bca26de383861092fb08b466f4979992609bc04682a0879f0f3c3b0493b8d8a177a49bc5d105d50c261848ae680e71c14039492f8d4a0cd2491c5d709be0f5a48cc20f0416017414f42ef87ea4034005800d05de0e9a47dc3e90ecd20de10082a09023196c7e74805899619220bbc14b068605da3fbc23315151fb61b381ad036a0d444bc83528f97152488242e58c4a0b92073c0e7022604bc86447c18b1235123a4c0e117da15a43a447bb885a2b723b8c5750c911dbe7108eb685ff15cc2bc82e305fd1c363868b188ebf3cbc1ee8f2c8e9b1ba410683028e23173c1eb461d9f223e2c1d68f868c3716dc2c145fd9cc23dec1ee8f788aa715cc2dd453b8cb60c0228dc0cd015113fe1b584ff187a33bc690827914bd13fe68b84ff187a34841b58cef04f6297a27fc3671892306440281fa89c31a042e044d7942e2eb42888ba883db07b469e44a18c1a179a0f6c1ed1aa6330221cc5490a9601120f6c4d71a7a07b46658c2883db07b46b38d3d0a8e152c1c283d283db12846c8858918c208ac040837709fe00c427081d703da1d4469e871108720a8c64c44a198c200c427081d70a8a152c066851b1ab20dd43488d67010234f425080a907ba11146ba44a189fe1cb438884390942326228dcdeb1a7913fe2a4854b009a013c5d344e189ae0a1463044d7a19e34f222ec5890ebe37e221cc0e101be342c3a68d7c84cb038423d861508b107fe0ff8264886b055c0e98521033110c627e87f4884f13fc26b44198f961f02203c36b0bfa1bca0e4c5ef0c21057e0e48552808b165c1d14021808a130c01089d082b7057c0ad43ab806a10e2022c0210a8614f44db8b9e8043008402283ab0cfe1af43b843ab8992150429e84bf166509d628d840e8043011429e8021080e109c22e82750c3a12443dd4275808a117420380210a7e14f4270804508ba124402283ab08ba101c010853d175209d42f9841884eb186c310853b0a7a19148238369034a09d45f78bf116962d1c18c82e917ea341c5f943ab88ba109c2038021008a14f4209876f086a124449183ab0fee0f2c2c18661086224ba21ac38106fe0df421a476f88ba101c010861d808a14fc29e84e189222f4222ec40708ba14fc010853d17a212fc213445d884e104c22e897d095a279222ec427080e11740d9840508621b8425784ea88bb109c20380450a7a104c497845d0c3a23ec302445d8a76011421384e1082624bc20380210a7a181422e892289c3187c27581b1036a1dbc322445d884e14ec209845d09d606c40da876f0de612cc207442793ce101e02284070922150401084c314262e92203c41321b50086209802121b6101c3628044880f101c33487ec804300844f3433182c21a9c19844078a7a150420380211665101e0108475008a14ec2a08407070613842668bb513c2109c5fb8be30be6191428f864289c315042668b8e880f008429f854117ba2e2c29f80210a82104c022868110222f6c2138bae804314f429f802109862e4c01084c30a7e14f44f64021804206ac23a80450826101c26085630a3e192a203c021080e10c42578407004210c432c86e1037e14ec0228645036611d436f84ea886306fc0dc853b08261bcc218837d073e14f447d83cc886312e42718408880f1ba401081b9080e12e4022861f0702130c2f9853d0ae22df42f9853d075624dc21788368043104c4978045023e10c4010840b081e1dbc30f8604804301140108919082612b425984e108021b144be44e18d36011429d86f30d8a06d4275443188ea0e0c01089190d36130c29d853d082610c42f9840f17ee138248cc4c30042104c497804512320f2c49d8681181e0f2c1bf80450a7a17cc218905e9277011423a8383127617cc601493b88ea011429d864317ee191248cc41306bf0d7c3b047ed88ea1dc632580448043104c0108761098617cc29f853d0fd9))) (q (q (ReplayFast.packedGroup 6 0x431412f8545084615fc2fa86cb0dbe0abc0af8819057e20fa0afc317003e15ec139883d01ae15fc2bb81c70676130c0ba86670f0e0dcc182830b2236217c15f881a817f097427881a1218a097c05f88af108215544548b2b0fa21d1c45b81c110f502fe12e84f10342431412f8361107a02fc42c815f0aaa213c2f685e90da902fe16384f10342097c41e88b706762dfc2aa84c3051e245405f841511ed0a3e37f814f0d2a14fc1b0864f0fea1f443c287810fc60a3c18f42c784ba13c40d090c504be1a5429f8361107a108c493890310a2109c2aa891316561f443c28747058e22ac2f687e30bd31bfc45b42c781ae0704445425d89e2097c41e842306fa0dfc37d825d084e0b1c2f485eb0812244a213c83d08460df41c08650858f240c1b086d51226207c45582b71061097641e86fb09e20684862825f0d2a14fc1b0837d06fe0e0412e884d02be0b1c3f186d50f0a213c3fa872b10a50b1e1be837f0bd217ac204884e84bb22dc41e860309e2097c0a78695084615fc0e3833b0d961b7c0ba877f0f0e0c7c1b9825d05960b1c5bf8305060e206c88d882482eb0cec34a837b0e8a1e140ba842708f63e4a12fc317003e15ec1bd8013111e09cc41a80b11212028c72a825f0f4906860d0888f106a0aa43d2c8011159068643f88b70846220c85787d70f92068459587a5103e2b520d0c423110620f41be838112060684483827d11960c1c64f8339110d220e27989e48f4b20f4211891303421e941838c9f0672222243fc8b70afe15ec2bb8891057e20e2254c44f095119463278651119d219e5c38866907b20f42bd857f0aee224c15488011161219e1bf838109de290c273484981421564696484586f60dfc6a54423916e108c2bf857b0aee224c21182bf1079108e25f84231181207626484448847108c264857f0af615dc44884c90846202441c477d8992112a211c4230efa10cc212882c8efb208c3be880985522274400c2bf01ad1df640e84230f9a1324404888f110e2004444881f15b221ea211c7cd085a23c441589730fae1e9c40488f90d5626ac06b8423058a21a2211c82b103e035c21188f311fe02f43be442d905610b447848298a5a128a404c523029520061be837f07d20eec1c684451f951f362bd85e48f4b0df41c088cd04fa24520afc37d0702193c328815e8f431a743664793859622da3bec3bb21691d0e41c80a112191d060db86f288b7150429f845a8e7f075c018808121f51cd6011801313951b3e1b688b68d6321c41c6886c8d2718342f1442388461534338c81f0889108e0e687030846155c3ed88010f2619c4211801f06f6004c06680b11cf119c632c869315aa17d439289b70b4e19c415f88888ce30afc44b88850ce2410c43f4693857e2262211c413084610b432c890086cb0d8c1b2889e834f0dfc1c081a68cb30df41bf8b8a8aab0df41bf85f30882102220dc51f0295105e2bf802305c237021f8c2f5041d0fbe29e85410a862de448d43e390ca249443942d5903e105a0bbc6fd0a9d057e422827d10a5052e1bf83811a19045674b80cd1c45035e06b85f511d5035e40f88e101ae234c46f838106fe249447383bb029620a206bc15f11d220a440f88e111be035c08a88491736239c1dd814b9422052c051888282970dec1bf8e76822b237c414801f06f6004c0b180a1015e34b426488e281af057c4748829103e238446f841b06f60dfc08a88ef01ae07144248b9b11ce0eec2ac8fac822b20a446f801f06f6004c1bf852b0a3e212405788e701420eec73b40d789e20d8440f88e1083602f42a1837d06fe0e0434983e3109202840a58343209a05dc12e873f0e861df43e4871d0e6a2cac08a80d711ce0b5414e84ef0dc212e4472811711920804433806b11b90f8e278881f11c2106c5cd88e707761f320afc829103e238446f841b06fe0e040e68ba109e20fc4473892511a6057c47786f70d2615543ec87410fce0f8c47681771092149447186330d6105de050817687c70f8c40f88e10cb20fbc2a6882911be106c475801b00260df436785b911ba1114433807b00d6382a367c8eb0e16207c2a684450c2119665d084f11052207c47088df083607340af88ef0dee15543eb838106fe0fc4473892511a602f42a1880922ca1964472838d11b9196632c84c511d919661be83810ca2193c464827d11c9057e1c0837f07e2239c49288d306c2151c5d084f11052073440f88e111be106c47580bd0a860dac3838a830d362124379814b0cb223b437e815f1105196683d86591192239408b90f687c7207c4708829017a237c20d81cd174213c41f143f1974213c441481cd103e238446f841b017a0eec1f1c3e30f421e943d387dd0d9e0fc25d0c54d103e2384222882911be106c00f801306fe3f644738b4d109202bc6af48eb91d620a41618882973f028473c4b9b8a422d3240fc5ff103d21861c687ab21ad207e1be837f01921042156c861058a0ab440f486190360acc4304b9988f63b6a5c8c37d06fe17cc2084b8386f60e045c14b8f910e0afc4164b8b8be610225c3c6e1121d212e451884b0986214a425c84b0e1e007c1bd801306fa0dfc0ea856308822134057884f071a39d47d383df1f412e0e2278fbe96f7130c48348a39422228a5bcc4c312292dde1bf838111e623e427d83bb1fb6113c26188f6969b) (ReplayFast.packedGroup 6 0x195c2d240b7807601ea05ac2271df501c600986a10d4a41c2035ce6b1f2e05bc765402389de13a434d8538803f05b43a4401b9be60ec47c84013916e004c1658822802722dc035807106fa0dec45c801f002616e42288023003615dc26683130ce23652038c8b90046007c468883b098a1334496893910c201c45bf406b918e007c26681451172004c05f837b06fa16e45b6867115a9004e03580b5116e053c4158013003601ec05b8149088902d605a82c5116d02de05f801f06f60df4228868b1bd902d60118863103621a400f84c5029221c443a88b710c2053c436406b8046007c26284cd099601ac43b886310e221bc43a81170ca615041b18869017e0dfc1c0881b10c2073405a886d172202e40d9886b0a0e15443ed87d70fb21f0c3bb871d0fce12a41768873124a13bc0d388650d1e21e418d86f70d6501ae00f84cb0036008c2bb820f00d6068c00f837b00260e04341868b027e02dc10c406b91ea01ac41841a3843e02fc1bd8f56829f207c1564071903e2472011c14f1172070400f8811034642ec2fa84cb0cb60c4485c81f9017e15fc011837b07020b8c038876f117d070600f8311027a20440d190bb103e0df41c0827d002602dc0e04071803e15fc3408071063a19220e0c0bf06f60df47bb8ded1e2608ac35841a3803e22dc0b28ad4829f007c85c831106fa0e0413e857f00460dfc265814f12662494171414f817e0dec1c08f7c8297133422540bf916e052c45c80bf15aa207c1f7837106de0c1400f86cf06fe0e04162886d098a13342658421017a1ac4438887510de1eac430855710c61f5c32d87a707e61b4c36884ab094e068c227911f07c5052e00f88b9017e2b5440f837106de206c41784c5099a08dc11a883310720e3416a83b4817f02fc0a4c4cd003d02fe56a881f06e20dbc45c801f017e107c0a48793123a13140b2814a8293207c45c841f003e20bc41c883b098a059438088330292209205fcad5103e02fc00f414b91a224e4888892c82932c1c86b41138e1616e434640d78dc61b3205fc5f5088a1c9205ac4330859007e45d87cd051e02fc209865911fa0dfc1bd80b507023ebc05f8413218a007c0e084230afe008c00986df1f6a11ec0898ed4816b02fc209841b003e0a3c32c81c106f60df41c083dd016a39d473d83eb122e113c5bc401f81ae02fc209801f06f6004c1bf9079029243140578e7c829302fc14784130cb223f206bc1c109e2141c27d8149029624c205fc1c10846053c12e80bf0382108c2bf802306f60dfc1c0864701ae3ebc7da847b1daa3fc439a8e771f120a1c43e414f817e05241bd837f029e15647d8414f86f60dfc7d640bf838202fc41e84230afe0dfc1c082910292053c492841b0c860b1c46d414f852205241478555038220f4211857f029e190c15b82c78c660dec56742b7926a0eec48f414f817e0a3c1488555058e0adc29580b5063e0eec42a814f111d02d629580b4863f0a3c2aa852b109e22240a7c0a50ab2053a163c8d70776235215bc28f02920704211802306f6004c163831f056e1b1c0898b991f8d0ade147869d0e1e0adc36642c7869e228a0a4c28f038202fc21184f109f614540a4884b0296235c1a7885485230704211829104bb13c412e814b02910a4605f837f07020a4449288d9058e0e0405f8a83107a1bf42a787d90f460e041bf8925108e220405283e6858f0e04148842306fa219a148c1c1107a108c2bf837b06760a4416386430a5e38ec49a42918676207c0e080bf0846007c2bd829111b20d841b2853104e2421a1b2c37d003e0dec0098381170624ac13e841710ae02bc3a18d2c86c3070441e84230afe0dec321852f1c7624f2148c33b06fa207c0e0883d084615fc00d857707021bf42a787d7058e190c297890f099e193413e821106ca14fc40f837b063e13543a78fc70c6622cc1488f62858f0a3c5c881b306fa207c211857f0046007c2bd838106c21a741388335058e0b821b0c81f017e209c56c88a0867722f41dd88c2829f0dec73c41498292144c0a7885a863f0dec1c08fbe858f09f426742b7884615fc323428f8af6178a12fc6e10d99097628384fb126106867e28e7f07be3eca0bad107102e42ba0afc4a9083210c20a7c4f1169a2d2a0a4c1490a32145449441499222145c48140bf817e1f3205ac01f002602d205fc0bf07022a0c42188bb107a17a445b833b017e069c0a4841b118a1eec41140bf817e20b44048886817f02fc12f81a102be053c223881f0a06108c2ac825d02ea285c4184175898605d212ec8ff114a0adc415414f82be097c05f81a1003e004c0b180af0aaa108c1bd8381116e0cec0a784c304ba20bc48a80a1089e39ea12ec5030776156406b414f8a06053c48987c51061057e12f842302be13ec45f415f8382057c45b41c1884622fa0afc25f0342057c29584c302ea2ddc40f88a5056620aa0bac83d08460dec1c088451f7e113c48a855512661bd42d58fc482bf02fc12f81a106f60e042618853089e15647df40d786f60dfc7d840bf83421c2486d81a1218a097c41e84f1058e02fc42680d7114e22dc19d828f16f5035e5c780d6817f097427881a104be1a5429f8361107a108c1be837f070202fc40f80d70dfe057c48e84c307762cac49689330f0a193c7e68fd707da1f8a0afc0bf01ae0dac16384f10342)) (q (ReplayFast.packedGroup 6 0x186030805d03851b76017816f20511b5676d8ed908ee3b7a369c09103851b462188ef880c728ec4cb83071479002600480628657002419541eb801207aa0a4c0090291053e004814e8d9f00244d746b3801227b2358c00914251a66004890a8d2b002457342f780120bda157c009055d039e00480e68d23002480c468f80122b0a172c00905c9101e00484068cff00245714653801240ea1e0c009078119360048f748aab00242aa4645801237a231ac0092079189600486448a9700247c1454980123dca2a3c00920f5151600489c8863b002418e45118012189226cc009229d03c600480f08913002488040578012015a21cc0090d3110b60049096883f002440143b7801210b21c6c00920550c36004904a8447002480d41ed80121bca0e1c009038506f6004903d18f906de0048063074d06be513851080a717441378095211900260298009036e33a40f64053835e014c2a58b0d0a8e2c441dd8b0a835f1a4469440538012319c69286b300a63524034854b028a34440de85a7035e0e3411183b70f2a1f748768afa844700246338d25028a06bc1c686b30a9610cc4c741af80a6352468881bd0012319c69281af0d6506f636e86eb168a1cc20d7c54b0a922c9420e800900d2169c1db87950fba43b457f40fb8aea16fa029c1b71b1207b2004c05300120c1485182a31829014e0048305036e07b40de81af00a6124c0a3405381f60024029822f005a0c142a28549099e19a485182a31a9216240f787570fca1dec18682e700a616240048305214606dc0f685450a8e14bc29886ab021218d430982e10c9903ee11180fb036e07b434786c50d0241ba111c009060a428a029c009060a06f40d786d10d6231bc1518cae80131ac400486cf195e1a541118c3b091203ec32940098d9e00246708695027e3202004c41f005a075c11181b703da151c2a580fb0c72194c6268d2906ee020426c849108fe352469b858901c210e43988053001110e62a585470c7234a41bb84391a4a013c142873e89b3088c07d84d88ca706dc40781ec883f088c0db81ed083e03ec4078c14883f1b3c09f8c048447088c0db81ed1b9a36e4698422388261bbc36e85450a96088c308841e8447104c0db81ed1b9a1ac421c8c15195e34940278653036e07b406a82230506346c0c9867e84db1d4c38a826c8d9f06bc0de86cf0da303ec0a346cf98f20a8c68846b18d6207dc60a85470a96313406686391322263c69483bb131913660db84d903d91ace2a285490a962ca41c68b328d6306dc4f981ec8d2b06dc0f6848f0a8a152434584ce8d1f06dc0f68d57164d192624886488cff06dc0f685450a8e38221eccdab07b1194e3298d308ce304ec12a46598062339a329c3af182919462c48dfc8c9f132c18a464d8c26185430b90991a11186e28484f31575110e4eb850913d506de2218545163e151c221864f0c36193427881af036e043c0cc83370a8a152c328843b0fbd19462218af88c9b110c2a3864d0c9f2c742798b188c9b0c1422181bd0a8a06bc2a5810f028e36e4633843b1aa215242a58b1b162e0e34585451189f2287c27b8a1a89f313e42888bba8c5f166c591461b888615142a38a028bdf15e42f144438d2217bc2a2854b0c360f6c70a86910c3617bc2a2854b08860f7c1ed864c8bdf17bc37786dd1b721842029c04d009e014a2f7c64f0a96151c31783d10bde316430683e11ac5193e1ef83db0a8a152c32784451a61193e2a2854b219e111462e462f9b7218bc1ed83df1a6219368678c5c8c5f173c30dcdb91ac60f8462c85efa19e34a22f6c00b1919176e238861f0d2e1b322d8c3670a8a1c2434e832a89bf137c52641cf8a1a073a2cdcdff163e140459b4075836a06b403a406380c616c2138c57d032d025604a85db04e11006063802484bb0afc4a842318a4a09720f5c5cf0b2e4034005800d074e0ea41eb84010b060f3481586f30b761c1465141038b1208c46058ac103d50006000800502050cae2cd8f808027004c19545eb802625fa2f4c013226116ae009861a8757004c1d543cd80260f322c1c0130f59056e009815a8393004c0e4457f80263d622bec013221915ee0098df08aef004c7e9455780263f7a2aac0131eb9154600990068a9f004c838451780261f52277c0130c5d13a600990e689ab004c83e44ab8026452a254c0130ffd129e00990c0891b004c2f7444f8026201a218c0130fe510b60099064833f004c0cf442780262a7a211c0132009009600980248837004c2c14419883209dc72c44199e1209ec7214417891a375220ad01d06a90fce371861087df06d43a041758df205d21f6c1f70fd90f9e2c38c1687c7031444642b398220aca1e7c5f5106d0ed601887c08703161c853437f892a0e0a1bec4411fe90dee044905686e717dc1e740218042323a1b8c0211a5d0dbe0108c1c86cb00846bb4361804235ca19dc02119710c7e0108c5a863700846b042ed804235ba16ac0211af10b1e0108d4e856f004c145823721790ace2ea8b64855b295c797429188824312004c00917790a3e45a82370566208212ec15703a244f20afc65302bd08de44d81e103c620342be85e2844f38f413d8f02843309dc1428e5283831a6c36641a78b32091c84841a3895a0e3a0a7c6750cfe1bca0a4c6090c1e191208bc1ab036614ac1a78198817f) (ReplayFast.packedGroup 6 0x74c2958fed019200f484f84d9126d0af601d8219057a16f42fa84b48b7b0af401d8219159612d64e08c34887b1b8436b868c857b086401d843d0b3212d430590cf034e02cc15e82950efd12d621e859904320dac56586d1044510f601d90cf034e3c6c0d3803b219e15ac21e82190bea184438789c1136e12d40588781001616f48a4843b14fe10c62e884308b7b0dac1d49067225603242b8c155050515ae7978dc907663cca25ac56b096a282a2b5c347068a285221ec03b219e069c2f380b3218a126c2b88f2e87d706240c081c2857b17d41479027002624dc0aa8488844f0c74823852e80df2b2c150403b834e089c2e8806f0d2601bc01d8287034e08641b5828f1c8638fc6658d99057a10f41d783eb1c8110f60d3803b050e390c71f8ccb1b3203544c542bd834e1e12037c03b050e069c11385d100de38fc80685e506fe0e0c2f1800d091e183c3d08c9280df069c11385d10862086201dc1a7044e174401d869300de069c01d82270ba21d146e3843d0bc501be01d821900de069c11385d10936404c81881b30e8e097201dc21900de44b40d382270ba20dac793803b057a1d3c6e383b11e3a377c2f282a105621a742f18b5d0c1e0caa15ec03b034e3c9c10c806f225a3c843a083ad1e363c741c3805b097e0e9201dc1a700de3c6c806803b04aa097214bc70f087501be0d3822704320dac147829700de0af41cc87bb1b8e183421ec1a704320dac1478f21075e3c6c78e83eb83d610343b543998ba21eaa15ec06f034e3c9c15e8f1d07621d146e342bd834e3c9c15e822704320a5c14a85d106d60a3c2d1838f0bca004c21385e30c1e1f2a15ec06f034e3c843a083ad1e363c741c381dd897e0e3a037c1a7044e17443d28693034e1eb46e382270ba21e941478599083608641b5806f20ce0e3c89585830d420e3424d406f834e3c8471e8029019a089c10c8f1d2292013c0ee806f0e461c4c3c582bd0ad6405478f83eb01020f741e242bd9e3a1d0c1cc41dd834e3c7402783751c7a00a406682270ba20a3c2cc841b04320a5c1b58213057a08d478885bd0a2218d47868f23202a07740728f1f07d602041ee843d0f5e1c5a2dec6870c1616f23d6c7a5034e089c1478219052e0dac3dd849a8f4b069c1138219052e0a5471e85d106d60a3c793874f1b8e08e40668029086217942f186030c1e1d7479485850fde3c742d183bd071e1f2c009474f834e1d166658f1a886310c42f14743a02a0faa0d3c219051e1d0c2e887a50bea069c49b87450c161d3c809878783661e1a12ec25d05720aec4d1474f8c1624dc2fa85d1051e166420d848902aa02ca3a2c743034e1e9410c87ad0e9e02cc639803d202606cc896874508891d7639085e48e9f1d0c0d387ad0f4a183c49b82190bea17441b5828f0bca0c742d0841b0a223704059474583a6313a37fcb53057e26e2141c1d10f71069e10c87a50bea1d0c2e8828505060a3c0d39031202644b47268269036608543a7860b0c1a1bfc244841b0b2a165c82383d30e8a254c15f8a4a8e9f0a0c14281a71c9a085410c87a52026031489687430ba240c42fa828b1ce2161c3d6874f088a1d746cf83b11cce39941d284bb07051d766658e648e9f163c30185af0eba1fa46cf900f188e399c617859f0e9d1eb63d282190e861744218c9b70bc9069e10c87a50bea1d0c2e8828505060dac14787ad0c16166420d86250c6a39cc73685e50d5610c41c686cd0cbe069c6cf802d0456117423d8e65093a38aa3ddc60b0ba2166420d8511034e091c85c85c08f5b0a0c1428e71045a08643d285f50e8617441b5828f0f821aac38389b70e4239cc3dd8205094e109c31a86cd1cda3994665849d1fde1eb471547bb8f4a1c1c10c85f5050a0a0c1b5828f0f76367c3e183b11cce0e3c2d183bd0f96129a3e1c22d04b91c8638381490d6a1c823e0cd010e851eee142828300b202dc732425d84ba29223d5c7ab0bc11eb623d845c8f570dac14b85990b761e9e2ab83b68f4b33f43a147a38d7a18923a1c27705061d0a3cac04101611e4e17981588f0f122420d8595063a1792199c28f06651e1667e82268f0315cc4f043eb9e3e0fac78e44b586962d6a1c2c4b50749089e1138279050e38e210cc219070a451c867877e870b08641c28279050e38e48a2800d201a38fa1c2c2191c7a09ec7818f1b070a45123bfcf1b04f23c123a0cf210766371a153c9a5054e25da10cc21904ee0a0c8a3874084330a0c1428219228a00348068e648ef70c3c8c84777984a30ba3a7c31d18491d2617891908e8f181c37f47459cd2399c1f58e6a8e8708643a0d0cf1ed50cce25583328e6b17341114731885a0842395c64501611c96385869d0aae07b41c685f10aed1c86216841a8e03050409981c28dff0a3c2da860b0912106a37ec57d03851bee4cd89bf060e268a37cca6b14de0c1c4cb46f792c22574183896c8deb056c27542c3857e0b0c58246f3879a139a377c6e709d91b7e2c48b9c88430a140698031146e02a601880a882b3144417040bd829a02f41b1407186ce01c40f6413782ba0564012412b96c210842198a5280af00f409581370c8a1b7c057817900ad1bae1a28b088d4706ac86f43cb86d204740e1432f93f20cba067cdfb019e3e6204fc3cb0d46027c20846df851e191401e84e9015d0d8e2a183630e41))))) (q (q (q (ReplayFast.packedGroup 6 0x17d408b807b006a08dc01b80b7204e06ac0d980191fda097439a81c706b508de38382370d76107a14bc041052e1b460208764852f097418a8fed101a419c020829720da3abc224cde104f60d8a14bc315101a3fb483386d1219e028e14b828504f6112405183b11b8508de2fa828b046e0dac367c5dd0e0e1aec34ac66303d9163e370832506010aee4a582b9057626b2107c05d041d045e00a811688ff14e429a847f12490c5602080391a021b0c35d82c903be0a2c11b85d106d617d40f6866309da0c542c78957083e127a2c7ca3d057e2532276c5f5051608dc1b5870b0aae07b2218c42d041d0d8e73a8e7f076236820d3cd4d1e09028e720827b1e0d010652780a3101a081481380c1037206cc2fa828b046e0dac02080790afe069c38384a70c6a144409e80f8834f069c1a980388083069c52780a3101a409c02e80c1035606cc145823700720d4c1a886cb064e13a40208196864f06ac0d98d3e852f33b413b844919a236620e3d163032d071606980d51b3209dc6cd41a7949e028c4068205204e06cc2fa828b046e0dac0d387071fee144425341a7949e028c406902700ba03040d581b31fda17d414582370072069c88a807901620d6c274819722c6184414b8418834f293c051880d04020814813805d018206cc7f685f5051608dc1b5803906b613a4351823d0626069c19281c50c1e11142618430838b293c051880d204e03047f685f50c221c3c21d841900831e1c05880410da1069e0518a4f101a0a2c11b820509560cba0a6c6a10835028e52785d106d600e416180a3029a40c47ff8700829b293c05182690bea0a2c11b836b00f2108c0a281410afe402c3678252822f002c08b40bd8f96198420d40a3864e293c2fa828b046e0dac01c8d010e0e010c2e882c30d761b2c36381ed0cc6155c6a981f72016002c006800f004e324c1a7814d047a081414a80130c6a1f2c80e84a3071e31547fe80a3034e0afc5068b4316d22d8c5b38b53038a02f20d3c9850f25028e051876e829b00e452787070d8e1b2c35d89b70bea084c1b5828b225a404c4ca84450e8e02e427684c909861a540d381c7057e28345a18b6916c62d9c5a981c50299071e4a189a91372267c4eb89cf13aa071c0a6c14d06c5069e7008f550f42163a051ce011eaa1e840d386fb01460afc3a78b588f430ec47d28fab08ee3e9a3c9c94313860294730458f8f26163c75647939c0240e475641238246118c267432986520d4a3c3c98b057e2bda193c03904aa0a5412d8a4f0bea0c9a221c44309e613dc4ee47858c6a128a3bfc3cd1bc91d3e740866f1cfd03c6078908e8e8f0cac1d347459dba36d41d88ed28cc7198c32f841a82b70f340ad84ec8e87175c0f647358e6a1d0613b82851ca91cd615684488e47398c1428f148e2f00d463946d19fda419c68e82771bc11a26158829c896b174420d44499e1609ec724443183da0cd42888666864f0dac14f868f05870c9c0488c92850f1aec36181ec84f319ec34481ec80773e2c6f983af1f0d00e601d803903bd01be38b85ba807300e401d900b001a45143918d530da200e401d900b001a45143918d5304f20a1c72a40398076402c006803904821cd401c803b20160904218806e807300ec805803908620b0c02187450076402c00680390862096410282c30bea010c14785d11926106c3a089e0858710c401d900b00720964102800b0586354c4de801b074e33f47f644318076402c007836b047a12d401d823d225a092c805803900160b0c6a989bd00362dcc31583a708920a7415885b1180d0b0e01d900b001a10c412082c30e6b203480985d1192606cc3a3406f8072010c351806e886300ec80580390e6a0a1c13c872304b20b0c3a184311fda419c6764431a01600e42fa8259040a0034021828f0ba2324c20d84310e83183c3a04743858617d439a803b201600e412c8205001a010c1478f370e0e129c3a187458d46409a3a1cc930e83429424442c38e6a00ec14387231aa60b0c6188e608e6b00ec11e836b2016003c39a84b58bea203480985d1056206cc2f28707096a0c7239ac03b2016002c124823d04960a1c13c8723137a1cd4896862b19da0a640374735807608f467e829c8e4707dc01d47178e6a0a9a368ce6504f63daa34bc1330c891a1e2f28697083516f62ab868c8ad704bc09c81c28037006c7c345318d620abc2f244b58f2641da1ccc3991cd50fc60498c748733034c0668df4857b16841f842a78f4e178210cc1f9034a144417c86b10835074e15382bf05522b32011c0230a61069e4da82bf169d045e00b857e807700ec0d38219219e0af48968cb319b20e640e98445016202cc306880d2026002c01e8255126e097408b8d1d184a0e9a1ccc219057a00ec1478399096a17d4305880d202617443c38936896b0af410c8cfd15960a721ccc2bd0076433c0d382550ad6097215ec03b04320a3c15e8399096a00d461a8c73010a27048138aca873318341cc913a896b00ec86781a7096a3c6a2b8c1b30356066225ac03b0432433c0d3836b016612d468e838f20ce3fb40648571126d12d601d82bd043212d405985f5138202c401e85bd1fda409c0d981ab22c606622dec03b057a02cc30782190bea0a3c49b815509123cdc18e85a1094d12d601d82bd04322b2c4e081d38bce112c22380b10166) (q (ReplayFast.packedGroup 6 0xf8479242b98ebe38fa154c2e114810a5e1f083db1ced0a563128642850b19842d2420d8bea083213dc367038509de0168d12826f04dc1ab426f8aea190a135c3b31b9509761d683af1ba909162ec826e840317640f641d580120e140e1406380c6265c185830883a7165433341c5840e04aa0c3c34b0dd504ae2ee84270d29048e500850f162503e60fc81a504222a5439840198032293a05dc5b50c0e1834147841b0876173c3b040a38a22153a01cc663060100de33190d4803300e401b804301f202ec00c860b0c1a061c12e81231fda409c20c81ab0256028c24e8562830f00dc02180f90176006430685b9030e203420c8245048e08046aa81c51309061e01b813f00720b0c01b804301f20dac09e856b052a094201bc0f906d60064303860b051e00e401b8123204e20340dc80c50b3242ac8108219057214ea01bc0f9003200dc813880d035606e412290e8806f00e400c80f9030e16d42dc836b0176181c305860d051e0cdc16185d1083618d401b914903aa331486d81d304d6407c182843b0bc20afc3ef899284d703e400c8039030e182c303836b051e16d42e8841b03aa332c35183cf198a183401b91490c6a0b0c2dc80bb03a6407c21d8723130a0afc2f041d580320a3c07c85b50ba2106c01b860b06d6181c31a80390b72183413581d303aa34cc2b1426b9a661e120e9c4cf0b06243a0c3d0230ff61e82091c5d102461aec194412386d6182c27685450b8100de1b586070c1618343b580c9225600dc7b640f9817603e402182a3089200e402180bb01460b0c2e887a90ad503e605d801901f230f4091828504ee09ec61b4123a0461fec60440f98032182c30680f9198a436c05d81870032183401c860b0c0e0a942da80f90246074c15d841883a715e414786a90586451487787a9002a0534347865f1b59061e6a980f88247006415285b512ea02ec306828f094e074c6a983831a02106426484250da103e600c82a5051e00e407c85790c16183409181d51906158a091c60b0c0e15e42dc85e50af61b2c20f40f981f202ec051828f00320a942da841b0b9e074c25385b90176183401c90230ff617f4154835a81f3006415285b50c0e182c14780390d520b0c2e8914521de1ea420d800d002a0534347865f0422225205dc0190c1600e409180bb0b2a166407c40bb8072006409180bb052e170207cc30d080d02ee01c80190c0e048c4e080bb0f2a3214305828f0b7216d40c38433036606ac0dc80c904d6051c12380350d12203407c857e84d716d42dc836b0c0e182c122830f0d122034135814d0b061e4c267443386d6409c009837b083f1f2c3c284ce830f321430690f10165048e04b8019054a433c09181a503f2061c0fb841d827a1de20c3c1bb035a07ec81187fb028d048e01c8187024602ec0978644824700e434b80190c1a182c01c8c85228e0a940c385630da2433c4ba812304961d9420f4123824607dc1284187830e02ca186c37b10190aee368876512e90ae638585b30cf20edc0388352852f17d41b589c101761a2c14b87a5061a409a095c2bb025610cc20e82b9134d1eae0488cb48f4b03143518321806a01ea14bc36b052e0a72091d0a518d616aa07cc26b0642106c09180f88f43090402186a320251e4e25f86670f0b18943c242a983a231ac4c282bf05522b123bcc13f04a11d9621281d28e832b7c29a46a589560cd2350c0870ad516ae2cc8548883f3cbc13b8f7087e71ac42f1430d86f602245aa8690852f0dec348418d8d421a942d5414d86ce07b4186814c806f12ac3e5401980320a9401c8037083e00d466482970032433c64283f30e0e1aec88a80b30162061c0c6808500ea0f2c0e180410262094a1f9c037083e00d401c8cc900320fcc3a04697806a02cc05881870d2d1d0661a8c25010a05040a283cb13e11cd6383812903d9107e01b83f30072006466584490d52107a37dc6b10bc91aa616185d10f521c02224cc3d089117865818b5115f22c0427a912288930a1413b8caa850b329c1428c40883f00dc66580a287e7445401b42ad8d62178211bc6a7199d071e35886a8834f0ab47994037803200dc152412986560ea432e84a681471d040d34037851e0a5c00c8039025200dc6a9804307da402c005800d228a028c38386bb12ea1124195841f094e0ea42f987ca82ff18d484740a3803200e401b900b001a4514007800b00860fb46a98129051e0a5c1a989750892074c61285e509560ea42bc832f05c21994358870f0c1e1b446b5842504f639e201bc129052e006401c825504b607e40d2897501461c1c35d8037085a1de411b40a3803225d412d825502520a3c01c8353184a028c68084ab0e920cba094c297003200e40fb825504b607e40d281290e0e1aec01b83f3085a061c0bf8548825307dc12a81f9034a096c00c9147052e00e41ad8353030e05fc4ba90cf038e419c3a4838f23220cd4094831507fa070a368ca65057e298a05bc0b702b1107e3a38a95074d028e68080a287e7454414b8019007207dc12a825b03f206941ad87070d7600dc39843158dae0fca155c00907510a5e00c82aa846f006412a91911a3a0a141b14037806e00e20e3c0191a3a09dc8a38de0816f0be41798258806f1aec3618036808310b42a4403783f2069417a85f903d9006601c8041052e1b4418a880d1922) (ReplayFast.packedGroup 6 0x1a24533430992d22af41658a8886030c04575830914dd0706384851f0381213600c8a7c9097006453b484785321ea23ecc7b10fb21c42422c30f18d50f9628383e489ab0adc26a829e90872c8c57c833d15dd1d0e36c8742839b07344c448418e620952417ce0f105d19160df86f10ec118f60d5863c868b15d41a28644907f20fc50140cf819e39ca41fc4f50a1e281241ec761081617ec1d4483b8efa0e0a415c709084e2b4a035c17300d5110e221882a907300c467248378802103a16ec36705b920d62c38bec85370a6c8c8483393c6260a062cf6d018a03241d247f58fea1fea418c4bb226520be5df850317d105ce0b881731c5d20b635a86bd0c99040670d8e8b1ed23d140268100905727644f784fd13d1209e74580cd1c3520962ac82de904708e41168dc8904336f40668e32903f2c5458585191401194e7f68c551241101e2038b0f1f25049e0fc81a50aea049c32940c7818e084240dc2f1141d1dee3bd825485373fb4833844f1e560a6a40cc1b30356065240bc2b7053d203e0478c748803030c200480b958215a2404c05d081d201e16d909a9007103c061871081af1b6c06b425f8db2097a1cfca9b0c710a161cf828490031ae43138a8a8fff165415747fb8daa3e3a3fac17102e638b227bcb3109ee2cb23f9c3df1f1113ce279850916751fbe36c87ee8a2b166c59f44d78a2a135a3f7c6e10dd202f23a1c6e10dd21bb405e40ef81de0b8221bc4370e8625e23f6c10f21291fa62749094830b0614395421783120604359406380c609640ef82168e4b177439247e79c0e3eac1d88fc880c7181c03183b78b6616e4385828f0f8a19dc1db4217842e0f423e2c36b05491bfe61282aa8cbf1bfc549463d836606fc24e421d802a324a031c06304b20f4410e8cdc87a30064516430792d202844fd42b18a16297c5df40638c1a018a128c99715fa0c1c574408d811a15aa0dbc009038606dc061802480c70f4412885b500c6010c805800f003217e415886f90f8a256a158d0a5051e0474158812b212a0d6a158c28f2152202c32f86d90dd2198c17182b121f90e661cc80d301aa367a1e8c1f700c50c2e2148b9e84a3077c03142158cc6202a031c251042a0a3c3f383d103661a8c3f4830b00c642a4405865f0db21ba42ca8dd70dd60ac431e866306b6173c0c882968fd31f1400c894887a309441e847e784a234143f3803d0bd20a923f3c2510d460f42369c08d0da518f6244863c8fc703ac1e04095846e0254492426387460e942b9826282bf27344e189a1133a27140af89c6808b01141d48015018e1c443b047dd8032259234cc4af0d311f0624882948df717c418e4331866214ba1dbc3b70df50ac614785d10f820ac23edc01912c50806638820105d51f6604781c28fab27dc0508960872345341c88efe8fa3190420d47cd8c6a11aa10ec21d046a37722f4c5f50bd1017e02f80448f933d6c24490828607419c1814655a2321042114c6551eb50856114821519b51f166ce8ad68b3f151420d43039a060e8c234859f06051eee2ff87ba8f871b1c2f247c18cc605323ddc0c903e518f687e841a8c6f166448c45698c7a15a431b42ffa1a2005c17f4743885e10ac4c94539892214e2203caed16290a5e14b87bb080d1b5636a8e7d02e238b236ac17302da3b6a354c6bd0d6a1a522a6c18b0306070a1e8c2c920260a9216fc54d0daa11f4354427b8d3a1512079c74307a103be07980ef04f60b7a346c7050d191d0e2e987428baf174c2eb82788f7739e41ef8fac8f5f17e415747ad8a8e10c23d2c28f076d10de590898d086e2c7a3b2c76501291e867fd8e608f2b1c142de469586d21a523bccf971d1605b477541e98ebe07a23b5cfed210624823b2d14920291d7e01880331c591bce23086f28e7f08942df43f38d7a0fca391d06b08591bbe216841a8c533cb479883df1c7d10861ee842080e31c2c0384013851e004a2aac1d10aa904061158100852f104c14b4301860229b229dc5cf0a7513e628784f88bd318a42f445f780323032227c28f089d0b4600c82d0859f0064167409f8bee027a1f6c04307d90f8e08d83e28dd71774147841a885b07e4216437786ee1cfa166c031059904060168100803f00cc00f42c5950e28cc16289668a2b142c28a8a208da339f40698fb8807300e40f082fc852f0a5c203430b947e0c2c57c46a988f23f0a051c70b03ca181c05145519b1a154234bc5151452144c5104679803a057481646618e161a3228ac5150a322f5a316c3cd0c59191631a86f28a9b3f1c85986d48a17153451184d70a12142c50f44a78e0e129c21387ca8be317c414785768c37374c12941c58e0e07e40d281e1038902f605e81ec8bc3298455c412b86d21c1c095457f950215fc5374229842a371410f8ef6842b085411582291bb10f4e04983d28b4b107c5584325864a0f020e3c157038d137626e852e86170c2c4cb457f869227d22bdc3ad1c21071e0da83ef02aa071a29dc5e5201a1a6c276c00d0e2111ee23d8f8c826f15f409b44dfa2ba11bc11b442d834a10b224ec32b0555112624085168867455430d8ab4883f2a8c54e44079f7241e473e43db8f4e17021c2c70b21990d2e1d88dce868b06d4377433f9e4a37dc1198f9a861b27fc1a38a0886130cfc4ff430186720d144fe42bf89be463215dce3d1e42))) (q (q (ReplayFast.packedGroup 6 0xd9c0e881b90532065c4aa85ed0e560e9401a86a308a21a0c16f865e85330a641a784cd099614bc4078924853306e426584cd02aa0d9c0e88199032a0e4416e8217124a00d429786a30d3a421c14c8278831b0d9c33b828f0bf21a44038818d0591126e0318a6688e31a1433b82ac886317e424d81070cee10c2227c771218510c63858226882b1b64179815882c30dac2ee828f0c12109c3f780c50c1e3fb4896857f04f61dac10281610f920d3c37586cb0c46105210bc5ed042e02ca1f2c38f22922022022c045100618e21eacd5304810eee1dc86cd0bc90ee62e6868685d7182c147838d0a8a155c2e0421da042087431b42c38b8642ac03142bd8032035415e42bf80b20c82136c58704662b6c1d8826c857b0ebc72e423f80322e1205bc0b72289083e0498700839717e400c89490bee02cc15289c1016230d401e81cb0d12324c7f6829f057e06cc0d581b90d620af484a41cb803217e44a485f7054a1844059885d02aa072c22080cb057e309467985d1041e1a940f2844e839718440598155138202c401e8c35219e252451781cb1462025c2098a35088a1c0c7f680c9225a1744390823f050628cc13d83b907c90afe2fc86110166111406585e4847f02cc0aa85ed225a0324141827b0afe0afc823843105ea0bec84a419f83da053c88b819e839b2c0c57581cd160208fc57f424184960902148c28f001e005c682827083e707cc49041bd896612720a8c2eb0f56065a065c1510196039e264838281970a44065852b01ce0fb403a40e785221aec86286090e120a3c2ee86c701ce298406585610a5602f41dd819703660b0c81381bd10520b7c67b43bba18a0a4435d87090bba182414786c701ce2984065852b1a0a092441482df10950b0602086b3026a018a148c0cb218a1584295819d033206cc0aa893702a2409c3334151a18a111c06590c50ac214ac0a881990366067414880e7044a13ec2f6841109860ea20a8d0c50522039c53080cb0a561b1c2f783bb0366054416084bb0f2620c2160c5ef07060b021ddc5ef0ac2065c7b78d0510620b0623882df0581039e06590c50ac214ac2e78ff9032e3dbc8c6905115060a441fc85ef03ee01d40e184c903fd032e06590c50b9e3fe426485610a560eec4078b4907aa066c006804301ce04f4349813f04b61f121ddc0cb218a0fe414883bb0f470dac53343bb8196173c7fc856a819704fc53083bb027a1334065804304b60b221ddc01909920eec53c40cba18a183406544fb8dd21bc41f980d687a741641e98196877729dc29584d1052229d45398d43077613ec31c8fb08cab06e432a459f8d8a0a5216cc7070d6a177430387a30b3d057603c805903f206940f082d9004a10040ae8700884f0dac38381ed063a109c1029030854f17e4153480b90161b7a018c03116de029a028c59100a1206600e9144902f17e440b82a48fb7102420781b90fb109361aa8537124a405411b42418482093403144739ece16ea046c10d0212078c012857d011909ee0628920849318d405e847283bf106c13d82ea816f077c67e8d5303ee09241258043016e20645b9832d87321f6a05bd00b001e08f42e890310bea0924125836b0c1e20bc19680b703d920be11e85f50542179240cc23d049626dc8098819030d20268c888090421032e112834c80f7003c00b807a80ab01540654285850a129a413ce1f0136369a411c729035d0af603082bc9003369c74a83b11d091cc60f682f50e6110ae5478a9908562a5a2bdc801076615ea400cfd5075e38923efce1d1fc60ec47e847d587623a0a1cdc38309760e6a35fc50f0f5d07fe25880f080a30a3402881fe8b4b1a0435f43319b820cc220fc41f0b490cae19583a88d7f276c32346b78d7e1adc1f745678ace40923ddc1e100ca0092272c4e505c1194e0fc81a518d642942a446018b4a142c20f8aa088672ce42198ab889731d0c25c457f818a194a0c3c1870afd1396300815883e70e3c0f987bb1ca10f6607a809309ca0f6220ad15d0829125e24b81468f5f2ae44278aa08ef320fc3bc47938bc62b2c112900d0b9e002c89f4779940e2cdc2818b1e8e83208c645430d803229a216ec0b303121caa0c3c1870619056616e8158860f0c1c3ea81cf12dd05d64b7896112d205d44af441f883e144c55f46678032307a0c2c0b3007a0612316c7af05bd083e813820f0539166e2f78646816b02d46e8453590a6128a28aca6f0fbe29ea0e3c667038d031e063841089eb13d428a45078a7a15042a18bc6806f00dc10a4501885a08421c4c495071113e641f8a0689eb18bc2cd84f5167507360e68b02835f13e40d78a1d1452140451242e583f2069430786090a0e0b92286c5350e8218b2284c851104d13f627e8df6806f079401b4507840e079227ec0cd1cdd13de27b8b2f167e144c58f44f789ee2c642848b2289ef141c2868b3089e713dc2798b3f09fa2cda10cc5dd043113e627c882e872340541c843258dae0c92142c5fb05091d762e688008bab175442344b583c612d22c9c6d90f250f6e2c983da816f1b6405b41298db204a2390c1e10eb908660f0872083cb079410c43258dc60c92392c3670e4913de27b8b2e85430a8434481b320ed04462be819a82170444085802480d701ac3bc4853833205440ab847290a303540698da6909f140c4fd451f8bf2) (ReplayFast.packedGroup 6 0x2a34113846122ba042c0d981b5081e07ac159406b80ba011c05983d5051e16d41dc821d0c1a106c25a86eb0b9e02ec01b8419035e05cc4fa908d090a0d5c035405d87aa0a3c2da83b9008e087402e84b50dd601c405dc0bb037e0532038c0b30c1a00dc20c860080bb182c10e85b90706133c14785b50772181c27f87ca808f08742dc85b50c0e1834305828f07720f5402384cf0706017403a84a7017a1f2c0a685cf006e42fc27a405d843a16e402384cf07aa16d4303860d0c160a3c09f841d09d20404032820300ba049c05d86eb09ee00da023c10f03a20a3c2da83b9008e0f540388075071a16e43038175051e164c422807900ee1cac1384175896e04cc42281d2829b0e3414785b50836173c306860b017610ec0d981ab037a2e2a038c28f0b6a0ee420d85cf217e1bac10e90cf00e202ec0d981ab032d01c610e860d09ea00da023c3d50c0e182c2bc810f00e2433c80681a90016011a085c485079a089c27581e503661d0c207838f0839011e2da821d0b72181c3058047219e090405990cf012e0a3c20d814d042a042c0fd414da19e0a3c26784e900ea129c2f24047851e05d402384e90339011e0ba828f0b6a08742dc86070c16011c26781d109d2160c0cb814d036a129c1a9404782ea0a3c2da841b13a6011c2c1845f05fa12e2038c0750f09011e0ba828f021616d420d821d0c0e183430583a903a2427413881b3036a1eac03c840f0f0a1fa4023843b083201c20bac28f0b6a106c0ba82a9066212142318481004a090403c8048866316d419883a9043a16d4303860d06a24574022840908760cd63bc803686630a3c2da841b0c0e182c2c184b903ca0bf61d385e505c3181c306828707ae1912159d17b09450aa60ba828f0b6a08742dc86070c16133c2c1814d06a105d614785b5083608742dc86070c1605d41e682a9099e160c23283ef09d50aa630585b5055105d62da860b02ea0aa62f28299851e1f441dd4175851e16d410e85b90c0e182c2678583029a05d42538279870613fa0bac21d0c1a00644fa843302ea14241c386d0843b183430590da842b433c103878483cb0f341f7901e82e716d4147841b0dd6208a080d02f03ca340a038c0370546433c038860b060a436c28a4071866e05cc0ce89f4806f00dc3459003028a3ee48678d53020100de0388d7104f2182c3588607051e00dc1478599042901c613c8f850032181c14786f90b7201c410e8689054909e67c280190cee1be413c828f0cc61744148d11b0ccd09e62ca86770b8108a634f83450c6a0fc427542278aea407c1f886f2840f043c0594195831a065401e80b0824b049417e4057831a015a0cac0850d41063e0c7849318c63fc20c6c7a302bb06940fc813d054604fc03140f1827e06940fc917681df032c2f040c58836081c10a40418082450205fc2d91059027e60384710b75025637886db0dd2181c156408d8e1e433202ac05516122a0419c8af480ab1aac61f8341068e2baa020c15506ce0a3c26684c50996010409f8109021a15ac15b840100aa0644198839108de24942978705210e1c94046805d1022139202ac4cd051e0104084815506ce15ac0868401088a0adc2658d43027e04bc09e81d1030a2e541a7805510220184274808f052e1f7202ac5e70e16018c2278548808313340aa83670082111402a868f06260324152405583a20d9c0aa84c509960104266844b088a1c2c2f980550e02032406183f9186a444c0cb82270cae0d9c1a782270dc226ec0bf846f02aa0a3c40c86a480ab132c02084cd089601542668041088a112c2f981d106ce055426284cb012a1a8c208828f013e194c813870b0452053204fc70b0b66195c86186fb0ee102561c783fd0e021a3c02ac38300c5010626584c5099a074402a8299052201046e0852f012a03148a4404180aa0aa48a480410e16299a020c4cb099a0a440e88055055203c429786a7098a0a64492809f229206340aa8367017e01044088311023a31ac2a3815d0e9902fe14786210a2216f4202868e80830d9c26584cd0522074402a82a901e214bc353914902aa01042628299124a06340778c5305c2101413c80bf212a01ec88a89f081e305541a78527210e06547f480f085530a4426584c5099a05541b381d1055214bc382869d09390aa602a84c502aa07441b382ab0aea0e3c40884cd09960a64353890501dd0a460e884cd098a132c02a829902aa0d9c0cb819912aa0a448ae834f05520acc1c782ab102236da159c5ed03a20a44262828f22920acc82983ab0ae6175c2e98c6b07ca126a159cb8b0bcd0aa68ae82a90566315407842b3948224bc371905308110aa61b386fe853305541b3846f1b820a64148846d211e1a9c11b90bf0aea0aac3b2429988de0d9c26e852f09b60cd420680f1055600242b987a9107903c620485d50815015626584c5099a074414c846f01e2015419840f188de05540cb82910bda11b41d286a7046e1d9485f4055831a0a6407881b9098a132c2378dc1099a05541b381d109ba0cd436982b304f2425402a8385109903c626284cb08de37041b381d119e603c214cc4cd031a132c0aa836703a20a6426c87010796075408c82a9033206546e6845108610aa61b3815503aa0d3c2a2852f0d4e249480a8cf3055115160aa895508a214ae3c38a708533063426584c502aa)) (q (ReplayFast.packedGroup 6 0x16641e3401380be004c7558d531dbd004e03a8dbf00263bd40f386030032033470b826d12921d54771825b0eda0b3c145877a8027025c009860d1dde0064069894880eb332c76f4071806a1fe2035c60d0e7d017e71b90cf1dbd01766d187d51d1901566128cf30bca12d42e7829b1fda031a029c9b10b761ffc6034047830e2dca01bc1b31ff220f200ec0371aa6332c00a8255008e014c30481c504b6403400582a3003a01540b0881c80ab07e40d287070e6203e48c880190d3606744fa8a7314e229e44ad850301422002029cd531996095412d900d00161c1c1478611039226dc320897105e21122023c0371aa6332c00a825504b64034006800b0e0e121c36286cb0d7214a421686eb00a618444db804716aa201c4b8405383f206943838609088a058439840478e0e0a3c30889b71036145a022c253085a27c201bc5f9006e14a438380150c22111401dc1610ccd00de00a8707003a00ec2fc8611099211140b080370bba0a3c18780450d761b1c02384a300aa41140298b3d046e0d4202ac145027e0954251900b07da003c1244045806e00742648055027e0674022405580760054383801d0bf218442648445006e05841188047003229cc4fa87fb0a1e28aa023c0430ce1011609f801913ea04043fd403f851e0a1201dc5f903f2069401b870700761bac09f87848077081433340378bba0a3c01d8609006e1b842138666806f17743838015051e00fc01b87d1085a374a01bc03f0bba1c1c147803b0c1200543668043006e374a01fc03b0c121c1c00a825b04a607e421681a50dd604f43c2403b8bba00544f0403783f2069436586bb0f0a1bba00ec01d02ba02cc29681f7219e01d200ec5f9040e02cc29685ed1a0a17743838015051e433c10a841b003a0a1c35d86c703ee16844148249217e0eac12a401d98461c1c059852d042a433c10385ed0bba005414781990ae205542be8937006a00fc813801d0d521ad4420401d8a5a12fc29a4015806e004c00a8ca5006e00540098097198a0f540c781fb190a16e42da86070c1a182c147853101660ee42f28cf30312060429285d121fa06f40ba87db0e56085c01a86892006051a00ac0470026025c01b8cc507aa063c0fd85b90b6a181c306860b051e00740c48181008a00ec00a8085138229441dc83cb0e020b02023c013012e00dc66283d5031e07ec303860b0a623414257817e808b0a3c25380cb099d00ee01b8013003a062404b8cc507aa063c0fd85b90b6a181c305828f19e6106c29880b10772173c01a89bb108a418a00ec0b300270f5400980f1006e004c1ea86070c160074075853102b20be420e401d8c0e182c01b8013092633142da860d051e007420d84b50dd614c41dc85cf008a011c01d84af098626ea01dc05f027a015401d404783220d62022c0e9046e40ca00ec5b90c0e182c01b8013092633142da860d051e0074022804700be133c09e803b00ba12240be852b003227d44ad830b14e5017602a80cb060100ee01d832c808f0a3c2da85b9006e004c303860b0c6a197425384930b3e017426184930a66243c08f8109021a04e40be81b6808b0a3c305860d0c0e16d42dc80370026007431a86cb0322124c29b892506a900762bc84930b3e0d7400e81911a661b2c3528354803b15e41dc85e5017a01140e084ce802700dc2da86070c1600740098579008e0d743e486671fda40da02ec65d0efd011e30580470c0e004c00e80370a220a3c30685b5198a014400c85b900ba04ac33386f90542400c2fe405d99e6004e2da801d0dd6183425a86070032004c199805512b6199c1cc82470539004e0d980130ccd007614785b5006e34cc365801d08360ee402e806b125e0d4a035c60b0b7200dc69986cb0c0e011c00e860d051e16d420d83b90b9e01740288cc50a620064038818b037a10241a9806b0bfa0a4437c406ba0060bcc20a868f053a01aa038c2d3006d01ae33c894e80bb0c8c0c1832f06b10076303860b008e00dc365860d0af218d4288801d03660d740c1876106aa11fc264824c803b00dc3658607008e182c28886350b721f04699828f0c1a16d466283d500a2006400e82130b6a0a3c352835502c60ae43af81e90eb21cec02e806b1c5a0f7476a406b9bde03f202eced71f7a1fac7db401d9a66144436586a5003a01141aa852121c5007628886250c6a19743e5877f1dfe248c13a800d003a030c5ab81b70a9a15742864051803229ca023c037198a13fa01bc047001a40341ea801d002a01f410e85b90b6a1834305828f00d600dc02e841b096a1bac26a85cf06e6056c844862f035e17141098019083e043c03a86b11f463dc40288f5f2006091c10882fb0fd9017614785b50772011c006900d043a16e4303860d0c1633cc02e807109fe33cc14784a70c6a133c1cf8215052d01c63068607008e0034806828f0b6a0ee40358cf300ba182c2bc8695006e08742dc8071094e08a41c684cf0b26043c3bc407186d61f7202ec01d002a0034147805d106d01ae14785b50772011c006900d003a005410e86070c1a10ec05d883719e6017627f8734808f08742da86070c1a182c147804707720174035857919e60a6403883d7021610ec170876117161d0c31e410b8c1a0cd2080c9f50f5e1afc0fa40718c1616d4035857900ba33cc14c83d5008e181c306828f068a) (ReplayFast.packedGroup 6 0x15cc01b84cd0992032c26183a904de15d41d2813503a2158c36b90f10072028c064840315a211ac16f8095018b1324138406783a2158c36b8039098613240a386a3214a046c5ab81a908d215cc2ba883d03fe13ac82940398986133426480cb03a20a3c097813d027e0434135864b007205f40bc815502a605ec0ab857d00ce0e3c03180c50ac6018436c870d10861544067815e818b0e3c0aa80cb0abe111c1fd83a1043e04945ff81c680cf04fc01c817b021a0a3c2be815702aa05e40be81b304d604f409784cd0992032c0e8806700a201842af818b0e4603120c5c1d1025e00e40ab8220818b192c3d080c5069a1f9c3c181a08073043408484c303a20a3c0fa840104c600e2062c64b080d00e6266813d04d600e42ac813f021204340fa855b056e03c4228805304ba0b0a01cc0390ae607d426680c5069a09d2062c1d1098600e42b981fb021204340fa82b7099a09ac09e90f10aa6062a030c221052d00e62648109021a07d415b80cb099a09ac01c90f10c9602540284039851e042408681f500720adc200826b027e04f40e8844700c6018413a81f9018a434213ac13f027a0c9c0b2c49f04b60f4201cc0cb027a04fc084810d04d607d40e8857504ea0a3c15b8401025e09dc223806302ca00e416d82e484ef032c87885de84eb15d425480630bbd01de147807900ee0692138cb5f17560b2c4e1426d851e0ff402d81a484d7043c6a1426380120e9212ec5f901f103ce07d869b01e502fe14780be849f15840ea424d8a020952124c5f9053e299a122c63b0b0a16247a88e491d521b747a641899e9605bc752414b8296062204fc14b013d02fe0a580be807f052c01f40538296014a107c14b041d09060a586d2833f052c0cf423782960b6211ac14b05d508c60a582a683bf052c0ef422982960caa0ffc14b03fd089e0a5862c8447052c367422182961f62085c14b0215087e0a587e2843b052c3e6421982960faa0bfc14b02fd085e0a587a481e7052c079421582961eb2108c14b094d08360a58286817b052c05e420b82960a52103c14b093907560a581d483f7052c15541f9829616aa0fac14b0ad507ce0a5870083db052c39a41eb82961d1a0f4c14b043107960a5828283a7052c39041c982961e9a030c14b00c107160a585308013052c00441c3829607aa0a4c14b0291053e0a5814e8383052c35841bf82960aba0dec14b0d1d06ee0a5867e836f052c32641b58296152a0b2c14b0a91047e0a587b88227052c11140fb829607b2051c14b0385025641982b51302144c71d407b8296196c188807b012a1a341f9814b00f60c4432d80950d1a0a3c21c85f10d5102560a5828f00f6204432d859902ca16e421c83da80f701ec85c8621100901ee188865b036a0c4432d807b0226059203dc165029642e440880950d0a01ec188865b051e028c6eb854f091a1a8c08f86910bb20a7a051c14b0af2028a03dc14b048e01ec17183c1041a03ea0dac66102c9025685c82db10220a3c04a859d0b96106a04ac31121720b6c04a81b50a8e1c2c2f341b5900a10f204ac14b10220a3c2cc809509561a420b2c2c902ca299a0d7cac90b5906b60a586908357058422241a58296074437e419387ea098a0c8c14b0e5506360c6897d042641240c6ca850426063411c821f20da3d920c6ca8504260634110906d1bb90636542821320da3812094c14b0cfa19cc2db86b10bd60ab2073c37f002502c6306883a81533b1466280e701523b440588c451d9502c60a58ec5219e38ac0548ed1199636cc06680e7031a0064147841308760fa40c88ec900fa0204058872d0f160f141e185c509a6106c3118627071a04a20c8c14b219e332c7158db3019a063414781eb136a0ebc76340a99d8a332c0c890cf1c56063400c8db3019a064c1d98ecb05de354c7648e9d01521f1c70b4193a19e38ac6d980cd031a26d20c8d0cf1c5600647638ccb1b6603343fb8d531d39039e0738ec4825310ac671896a80e3052c01a82dd016601c409480cb0889063676290cf1c560e0c24a848f1d9e0f841ef8ecb1d9214ec8278cd50c1e1b32037c14b0c1a01ba0c5c45101e1052e13c818d031606940fc814b15c206420a5c14b032306341b4864e82970dac0a5418d89fe06ec0d68279092e332c27f418b9aa613fa0a5c01514cd008e2ac849106fe008c267838f0d06052c031917d0aea4602011c4910ab2326c256916307f612cc0c5802307fa0a0c37386c51375062e35b8a42831312340a74185895a093a0c1c6af1411029e06680a68303013c2c8821f19e905d6070856682e7185c865415d88f63e4a07fc17102da3a5a06fc16d005e037c30b831901fe0412058c0290a3500ae0588ea30056373a0a6c559032605320adc163000505668bc800504ed05363648538827303240f9412b831a0612094c6e90ca9049e3738324823f0bfc10541118dda04a2085c69902fd040607c8adc81fb0a3c26a40f9802a1842078cac7131503a614781d10221034e2bd87de818f105c063825d04d5031e1a58f34818717440f180150c0e30f41ed82eb0b321a7434482448177006416240b1805a00cc6dd40979e5e161c7dd407d881a299c2fd84090b2e1e0202fd12d0b464522009cedf00260e0c02f8eef00eb132421b405f87061df4009c013042601d46df821f047208d47588ef51d86)))) (q (q (ReplayFast.packedGroup 6 0x141c1ec85610011014e67885c91a4d00860108371011e040404f80671896014c63f806b1a760f7c5ea879d0f321c6c3c6828f00de34d423b845280df0dc40498d230a86150403790ad072e0e548208d41009e162c66b860d0b7e091c609406f86e2024c69180bb013a0dc40498d230836172c037813d018735041d88c12813b150c2a0858b073a013c04e40bb813a15e42ba837107623504306823113b5024e07684850fc212b404985750af216041d1846d07f60d140e4855f099d027e01081011a4d024e67987e080a700840808d27011e0084033810106e2014c23e8d3b00d7156429e80ba80a7312c04083710a8614fc029879d07921714067405386e2312c02987390fa6027c69d806b0f3e172467880931a66346205dc01914f5024e0b6800280d701ac3ad87690fa6027c69d85a70a8614f46788093206a006470b81db019232b41468cd71922304c06680bb12d1024e67887d3013e34ec29f871b04ca34d468c816d01be0a044fa8cff20ba024c18b85e70bca1d7407b860f0192070456886650435027e29f853d07be41fa035c5d1019d014e1b88053013e3192029c05300d635a404fc60d0d26089456585cd0225014e23e8d411a761834029809f0cee0894565821680d702046a0860d0a8614fc25086930d5617142a983c90cd21e743f2856880430404033808f018a0084035810b011e019c0628101004201ac6ef8d530232330c30680c30d25046608c80190f9d04662a1853f0ea21e2c08c860d1ad2033c04085c5079104663ab87e50ea21e2c1c184750bc6179c67e86ab0ad219a42a98d690b9233e2035c31f18ca354c3068693070612840358c390aa611d435582130cd2202a010c021054630ca010c5430a7e354c1518021193a3224636860d0d2601ac040858919fa17141098c77079209fc41c879e818b040403382a3018a3224619805107be331464b40c5811e019c0808119070611d48068011001a002c6a98ccb1bbe14fc29e8cc5023e04bc0628cb7024a32fa097c53f0a7a306c613812587be05a2062c53f177a1d443d98265018a14fc3a887b304ca1e2c5ea83df090235ea08fc54318ae30e46008bbd0ea21c4c3c587670b92314462185d119fa09cc2f2869d03d9046618f810b8636042c6628360821714fc29e83df17aa1e7438d87d30216008423e907e8217350c245847508a60bb2080c5410a7a173c0778371209e3354665853b0706354c806870706de007419d800b001a004411a871118ea0d9429185f3046607b405e837d14b503be2e780cf8bf200642a185410a7a178c2f2860f051e032434d80bd154e110455b40c98a8614fc29e8aa908822ae2062c4811ac9030e2e681ad0aa502ee7e0851d139d027609e8c1281331824307810a80cf019c02f8541219e0dc422584471fda130c4bd40938a7e14f4077406780ce017c29e8019012611147f68a2a8127006403384411692023c2a1853f0a8202cc5548aa714c212ec2608aaf154a18cc5564067a19e0dc202fc0190a7a017c18480670165017e00c9147126e150c29f805f016602642208b4901262aa204cc1550032150c2a0853d15562adc06481e480bf451c2e885f90032078c2a185410a7a02645558ab700be08442f240998ba2451c04680c30bc9023e0478c69219e351a049c6a715a1023e028808f198e354c6a3408f811e35b40678c2d05aa075c05d8cfb231635746a38093013202743fb8d930c1a413a05dc07f03ae351c049c08f1ada033c616802905aa0a8c1c182ef002611d46ae8375009e02ec22a80e10e31023e29f8d4705460e0c6a9801308ea331c02883df1b1e121c6c28455003e1edc68f879b1a660312039c07307ea023c049824f0889033e6658d46818b172467d40bb8902361203ec08f041d011e1ad80468093013c15e40398752100c08f4037818a01f401b80c5025e04042af80390986133426481d1088e0e0c2fa80cf0196082c41280ba806f0314223812f0bea074426484c30abe04040678039099a032c105812509920314223812f070604648099027079e00dc1f18559020200e40e883d3099a0a3c1288139026a051411e82f7034a24dc0244139888e183402887a103ee1c5c12d412f818a040401c81d10992130c2af80cf099a032c3258cf7024b0e0c412411b95fa2bc419e8b30823300e4062855903a206cc26489550986157c08080cf099a032c32588251095033e0dd821d07fe111c2fa80ce8203031401c8559167a10d406585590abe130c2648d0506a6137c8ae908d07ee05fa062c0cb018a179a067cae512b211b2062c4cd018a005406590550bc9031638780a38bf2184204ac66f14320f9a01bc4c3099a032c0e880370a4215642ad8095014607ec2fd810100cd028e01b852103a206c411081d1006e156c26180cb0a42156404a81b306bd025613183a3036a055483540378986074401b809503660ff41314095898600dc0c9855f0072133426480cb03a202544aa80a3032e07540fd8199040e046422083fb04de0dec0bf82df02720ad204ac0370abe130c065815502ae02541d1906b0369025601b807d8882019e06585e6806f132401b8383012900de26181d100ce04cc02d917d072615cc01b80a3080601f204ad0f10072130c26684c90196074409a8095032e2cf403081b30376031432582de812b17b426183a50752) (q (ReplayFast.packedGroup 6 0x5412a407b882610a4212825d0e1e264a022c021016500ce019804480df436c26740458dbe1d6439d87510f6611741328505205101060668e8e807b1c3c07c4023834e2dac76b4021804201bc36286c703a2008c0208045007a04b40c84045a13e15c417b8937010d010601181d100de1b1c36280210082043c884909f0ae2428417b8035126e205a020c06f008a01046e04045804601bc36386c5004224dc0228571010d01160ca802383a201bc36386c500422e540cd908502a6324c043402180de1b143638021008607dc0ce402180420a3c03786c50d7a1ad4363819d00461ba4087819e804701bc36386c5033a1ad435e828f004618fc05e8070804701bc35a86bd01f6070436386c5051e106c277859d014d0086056806f0d8e1ad435e86c5051e008c31f802100f60c4c09480bb008a042408680fc804701bc36386c500460c3c08e812b0175008e03786c70d8a008c05d8093002a01c205dd0a1213e15c403b4093821e166a011c0ad00de1b1c35a86bd0d8a0a3c05d8023012602f611b81b680471ad435e80228177421c03786c70d8a0a3c05d8203017a15c481384fb053d02f609685548177356c51c81b90aaa15c2056c06f0d8e1af4362828f228e24dc2e88dc10c4212d40ef8205014f024c12940018002205204cc0010e3901c609f807081270954098813b0ae201dc12a406f80de199a038c13d04b501be037808500e2024c04c809f021204342f48203014e03a204cc093010a17d403781f71382005461a825a8127024c04c40a782f6042408682b703e9024e0e88071051e0554843834f04d2024c0cc8b3509d1026667e85f90131027e0e88197035206cc03b90a481330744038806f010a0a3c344829f040606cc0dc80c10aaa1fa40cb80790321024e34e824280e30214038884d01171c1c044c5f501f101c604280cb03564202037c13f00e2022436581a9011607440cb806f03660922045c089069e01c409f80850e0e007436585dd011617e4106408b851e1ba43a181d1167a065c0a8821d0366409c67b918705bd02264268071027e067436086b90a5a022404280cb0bba09741478609012501c64268089027e021414780cb0e0e177400e807101161aec2fc8093817a133a045c085003a3fcc682870704be15c406b8f610bb60c741008227204e33da038c0850bda00542ee870701160a3c06585270d72414c2fc80f9038a02f434a8071088a09ec126408b8126022c0428089047a092c065801d0c12111401f84ce8127022c383825d0109022e042823d19fa421c28f408986260212043c2c9204e0a92037c34f00dd021600c89e680df1744120827280bf08942dd83b903590086147802100be18fc033c6b50295017e010870b0cea014e0e085e48043014c010860d219e07dc035870b0e82072a029c02100d6433c0fb860d0c1217b4189843d0e16096c10a8062804717b42804021804217e408340218c0e0eda00bc0150b75000600b80010042165c34085bb002a1382000c0170002029c1634017800201bc00b90cf1a45005e049801700be01a404280210a8202240118d41195a343c69d823300a634d424184ad030a068c237825719ae048467f82e9148d014e0448d4100be021465682330b0e021c63f805301d633fc033808a80a700840448c7f093201bc01e8d4100be02146568233002e01a429e8bbd0ea21e2c3d9805301161eec67f825703e200dc522408781c211e48bc401780be0214010868301120dc46a08cad004604fc69d8c7f002e34d405d80678f7a1d6c5de40178046008430f8483095a0614033846b002e03d4830826f0751017e04280010042021c8b88d23195a017c09e81450f3e31fc687875b07023502043c06f219e304a042c1f700dd017e1b8806f051e00d40298423015a00dc13684448003024c053800100de017c035c04f1869017e04480c2800302240008d350112024c0428c1300d61e4438f878f0f360224010861f00de017c67881810b92335c69381e1231a173c30284e3013e10b2042c093011201bc0278035015e00dc042806f006a013c057828f0042120c29f85410a7a2e245be8b97171a11145c985130962119c69d8401043102160378035009e02bc01084830a7e150429e80cb171a2e4c225846701322982027c085010e07ca016c213057e0632000c06f219e00840008c7f093200b2000c04f08aa1ef43da873d0f1a150c2a080bf1a821634000839c817f029c1b8404f88ea00b405f837108f234ec0278cff0ab2008431085410a7a191c2628b32809f00841b8806f08ea00b405f84791a76053468c80e10c32022c3de877505ae0c5c18c893719e100b6226838b00de063c062808b0f7a1ed43ad878d0a86150409e813f0086304c6878cad009e08bc016839d0aca07ba062c06f007a008429f85410a7a33fc3cb8de303e209f48ae803717b102fe0378ff318fd029e01086810c1a02fc23940a18142014204fc6bd0c1e177a037c02106fe01ba047c0190052029a037c371013e34ec037805107be023a05dc47908a9027e01086c501762ffc49d89b30b9a027a05dc371004205243628648813f1b14248814f0c8502761448de6812700841bf8370811f03bc693408b8c32039422d408986fe0082037c02106fe312a011c023004101ae2a1854116e9014e045808900a5019e25683f5074a) (ReplayFast.packedGroup 6 0x1aec0da893f06c501268b187f5007100f61c1805106b6061c2958039a2c63e3c00d8073074a1fcc8a88e64806b41a401a80a5060d00d64a08945039e251a004c009007100c6111835a804b2b2c02f40238046452453385f31716173c4e84023810a084c012828f08a22134301802d0516022c04485f5011a41cc36c8117009204f400c8b6d21ca16a488a86f70096025c0d38079059a0db430e813703e60adc06c802306160142016c84d010a084c0128451003204f401685f9020e013c024830d009a00f40b18a91006604cc04f807700963dc427880b900fe00d40bb81a700461f5c01880db01ba03446958098809b21342fc86110e0e114409e802d003201342d4804b13ea05b41ad861c809f17443d49145012207ca026c0850e1e0972025ce79004b00940284035a22a1142016ced71da60eb476e402588a200940fb8145009500962288035009e02bc0b18057005a0a3c1908025006e036402681f70045013603d84368047025c011404b88a20164129808480930514228402b8a161a5c0154029810a00a40218070805300a4084810d002a0122014c02903e9012615b8a66805300840248037002a06cc0d8807702f205ec087815702c6084c086817d051e15f402580290886112c1cc40299cde37dc01484fd00da1c9c397808f01021ec47ca404982ae05540bc817d002a043c01b85a5027a046c21b84f3009201340e68989098a40fc08a404d867a2bcc1658986809326645a082cb16110106370811080670064515402f86162124222402b8562135a001c0031dc1007e0f4820a802f1d7c71f802f1d3d001e20980068027096c00a86811565003e4fa816f0091001e0038075001700540424007891e1204000800700ea0c5427384eb0366204c1f840078002132403a843b201a13b45c5400594b229742898a5480070ec41d78eec8003433c6628383201a002c0008003097e30941d440038d861aec11481eb096608342ff85f314cd0006001900d001a354c1518ccb1fde0e0c23a80170c620dfc0008005000e003c2c489df0d5e2fe43fe845d0eb60ed46cb82331c69003e00980ff01c2041439c8757001e00ac00f809d09a21c44669402b9b5208cc74c400fa2b61e241448e98800f0dfc6a982a3002e332c0018631000200141c18475015203840038e731f3e37ec0b78587046602aa003c475002e354c01981dd1bb5001600380051c7a01441ef82bb05de3c7a003ce4b00a20f841ef8f4905de3d02002cfef000a3aa4713858500a20f841ef802b05de3a82002cbf90b0a014472483e107be3d1c1778f3e80030de4806800d1aa63fbc1c18475104e00047238f251d4e3d4c7a88b8101c218542c2873700a21ecc132845709a21294388838f1e7a3bf404083bf0175000600080a9067e45bc7ce40018002004c7f58e9701c220d2000cfef0b120004070820917da1ce474a87571779000630a8fef1c663bcc14482330cb2040c336866b009200040ce8e33051227d2000c45d0d5a1aac71983b50eaa1db43a887b30ec60a2464a858902d6059c1a1834903fa3ad4002800701c6003c759826704c2171c14580010e920a4c727400f8f7e180c41082d0800b38cc2c4861508b2115c26884a50e220e3c7738e4f009a0dda001c63100060a8c778837f1fce354c7a5838308ea332c8068827002e3f94119858500820562001c38308ea332c00b82a30c62354c1bf80b51d2638c47228e911b4a16145de82330eb21d5c3a9873b0fca1c540018e890766020c0078e6d0d5e05c41228051015615b400285af085e2dc2007c63107064034007800b015a397c0938b0b103e048c36184bb045102b6318838308ea354c72280171d220dfc7498ccb1b4a28045de87570fca194428c805081073a246d28e3102c602ac00280d516e1000e31880b51aa639146658da5002e3a441518e31177a1d6439d838308ea056c05683e9016a18c41778e8706fe3a4c6a98e451996369400b8e91054638c45de87570fca1d6439d87510f164034008800f070611d405e80510006140c28c82450ca215bc3098e5f0792020c3b98e5a817b3a4c7228da51d2238c45de87570fca1d6439d87510f1608cc2c284751cda1abc0b882450ca202ac2b786131cbe001c1e484d102e213e40c182e30b6220aa05acd530546332c7f7838308ea005c318805107c20f7c05e80bf05de3b940b780b4817f3d0c70c8ee90b0e08cc0b78bbd01561d640038733011d02d61c1847519960a8c3188d5306fe0bbc7098f3b1dca02d42c38019019a02ac0038030817b3f841778fdc816b084c119823b1e9e3a940c480b51e2e400482d82e702e63c3a00bc017070500ae0158ea317f23c8205dc1d90e9502b61cd8444802f165c8068017001612f48b940a78f420142049cd3912c1005e00b85c080d308b42c381ae809301246628eb6809301246a98eb680933adc74d80691c5201247608e170ea21c4c75f900d00a200341ef80931d7501260348e291d7e012475e860d00a20f7c8278eba8127024c6d880491d7a0bbc63a88fb1d7101260248e2900d3433c75b40498092024c6d840499d6e01246a98e9a80933adc024858901cd012611580691d820a3c75b804908423ae40e18eba80d33adc20985a700d1024e6658eb680d33b0475e83b301aa08e40348d5304b62542033c5770bba15d40338794810f))) (q (q (ReplayFast.packedGroup 5 0x27d45a3816f00861d12002c001010a005422880050712004a000c0030012419c013800900021dda004c01b010a0054008801d062a0e3c7e08ccb0b462d5c0d1805b00020a3c035805100f2050425f80090dea0182004ca4313760504004401d803600441c784b30c1e07042f980291996168c5ab81a3027a000400181d3003a009400c84bf14ed007600e8329053500a607d84b30055004604280150021006e0018085002a096400d8043071e12cc00080290c1e014a014c01b1aa6021400180290b462d5c00a8001005a42540c3402d96e614aa014c5a316ae17cc000828f0006015484a80308037021400a801a804f0084031401d8b1e0d4a000c28f0006000401385f3003a018c03283bd03d9007601385f30e0e0a3c001805b010a005400e804103da019c0df83bd007e133c220806e804f0004383828f0006419c0318c7b00b602140358067027a007402081eb0c560c0c1c986b90d6a03cc25680a705be0942009c003002500963b7823f02ba02a2010c37f00090046001861a801f00a404f400d827a39847bf8085013e04f400c800e800f01f463a40059aa6001400882a300a2433c1c18631198a40346a980b108ea001c00680271e923d0c7218ea31e8a0f7c0ba8f3909a21c4200dc00304b500460f38ccb0006021412d8085201a00540088024800b332c0b280038cce001401080031a023fb2001c00310990016042884d002a00142ee89e1003600644268005010a007453b401b909a0014042801d070602cc00c805113ea199c4ad8a7102c200ba002c145006e00e4016884d06b6021400d823d2016003405b880d000a061c1ad80b3060a006401989f51cca02840494005810a006c11e884d006e0d6c805800d016e203401c802d030e0054028800501e1006e01b8039005a21340c3835b010a005404380351f82419c00d852a806b00dc01c802d030e0d6c0598413060a399401a8050805b2134304860f010a00546a985e5199615cc2bc81c1010e0154016844480730c3c0424037909a021401b8145002a011c2954037a19e332c0c3835b073200644ad402d84aa0bd433d90628057016c11440059f822dcc261803880070514005852b006e00b421d8019027e00f43858005099e00ac8678d53201a00041bf848100ba031c06986e501361fac001402b800a00f43838037004630941d14005807a1c1c01b802d08760c5402884bf087e008c83384ad000a26ec521880f037900160c6813502860c547dc80050056021c3f881f700c100f601b80a2805b1c3c04690db0c2203c466284c31ca200b201bc13f088a00dc30780510032130c264803d008a27d453883830092) (ReplayFast.packedGroup 2 0x24129801700a200340d08629088a003c00c858713ea00447d3858d012a2b3c0a481e9098d004636a80190c1a068430786090002180c28c8503002239d4732858d00d219a43a7801f03d21f0c2418729157500461ef816f1da9002688a80058002000c2958085002a001412d81f71aa60d8c00c9163001e)) (q (ReplayFast.packedGroup 1 0x33544908666800f002c002c52b0002008401140038a5600140008003010a0054665802280070014665860d0002180c0018085027a01ac8b18213000e) (ReplayFast.packedGroup 0 0x84d0016000420980048003000c003800100760212000c0030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24368 : (runProg 6 (evenMask 217) (s24368,get4 s24368 0) p24368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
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
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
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
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h34 h72 h76 h86 h88 h90 h96 h100 h102 h108 h114 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24368 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z948,(R (R (R Z5105 u26 26) u90 90) u100 100),Z948,Z948⟩,⟨Z2015,Z5955,Z2015,Z2015⟩,⟨Z2855,(R Z6842 u34 34),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z201 1),(R Z4268 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1084,(R (R (R Z5339 u26 26) u86 86) u90 90),Z1084,Z1084⟩,⟨(R u108 Z2164 108),(R Z6132 u34 34),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3111 108),(R Z7000 u34 34),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4592 u102 102),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1390,(R (R (R Z5537 u26 26) u90 90) u96 96),Z1390,Z1390⟩,⟨Z2356,Z6414,Z2356,Z2356⟩,⟨(R u63 Z3272 63),Z7190,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z706,(R Z4811 u72 72),Z706,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5761 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2538 113),Z6663,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3596,(R Z7649 u34 34),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3994 u26 26) u72 72) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z977 24),Z5174,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2037,Z6007,Z2037,Z2037⟩,⟨(R u113 Z2947 113),Z6871,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z262,Z4324,Z262,Z262⟩,⟨(R Z1180 u88 88),(R (R Z5386 u86 86) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2182,Z6167,Z2182,Z2182⟩,⟨(R u127 Z3163 127),Z7045,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4652,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1478,(R (R (R Z5556 u26 26) u90 90) u102 102),Z1478,Z1478⟩,⟨Z2378,(R Z6534 u34 34),Z2378,Z2378⟩,⟨Z3345,Z7241,Z3345,Z3345⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4840 u72 72) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1810,(R Z5794 u102 102),Z1810,Z1810⟩,⟨(R u113 Z2635 113),(R Z6721 u34 34),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3671,(R Z7733 u34 34),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4132,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1000,(R (R Z5228 u26 26) u90 90),Z1000,Z1000⟩,⟨Z2064,Z6042,Z2064,Z2064⟩,⟨Z2997,Z6908,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4400 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1197 24),(R (R Z5418 u26 26) u90 90),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u108 Z2274 108),Z6220,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u118 Z3217 118),Z7115,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z4757 u72 72) u96 96),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1509,(R (R Z5585 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6559 u34 34),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3452,Z7271,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4868 u72 72) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1885,(R Z5816 u102 102),Z1885,Z1885⟩,⟨(R (R Z2697 u100 100) u114 114),Z6748,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,⟨Z3718,(R Z7756 u34 34),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4196,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1044,(R (R Z5316 u86 86) u96 96),Z1044,Z1044⟩,⟨Z2115,Z6088,Z2115,Z2115⟩,⟨(R u127 Z3061 127),(R Z6972 u34 34),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4524 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),Z5503,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2330,Z6270,Z2330,Z2330⟩,⟨(R u127 Z3253 127),Z7138,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4788 u72 72) u86 86) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5721 u96 96) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u108 Z2498 108),Z6603,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3506,(R Z7356 u34 34),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4890 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1939,Z5859,Z1939,Z1939⟩,⟨(R u118 (R (R Z2801 u86 86) u114 114) 118),(R Z6783 u34 34),(R u118 (R (R Z2801 u86 86) u114 114) 118),(R u118 (R (R Z2801 u86 86) u114 114) 118)⟩,⟨Z3763,Z7820,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z964,(R (R Z5114 u26 26) u90 90),Z964,Z964⟩,⟨Z2024,Z5966,Z2024,Z2024⟩,⟨(R u118 Z2888 118),Z6848,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4284 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1093,(R (R Z5369 u86 86) u96 96),Z1093,Z1093⟩,⟨Z2170,Z6139,Z2170,Z2170⟩,⟨(R u108 Z3116 108),Z7016,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4604 u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1403,(R (R (R Z5541 u26 26) u90 90) u96 96),Z1403,Z1403⟩,⟨Z2360,Z6428,Z2360,Z2360⟩,⟨(R u127 Z3293 127),Z7195,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z712,(R (R (R (R Z4815 u26 26) u72 72) u90 90) u96 96),Z712,Z712⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5770 u100 100),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u49 Z2550 49),Z6690,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3620,(R Z7689 u34 34),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4008 u72 72) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z981 24),Z5189,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2043,Z6016,Z2043,Z2043⟩,⟨(R u113 Z2956 113),Z6889,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z270,Z4340,Z270,Z270⟩,⟨(R u24 Z1185 24),(R Z5392 u86 86),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R Z2212 u44 44),Z6186,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3175,Z7050,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z557 79),Z4672,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,(R (R Z5562 u26 26) u90 90),Z1482,Z1482⟩,⟨Z2386,(R Z6540 u34 34),Z2386,Z2386⟩,⟨Z3357,Z7247,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4852 u72 72) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1815 u100 100),(R Z5798 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2655,Z6730,Z2655,Z2655⟩,⟨Z3682,(R Z7738 u34 34),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z87,(R Z4148 u96 96),Z87,Z87⟩,⟨Z1010,(R (R Z5258 u96 96) u100 100),Z1010,Z1010⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z6062 u34 34),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R (R Z3016 u90 90) u114 114),Z6914,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4428 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1201 24),(R (R Z5424 u26 26) u90 90),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6232,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3222,Z7120,Z3222,Z3222⟩⟩,⟨⟨Z618,(R (R Z4768 u72 72) u86 86),Z618,Z618⟩,⟨Z1516,(R (R Z5663 u100 100) u102 102),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6568 u34 34),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3460,Z7277,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4872 u72 72) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,Z5832,Z1897,Z1897⟩,⟨(R u49 Z2719 49),(R Z6754 u34 34),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3733,(R Z7767 u34 34),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,(R Z4216 u100 100),Z141,Z141⟩,⟨Z1063,(R Z5325 u86 86),Z1063,Z1063⟩,⟨Z2125,Z6099,Z2125,Z2125⟩,⟨Z3071,Z6984,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),(R Z4540 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R (R Z5514 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2343,Z6290,Z2343,Z2343⟩,⟨(R u127 Z3257 127),Z7152,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z682,(R (R Z4795 u72 72) u86 86),Z682,Z682⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5733 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),Z6619,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3525,Z7379,Z3525,Z3525⟩⟩,⟨⟨(R Z885 u26 26),(R Z4894 u72 72),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1977,Z5865,Z1977,Z1977⟩,⟨Z2806,Z6814,Z2806,Z2806⟩,⟨Z3793,Z7841,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,(R Z5152 u100 100),Z969,Z969⟩,⟨Z2029,(R Z5990 u34 34),Z2029,Z2029⟩,⟨(R Z2910 u88 88),Z6855,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4298 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1136 24),(R (R Z5374 u86 86) u100 100),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u108 Z2174 108),Z6144,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3127 63),Z7024,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z503,(R Z4620 u102 102),Z503,Z503⟩,⟨(R u76 Z1430 76),(R (R (R Z5546 u26 26) u90 90) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2364,(R Z6456 u34 34),Z2364,Z2364⟩,⟨Z3317,Z7227,Z3317,Z3317⟩⟩,⟨⟨Z716,(R (R (R Z4821 u26 26) u72 72) u90 90),Z716,Z716⟩,⟨Z1782,(R Z5778 u100 100),Z1782,Z1782⟩,⟨(R u49 Z2610 49),Z6700,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3651,(R Z7694 u34 34),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4024 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z985,(R (R Z5199 u86 86) u102 102),Z985,Z985⟩,⟨Z2047,Z6030,Z2047,Z2047⟩,⟨Z2966,Z6895,Z2966,Z2966⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z4364,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1189 24),(R Z5399 u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u108 Z2219 108),Z6198,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3198 u54 54),Z7067,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u76 Z599 76),Z4696,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1496,(R (R Z5571 u26 26) u90 90),Z1496,Z1496⟩,⟨(R Z2396 u102 102),(R Z6544 u34 34),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3376,(R Z7253 u34 34),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4857 u72 72) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1828,(R Z5803 u102 102),Z1828,Z1828⟩,⟨Z2671,Z6736,Z2671,Z2671⟩,⟨Z3696,(R Z7744 u34 34),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4164,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1017 u88 88),(R (R Z5268 u100 100) u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2095,Z6067,Z2095,Z2095⟩,⟨(R u63 Z3025 63),Z6934,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u24 Z367 24),Z4460,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u24 Z1208 24),(R Z5458 u96 96),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2295,Z6248,Z2295,Z2295⟩,⟨(R u63 Z3238 63),Z7125,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4774 u72 72) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z5709 u96 96) u100 100),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R Z2476 u44 44),Z6576,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3488,Z7287,Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4877 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1918 u102 102),Z5843,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6758,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3741,Z7781,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4232,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1072 u86 86),(R (R (R (R Z5330 u26 26) u86 86) u90 90) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2134,Z6106,Z2134,Z2134⟩,⟨(R Z3096 u44 44),Z6989,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4556 u100 100) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,(R (R Z5525 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2348,(R Z6311 u34 34),Z2348,Z2348⟩,⟨(R u127 Z3261 127),Z7159,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z690,(R (R (R Z4799 u26 26) u72 72) u90 90),Z690,Z690⟩,⟨(R u24 Z1624 24),(R Z5750 u96 96),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2524 49),Z6638,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3555,(R Z7446 u34 34),Z3555,Z3555⟩⟩,⟨⟨(R Z889 u26 26),(R Z4901 u72 72),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2001,Z5903,Z2001,Z2001⟩,⟨(R u127 Z2837 127),Z6826,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3980 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,(R Z5159 u102 102),Z973,Z973⟩,⟨Z2033,Z5998,Z2033,Z2033⟩,⟨(R u49 Z2932 49),Z6863,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z251,(R Z4312 u86 86),Z251,Z251⟩,⟨Z1171,(R (R Z5379 u86 86) u100 100),Z1171,Z1171⟩,⟨(R u108 Z2178 108),Z6156,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3152 127),Z7035,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4634,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1452,(R (R (R Z5552 u26 26) u90 90) u102 102),Z1452,Z1452⟩,⟨Z2368,(R Z6495 u34 34),Z2368,Z2368⟩,⟨Z3323,Z7235,Z3323,Z3323⟩⟩,⟨⟨Z720,(R (R (R Z4825 u26 26) u72 72) u90 90),Z720,Z720⟩,⟨Z1788,(R Z5789 u102 102),Z1788,Z1788⟩,⟨(R u113 Z2624 113),Z6714,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3663,Z7717,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4036 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z989 24),(R Z5211 u96 96),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2051,Z6035,Z2051,Z2051⟩,⟨(R Z2989 u26 26),Z6902,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z300,(R (R (R Z4384 u26 26) u90 90) u100 100),Z300,Z300⟩,⟨(R u24 Z1193 24),(R Z5408 u86 86),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2241,Z6207,Z2241,Z2241⟩,⟨(R u118 Z3211 118),Z7109,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4712,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1502,(R (R Z5578 u26 26) u90 90),Z1502,Z1502⟩,⟨(R Z2400 u102 102),(R Z6554 u34 34),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3417,Z7265,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4861 u72 72) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R Z5807 u102 102),Z1871,Z1871⟩,⟨Z2691,Z6740,Z2691,Z2691⟩,⟨Z3703,(R Z7750 u34 34),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4180,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1021 u88 88),Z5297,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2108,Z6072,Z2108,Z2108⟩,⟨(R u127 Z3050 127),Z6939,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,Z4500,Z406,Z406⟩,⟨Z1273,(R Z5463 u96 96),Z1273,Z1273⟩,⟨Z2319,(R Z6256 u34 34),Z2319,Z2319⟩,⟨(R u127 Z3249 127),(R Z7131 u34 34),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4784 u72 72) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5715 u96 96) u100 100),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u108 Z2491 108),Z6588,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3495,Z7340,Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4885 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,Z5853,Z1923,Z1923⟩,⟨(R u113 Z2744 113),Z6767,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3759,Z7799,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4252,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 Z1078 24),(R (R (R Z5335 u26 26) u86 86) u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2143,Z6124,Z2143,Z2143⟩,⟨Z3106,(R Z6994 u34 34),Z3106,Z3106⟩⟩,⟨⟨Z455,(R Z4572 u100 100),Z455,Z455⟩,⟨Z1382,(R (R (R (R Z5533 u26 26) u90 90) u96 96) u102 102),Z1382,Z1382⟩,⟨Z2352,Z6339,Z2352,Z2352⟩,⟨(R u63 Z3268 63),Z7177,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z702,(R Z4806 u72 72),Z702,Z702⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5755 u100 100) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),Z6651,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3578,(R Z7644 u34 34),Z3578,Z3578⟩⟩,⟨⟨Z917,(R Z5083 u86 86),Z917,Z917⟩,⟨Z2007,Z5918,Z2007,Z2007⟩,⟨(R u127 Z2847 127),Z6836,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z949,(R (R (R Z5106 u26 26) u90 90) u102 102),Z949,Z949⟩,⟨Z2016,Z5958,Z2016,Z2016⟩,⟨Z2859,(R Z6844 u34 34),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4272 u86 86) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1087 24),(R (R (R Z5363 u86 86) u96 96) u100 100),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u108 Z2165 108),Z6134,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3113 108),Z7002,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4596 u102 102),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1392,(R (R (R Z5538 u26 26) u90 90) u96 96),Z1392,Z1392⟩,⟨Z2357,Z6416,Z2357,Z2357⟩,⟨(R u63 Z3274 63),Z7191,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z707,(R Z4812 u72 72),Z707,Z707⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5762 u100 100),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R (R u113 Z2540 113) u114 114),Z6664,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3602,(R Z7651 u34 34),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3996 u26 26) u72 72) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z978,Z5177,Z978,Z978⟩,⟨Z2039,Z6008,Z2039,Z2039⟩,⟨(R u113 Z2952 113),Z6880,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z263,(R Z4328 u96 96),Z263,Z263⟩,⟨Z1181,(R (R Z5389 u86 86) u102 102),Z1181,Z1181⟩,⟨Z2187,Z6170,Z2187,Z2187⟩,⟨(R u127 Z3164 127),Z7046,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4658,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1479,(R (R (R Z5558 u26 26) u90 90) u102 102),Z1479,Z1479⟩,⟨Z2380,(R Z6535 u34 34),Z2380,Z2380⟩,⟨Z3351,Z7242,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4849 u72 72) u96 96) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1812 u100 100),(R Z5795 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2636 113),Z6724,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3672,(R Z7734 u34 34),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4136 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1004,(R (R Z5229 u26 26) u90 90),Z1004,Z1004⟩,⟨(R (R Z2077 u100 100) u102 102),Z6043,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z3012 u114 114),Z6910,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4404 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1198 24),(R (R Z5419 u26 26) u90 90),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6223,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u118 Z3218 118),Z7117,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z4761 u72 72),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1510,(R Z5601 u96 96),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6560 u34 34),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3455,Z7272,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4869 u72 72) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1893,Z5817,Z1893,Z1893⟩,⟨(R (R Z2699 u100 100) u114 114),Z6749,(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩,⟨Z3719,(R Z7758 u34 34),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4204,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1045,(R (R Z5318 u86 86) u102 102),Z1045,Z1045⟩,⟨Z2119,Z6090,Z2119,Z2119⟩,⟨(R u127 Z3062 127),Z6975,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4528 u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1286 u90 90),Z5506,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2338,Z6272,Z2338,Z2338⟩,⟨(R u127 Z3254 127),Z7144,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z671,(R (R (R Z4789 u72 72) u86 86) u100 100),Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5725 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2504,Z6604,Z2504,Z2504⟩,⟨Z3517,(R Z7358 u34 34),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4891 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1945 u34 34) u54 54),Z5860,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118),Z6789,(R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118),(R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118)⟩,⟨Z3765,Z7831,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z965,(R (R Z5138 u96 96) u100 100),Z965,Z965⟩,⟨Z2025,Z5968,Z2025,Z2025⟩,⟨(R u118 Z2896 118),Z6849,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4288 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,(R (R Z5370 u86 86) u96 96),Z1129,Z1129⟩,⟨Z2171,Z6140,Z2171,Z2171⟩,⟨(R u108 Z3117 108),Z7018,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z492,(R Z4606 u102 102),Z492,Z492⟩,⟨Z1412,(R (R (R (R Z5542 u26 26) u90 90) u100 100) u102 102),Z1412,Z1412⟩,⟨Z2361,Z6436,Z2361,Z2361⟩,⟨(R u127 Z3295 127),Z7199,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z713,(R (R (R (R Z4816 u26 26) u72 72) u90 90) u100 100),Z713,Z713⟩,⟨Z1765,(R Z5774 u100 100),Z1765,Z1765⟩,⟨Z2594,Z6691,Z2594,Z2594⟩,⟨Z3642,(R Z7690 u34 34),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4012 u72 72) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z982 24),(R Z5193 u86 86),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2044,Z6018,Z2044,Z2044⟩,⟨(R u113 Z2958 113),Z6890,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z272,Z4344,Z272,Z272⟩,⟨(R u24 Z1186 24),(R Z5393 u86 86),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R Z2214 u44 44),(R Z6194 u34 34),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3177,Z7052,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z593 76),Z4680,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1490,(R (R Z5563 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2390,(R Z6541 u34 34),Z2390,Z2390⟩,⟨Z3359,(R Z7248 u34 34),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4853 u72 72) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R Z5799 u102 102),Z1817,Z1817⟩,⟨Z2664,Z6731,Z2664,Z2664⟩,⟨Z3684,(R Z7740 u34 34),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,(R Z4152 u100 100),Z88,Z88⟩,⟨Z1011,(R Z5260 u96 96),Z1011,Z1011⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z6063 u34 34),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R (R Z3017 u90 90) u114 114),Z6916,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4436 u102 102),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u24 Z1202 24),(R (R Z5454 u96 96) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6242,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u118 Z3223 118),Z7121,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4769 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1520,Z5689,Z1520,Z1520⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6570,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3463,Z7279,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4873 u72 72) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,Z5834,Z1911,Z1911⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6755,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3735,Z7769,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z160,(R Z4220 u102 102),Z160,Z160⟩,⟨Z1064,(R (R (R Z5327 u26 26) u86 86) u90 90),Z1064,Z1064⟩,⟨Z2130,Z6102,Z2130,Z2130⟩,⟨Z3073,Z6985,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z440 65),(R Z4544 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,(R (R (R Z5521 u26 26) u90 90) u96 96),Z1344,Z1344⟩,⟨Z2344,Z6291,Z2344,Z2344⟩,⟨(R u127 Z3258 127),Z7154,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z685,(R (R Z4796 u72 72) u86 86),Z685,Z685⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5735 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2514 49),Z6620,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3546,(R Z7434 u34 34),Z3546,Z3546⟩⟩,⟨⟨(R Z886 u26 26),(R Z4897 u72 72),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1978,Z5879,Z1978,Z1978⟩,⟨(R u63 Z2814 63),Z6817,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3794,Z7850,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,(R Z5153 u100 100),Z970,Z970⟩,⟨Z2030,(R Z5991 u34 34),Z2030,Z2030⟩,⟨Z2912,Z6857,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z238 65),(R Z4300 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1141,(R (R Z5375 u86 86) u100 100),Z1141,Z1141⟩,⟨(R u108 Z2175 108),Z6148,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3128 63),Z7026,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4624,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u76 Z1440 76),(R (R (R Z5547 u26 26) u90 90) u100 100),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2365,Z6460,Z2365,Z2365⟩,⟨Z3318,(R Z7228 u34 34),Z3318,Z3318⟩⟩,⟨⟨Z717,(R (R (R Z4822 u26 26) u72 72) u90 90),Z717,Z717⟩,⟨Z1785,(R Z5779 u100 100),Z1785,Z1785⟩,⟨(R u113 Z2621 113),Z6707,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3654,(R Z7696 u34 34),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4028 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,(R Z5201 u86 86),Z986,Z986⟩,⟨Z2048,Z6031,Z2048,Z2048⟩,⟨Z2977,Z6897,Z2977,Z2977⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z4368,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1190 24),(R Z5400 u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u108 Z2223 108),Z6200,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3201 u54 54),Z7078,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4700,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1497,(R (R Z5573 u26 26) u90 90),Z1497,Z1497⟩,⟨Z2397,(R Z6546 u34 34),Z2397,Z2397⟩,⟨Z3378,(R Z7254 u34 34),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4858 u72 72) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1837,(R Z5804 u102 102),Z1837,Z1837⟩,⟨Z2678,Z6737,Z2678,Z2678⟩,⟨Z3697,(R Z7745 u34 34),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z113,Z4168,Z113,Z113⟩,⟨(R Z1018 u88 88),Z5288,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2104,Z6068,Z2104,Z2104⟩,⟨(R u63 Z3037 63),Z6935,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4472 u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1235,(R Z5460 u96 96),Z1235,Z1235⟩,⟨Z2300,Z6250,Z2300,Z2300⟩,⟨(R u63 Z3241 63),(R Z7128 u34 34),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4776 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z5710 u96 96) u100 100),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R Z2477 u44 44),Z6578,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3489,Z7289,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z788 79),(R Z4879 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1919 u102 102),Z5847,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2738 113),Z6760,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3746,Z7784,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4236,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1074 u86 86),(R (R (R (R Z5331 u26 26) u86 86) u90 90) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2135,Z6108,Z2135,Z2135⟩,⟨Z3099,Z6991,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z449 65),(R Z4560 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,(R (R Z5529 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2349,(R Z6312 u34 34),Z2349,Z2349⟩,⟨(R u127 Z3263 127),Z7167,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z691,(R (R Z4802 u72 72) u96 96),Z691,Z691⟩,⟨Z1629,(R Z5751 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2530 113),Z6639,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3557,(R Z7450 u34 34),Z3557,Z3557⟩⟩,⟨⟨(R (R (R Z912 u86 86) u90 90) u114 114),(R Z4902 u72 72),(R (R (R Z912 u86 86) u90 90) u114 114),(R (R (R Z912 u86 86) u90 90) u114 114)⟩,⟨Z2002,Z5907,Z2002,Z2002⟩,⟨(R u127 Z2840 127),(R Z6829 u34 34),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3984 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,(R Z5160 u102 102),Z974,Z974⟩,⟨Z2034,Z5999,Z2034,Z2034⟩,⟨(R u113 Z2940 113),Z6865,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z256,(R (R Z4314 u26 26) u90 90),Z256,Z256⟩,⟨(R Z1176 u88 88),(R (R Z5382 u86 86) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2179,Z6158,Z2179,Z2179⟩,⟨(R u127 Z3153 127),Z7041,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4636,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1453,(R (R (R Z5553 u26 26) u90 90) u102 102),Z1453,Z1453⟩,⟨Z2370,(R Z6496 u34 34),Z2370,Z2370⟩,⟨Z3324,(R Z7238 u34 34),Z3324,Z3324⟩⟩,⟨⟨Z721,(R (R Z4828 u72 72) u100 100),Z721,Z721⟩,⟨Z1789,(R Z5790 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2632 113),Z6716,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3665,Z7727,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4040 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,(R (R Z5222 u26 26) u90 90),Z990,Z990⟩,⟨Z2052,Z6036,Z2052,Z2052⟩,⟨(R Z2990 u26 26),Z6905,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4388 u26 26) u90 90) u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u24 Z1194 24),(R Z5411 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u108 Z2269 108),Z6212,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u118 Z3212 118),Z7110,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u76 Z605 76),Z4718,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1503,(R (R Z5580 u26 26) u90 90),Z1503,Z1503⟩,⟨Z2401,(R Z6555 u34 34),Z2401,Z2401⟩,⟨Z3418,Z7266,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4864 u72 72) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1873,(R Z5810 u102 102),Z1873,Z1873⟩,⟨(R (R Z2694 u100 100) u114 114),Z6741,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3704,(R Z7751 u34 34),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4188,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1022 u88 88),Z5299,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2109,Z6075,Z2109,Z2109⟩,⟨(R u127 Z3051 127),Z6940,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4512,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1274,(R (R Z5464 u100 100) u102 102),Z1274,Z1274⟩,⟨Z2326,Z6260,Z2326,Z2326⟩,⟨(R u127 Z3250 127),(R Z7133 u34 34),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R (R Z4785 u26 26) u72 72) u86 86) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R Z5716 u96 96) u100 100),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u108 Z2492 108),Z6590,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3496,Z7349,Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4886 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1926,Z5854,Z1926,Z1926⟩,⟨(R u113 Z2745 113),Z6768,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3760,Z7804,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z4256 u86 86),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u24 Z1079 24),(R (R (R Z5336 u26 26) u86 86) u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2146,Z6128,Z2146,Z2146⟩,⟨(R u108 Z3107 108),(R Z6995 u34 34),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z459,(R Z4574 u100 100),Z459,Z459⟩,⟨Z1387,(R (R (R Z5534 u26 26) u90 90) u96 96),Z1387,Z1387⟩,⟨Z2353,Z6347,Z2353,Z2353⟩,⟨(R u63 Z3269 63),Z7182,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z703,(R Z4807 u72 72),Z703,Z703⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5756 u100 100) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2535 113),Z6659,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3585,(R Z7645 u34 34),Z3585,Z3585⟩⟩,⟨⟨Z922,(R Z5084 u86 86),Z922,Z922⟩,⟨Z2009,Z5939,Z2009,Z2009⟩,⟨(R u127 Z2849 127),Z6838,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z950,(R (R Z5110 u26 26) u90 90),Z950,Z950⟩,⟨Z2019,Z5960,Z2019,Z2019⟩,⟨(R u24 Z2878 24),(R Z6845 u34 34),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4276 u86 86) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1088 24),(R (R (R Z5364 u86 86) u96 96) u102 102),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u108 Z2166 108),Z6136,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3114 108),Z7005,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4598 u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1394,(R (R (R Z5539 u26 26) u90 90) u96 96),Z1394,Z1394⟩,⟨Z2358,Z6418,Z2358,Z2358⟩,⟨(R u127 Z3291 127),(R Z7192 u34 34),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z708,(R (R (R Z4813 u26 26) u72 72) u90 90),Z708,Z708⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5764 u100 100),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2543 49),Z6671,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3613,Z7669,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4000 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z979,Z5183,Z979,Z979⟩,⟨Z2041,Z6014,Z2041,Z2041⟩,⟨(R u113 Z2953 113),Z6882,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z267,(R Z4332 u100 100),Z267,Z267⟩,⟨(R u24 Z1183 24),(R Z5390 u86 86),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2189,Z6172,Z2189,Z2189⟩,⟨(R u127 Z3165 127),Z7047,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4660,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1480,(R (R Z5560 u26 26) u90 90),Z1480,Z1480⟩,⟨Z2381,(R Z6536 u34 34),Z2381,Z2381⟩,⟨Z3352,Z7244,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1813 u100 100),(R Z5796 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2645,Z6725,Z2645,Z2645⟩,⟨Z3675,(R Z7735 u34 34),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4140,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,(R (R Z5231 u26 26) u90 90),Z1005,Z1005⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z6050,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R (R Z3013 u90 90) u114 114),Z6911,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4408 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1199 24),(R (R (R Z5420 u26 26) u90 90) u96 96),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6224,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u118 Z3220 118),(R Z7118 u34 34),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4764 u72 72),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1514,(R (R Z5608 u100 100) u102 102),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6566 u34 34),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3456,Z7274,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4870 u72 72) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1894,Z5819,Z1894,Z1894⟩,⟨Z2700,Z6752,Z2700,Z2700⟩,⟨Z3721,(R Z7763 u34 34),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4208,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1046,(R Z5323 u86 86),Z1046,Z1046⟩,⟨Z2121,Z6091,Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R Z6982 u34 34),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4532 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1287,Z5507,Z1287,Z1287⟩,⟨Z2339,Z6280,Z2339,Z2339⟩,⟨(R u127 Z3255 127),Z7146,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z676,(R (R (R Z4790 u72 72) u86 86) u102 102),Z676,Z676⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5728 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),Z6607,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3519,(R Z7359 u34 34),Z3519,Z3519⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4892 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1948 u54 54),Z5861,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118),Z6790,(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118),(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118)⟩,⟨Z3773,Z7837,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,(R Z5141 u96 96),Z966,Z966⟩,⟨Z2027,Z5970,Z2027,Z2027⟩,⟨(R u118 Z2897 118),Z6850,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4292 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1130 24),(R (R Z5371 u86 86) u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2172,Z6142,Z2172,Z2172⟩,⟨Z3119,Z7019,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z496 76),(R Z4608 u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R (R Z5543 u26 26) u90 90) u100 100),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2362,(R Z6454 u34 34),Z2362,Z2362⟩,⟨(R u127 Z3296 127),Z7216,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z714,(R (R (R (R Z4817 u26 26) u72 72) u90 90) u102 102),Z714,Z714⟩,⟨Z1770,(R Z5775 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2597 49),Z6692,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3644,(R Z7691 u34 34),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4016 u72 72) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z983 24),(R (R (R Z5194 u26 26) u86 86) u90 90),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2045,Z6027,Z2045,Z2045⟩,⟨Z2961,(R Z6891 u34 34),Z2961,Z2961⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4352,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u24 Z1187 24),(R Z5395 u86 86),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u108 Z2217 108),(R Z6195 u34 34),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3184,(R Z7058 u34 34),Z3184,Z3184⟩⟩,⟨⟨(R u76 Z594 76),Z4684,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1491,(R (R Z5567 u26 26) u90 90),Z1491,Z1491⟩,⟨Z2393,(R Z6542 u34 34),Z2393,Z2393⟩,⟨Z3372,(R Z7249 u34 34),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4855 u72 72) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1824,(R Z5801 u102 102),Z1824,Z1824⟩,⟨Z2669,Z6733,Z2669,Z2669⟩,⟨Z3690,(R Z7741 u34 34),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4156 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1012,(R Z5264 u96 96),Z1012,Z1012⟩,⟨Z2083,(R Z6064 u34 34),Z2083,Z2083⟩,⟨Z3018,Z6921,Z3018,Z3018⟩⟩,⟨⟨(R u24 Z365 24),Z4440,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1204 24),(R (R Z5455 u96 96) u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6244,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3226,Z7122,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4770 u26 26) u72 72) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1526 u26 26),Z5694,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2454,Z6572,Z2454,Z2454⟩,⟨Z3464,Z7280,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4875 u72 72) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1912,Z5839,Z1912,Z1912⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6756,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3738,Z7770,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4224,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1070 u86 86),(R (R (R Z5328 u26 26) u86 86) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2131,Z6103,Z2131,Z2131⟩,⟨Z3082,Z6986,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z441 65),(R Z4548 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1364,(R (R (R Z5522 u26 26) u90 90) u100 100),Z1364,Z1364⟩,⟨Z2345,Z6292,Z2345,Z2345⟩,⟨(R u127 Z3259 127),Z7155,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z688,(R (R Z4797 u72 72) u86 86),Z688,Z688⟩,⟨(R u24 Z1617 24),(R Z5740 u96 96),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2515 49),Z6627,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3547,Z7437,Z3547,Z3547⟩⟩,⟨⟨Z887,(R Z4898 u72 72),Z887,Z887⟩,⟨Z1983,Z5890,Z1983,Z1983⟩,⟨(R u63 Z2826 63),(R Z6819 u34 34),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z971 24),(R Z5156 u100 100),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2031,(R Z5992 u34 34),Z2031,Z2031⟩,⟨(R u49 Z2920 49),Z6860,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4306 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,(R (R Z5377 u86 86) u100 100),Z1167,Z1167⟩,⟨(R u108 Z2176 108),Z6153,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3140 63),Z7031,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,Z4628,Z512,Z512⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R (R Z5550 u26 26) u90 90) u100 100),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2366,Z6491,Z2366,Z2366⟩,⟨Z3320,Z7231,Z3320,Z3320⟩⟩,⟨⟨Z718,(R (R (R Z4823 u26 26) u72 72) u90 90),Z718,Z718⟩,⟨Z1786,(R Z5783 u100 100),Z1786,Z1786⟩,⟨(R u113 Z2622 113),Z6708,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3656,Z7708,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4032 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z987 24),(R Z5204 u86 86),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2049,Z6032,Z2049,Z2049⟩,⟨(R Z2987 u26 26),Z6898,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z4378 u26 26) u90 90) u96 96),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1191 24),(R Z5402 u86 86),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u108 Z2224 108),Z6202,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u118 Z3208 118),Z7103,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4708,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1499,(R (R Z5574 u26 26) u90 90),Z1499,Z1499⟩,⟨(R Z2398 u102 102),(R Z6547 u34 34),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3395,Z7258,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4859 u72 72) u100 100) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1843 u44 44),(R Z5805 u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2680,(R Z6738 u34 34),Z2680,Z2680⟩,⟨Z3699,(R Z7747 u34 34),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4172,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1019 u88 88),Z5294,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2105,Z6070,Z2105,Z2105⟩,⟨(R u127 Z3045 127),(R Z6936 u34 34),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4484,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1259 u26 26),(R Z5461 u96 96),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2312,(R Z6254 u34 34),Z2312,Z2312⟩,⟨(R u63 Z3247 63),(R Z7129 u34 34),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4780 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5713 u96 96) u100 100),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2478,Z6580,Z2478,Z2478⟩,⟨Z3491,Z7291,Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4883 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1920 u102 102),Z5848,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2739 113),Z6761,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3756,Z7795,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4240,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1075,(R (R (R Z5332 u26 26) u86 86) u90 90),Z1075,Z1075⟩,⟨Z2136,Z6110,Z2136,Z2136⟩,⟨(R u108 Z3100 108),(R Z6992 u34 34),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4564 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1376,(R (R Z5531 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2350,Z6314,Z2350,Z2350⟩,⟨(R u63 Z3265 63),Z7171,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z694,(R (R Z4803 u72 72) u100 100),Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5753 u100 100) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),Z6640,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3561,(R Z7591 u34 34),Z3561,Z3561⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R (R (R Z5074 u26 26) u86 86) u90 90),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨Z2004,Z5911,Z2004,Z2004⟩,⟨(R u127 Z2841 127),Z6832,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3988 u72 72) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z975 24),(R Z5161 u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2035,Z6003,Z2035,Z2035⟩,⟨(R u113 Z2943 113),Z6868,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z257,(R (R Z4316 u26 26) u90 90),Z257,Z257⟩,⟨(R Z1177 u88 88),(R (R Z5383 u86 86) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2180,Z6159,Z2180,Z2180⟩,⟨(R u127 Z3154 127),Z7042,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4640,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1470,(R (R (R Z5554 u26 26) u90 90) u102 102),Z1470,Z1470⟩,⟨Z2375,Z6500,Z2375,Z2375⟩,⟨Z3325,Z7239,Z3325,Z3325⟩⟩,⟨⟨Z722,(R (R Z4829 u72 72) u102 102),Z722,Z722⟩,⟨Z1791,(R Z5791 u102 102),Z1791,Z1791⟩,⟨(R u113 Z2633 113),Z6719,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3666,Z7729,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4044 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z998,(R (R (R Z5224 u26 26) u90 90) u96 96),Z998,Z998⟩,⟨Z2053,Z6038,Z2053,Z2053⟩,⟨(R Z2991 u26 26),Z6906,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4392 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1195 24),(R Z5412 u86 86),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u108 Z2271 108),Z6218,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u118 Z3214 118),Z7111,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4720,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1504,(R (R Z5581 u26 26) u90 90),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6556 u34 34),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3420,Z7268,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4865 u72 72) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1874,(R Z5811 u102 102),Z1874,Z1874⟩,⟨(R Z2695 u114 114),Z6744,(R Z2695 u114 114),(R Z2695 u114 114)⟩,⟨Z3706,(R Z7753 u34 34),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4190 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,Z5309,Z1023,Z1023⟩,⟨Z2110,Z6076,Z2110,Z2110⟩,⟨(R u127 Z3056 127),Z6943,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4516 u96 96) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1282 u90 90),Z5491,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2327,Z6264,Z2327,Z2327⟩,⟨(R u127 Z3251 127),(R Z7134 u34 34),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4786 u72 72) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1553,(R (R Z5717 u96 96) u102 102),Z1553,Z1553⟩,⟨(R u108 Z2493 108),Z6599,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3498,Z7350,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4888 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1928,Z5855,Z1928,Z1928⟩,⟨(R u118 Z2781 118),(R Z6769 u34 34),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3761,Z7805,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4260 u26 26) u86 86) u90 90),Z194,Z194⟩,⟨Z1081,(R (R (R Z5337 u26 26) u86 86) u90 90),Z1081,Z1081⟩,⟨Z2155,(R Z6130 u34 34),Z2155,Z2155⟩,⟨Z3108,(R Z6997 u34 34),Z3108,Z3108⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4576 u100 100),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1388,(R (R (R Z5535 u26 26) u90 90) u96 96),Z1388,Z1388⟩,⟨Z2354,(R Z6410 u34 34),Z2354,Z2354⟩,⟨(R u63 Z3270 63),Z7184,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z704,(R Z4809 u72 72),Z704,Z704⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5757 u100 100) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2536 113),Z6660,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3589,(R Z7646 u34 34),Z3589,Z3589⟩⟩,⟨⟨Z939,(R (R Z5103 u26 26) u90 90),Z939,Z939⟩,⟨Z2010,Z5943,Z2010,Z2010⟩,⟨(R u127 Z2850 127),(R Z6839 u34 34),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z952,(R (R Z5111 u26 26) u90 90),Z952,Z952⟩,⟨Z2022,Z5962,Z2022,Z2022⟩,⟨(R u118 Z2886 118),(R Z6847 u34 34),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4280 u86 86) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1090 24),(R (R Z5366 u86 86) u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2167,Z6138,Z2167,Z2167⟩,⟨Z3115,Z7010,Z3115,Z3115⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4600 u102 102),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1401,(R (R (R Z5540 u26 26) u90 90) u96 96),Z1401,Z1401⟩,⟨Z2359,Z6426,Z2359,Z2359⟩,⟨(R u127 Z3292 127),Z7193,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z711,(R (R (R Z4814 u26 26) u72 72) u90 90),Z711,Z711⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5768 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u49 Z2545 49),Z6672,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3618,(R Z7688 u34 34),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,(R Z4004 u72 72),Z35,Z35⟩,⟨Z980,Z5186,Z980,Z980⟩,⟨Z2042,Z6015,Z2042,Z2042⟩,⟨(R u113 Z2955 113),Z6884,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z268,(R Z4336 u102 102),Z268,Z268⟩,⟨(R u24 Z1184 24),(R Z5391 u86 86),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R Z2210 u44 44),Z6174,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3166 127),Z7049,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4664,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1481,(R (R Z5561 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2384,(R Z6539 u34 34),Z2384,Z2384⟩,⟨Z3353,Z7245,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4851 u72 72) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1814 u100 100),(R Z5797 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2647,Z6727,Z2647,Z2647⟩,⟨Z3680,(R Z7737 u34 34),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4144,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1006,Z5241,Z1006,Z1006⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z6054,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R (R Z3015 u90 90) u114 114),Z6913,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4412 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1200 24),(R (R (R Z5421 u26 26) u90 90) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u108 Z2280 108),Z6231,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u118 Z3221 118),Z7119,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4767 u72 72),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1515,Z5634,Z1515,Z1515⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6567 u34 34),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3458,Z7275,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4871 u72 72) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1896,Z5824,Z1896,Z1896⟩,⟨(R u49 Z2713 49),Z6753,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3722,(R Z7765 u34 34),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z139,(R Z4212 u96 96),Z139,Z139⟩,⟨Z1048,(R Z5324 u86 86),Z1048,Z1048⟩,⟨Z2122,Z6092,Z2122,Z2122⟩,⟨Z3068,Z6983,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z434 65),(R Z4536 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R (R (R Z5510 u26 26) u90 90) u96 96),Z1341,Z1341⟩,⟨Z2342,Z6282,Z2342,Z2342⟩,⟨(R u127 Z3256 127),Z7148,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z679,(R (R Z4792 u72 72) u86 86),Z679,Z679⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5732 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2510 49),Z6616,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3521,(R Z7361 u34 34),Z3521,Z3521⟩⟩,⟨⟨Z864,(R Z4893 u72 72),Z864,Z864⟩,⟨(R (R Z1950 u34 34) u54 54),Z5863,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u118 (R (R (R Z2805 u86 86) u102 102) u114 114) 118),Z6792,(R u118 (R (R (R Z2805 u86 86) u102 102) u114 114) 118),(R u118 (R (R (R Z2805 u86 86) u102 102) u114 114) 118)⟩,⟨Z3774,Z7839,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,(R (R Z5148 u100 100) u102 102),Z967,Z967⟩,⟨Z2028,Z5978,Z2028,Z2028⟩,⟨(R u118 Z2899 118),Z6852,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4296 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1133 24),(R (R (R Z5373 u86 86) u100 100) u102 102),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u108 Z2173 108),Z6143,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3124,Z7023,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z498 76),(R Z4610 u102 102),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1428 76),(R (R (R Z5544 u26 26) u90 90) u100 100),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2363,(R Z6455 u34 34),Z2363,Z2363⟩,⟨(R u127 Z3298 127),Z7221,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z715,(R (R (R Z4818 u26 26) u72 72) u90 90),Z715,Z715⟩,⟨Z1773,(R Z5777 u100 100),Z1773,Z1773⟩,⟨(R u49 Z2598 49),Z6699,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3645,(R Z7693 u34 34),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4020 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z984,(R (R Z5197 u86 86) u96 96),Z984,Z984⟩,⟨Z2046,Z6028,Z2046,Z2046⟩,⟨Z2965,Z6894,Z2965,Z2965⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4360,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1188 24),(R Z5396 u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 Z2218 108),(R Z6196 u34 34),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3196,Z7064,Z3196,Z3196⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4694,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1495,(R (R Z5568 u26 26) u90 90),Z1495,Z1495⟩,⟨(R Z2395 u102 102),(R Z6543 u34 34),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3375,(R Z7250 u34 34),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4856 u72 72) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1825,(R Z5802 u102 102),Z1825,Z1825⟩,⟨Z2670,Z6735,Z2670,Z2670⟩,⟨Z3691,(R Z7742 u34 34),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4160,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1016,(R Z5265 u96 96),Z1016,Z1016⟩,⟨Z2084,Z6066,Z2084,Z2084⟩,⟨(R u63 Z3024 63),Z6928,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z366,Z4444,Z366,Z366⟩,⟨(R u24 Z1205 24),(R Z5457 u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6246,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3234 63),Z7124,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4773 u72 72) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1536,(R (R (R Z5708 u96 96) u100 100) u102 102),Z1536,Z1536⟩,⟨(R Z2475 u44 44),Z6575,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3465,Z7282,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z768 15),(R Z4876 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1913,Z5840,Z1913,Z1913⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6757,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3739,Z7776,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z164,Z4228,Z164,Z164⟩,⟨(R Z1071 u86 86),(R (R (R (R Z5329 u26 26) u86 86) u90 90) u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2133,Z6104,Z2133,Z2133⟩,⟨Z3086,Z6988,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z446 65),(R Z4552 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1366,(R (R (R Z5523 u26 26) u90 90) u102 102),Z1366,Z1366⟩,⟨Z2347,(R Z6310 u34 34),Z2347,Z2347⟩,⟨(R u127 Z3260 127),Z7157,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z689,(R (R Z4798 u72 72) u86 86),Z689,Z689⟩,⟨(R u24 Z1623 24),(R Z5747 u96 96),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2518 49),Z6631,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3553,(R Z7444 u34 34),Z3553,Z3553⟩⟩,⟨⟨(R Z888 u26 26),(R Z4900 u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1989,Z5895,Z1989,Z1989⟩,⟨(R u127 Z2834 127),Z6822,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,(R Z5158 u102 102),Z972,Z972⟩,⟨Z2032,Z5996,Z2032,Z2032⟩,⟨(R u49 Z2921 49),Z6862,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z247,(R Z4308 u86 86),Z247,Z247⟩,⟨Z1168,(R (R Z5378 u86 86) u100 100),Z1168,Z1168⟩,⟨(R u108 Z2177 108),Z6155,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3151 127),Z7033,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4632,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,(R (R (R Z5551 u26 26) u90 90) u102 102),Z1447,Z1447⟩,⟨Z2367,(R Z6494 u34 34),Z2367,Z2367⟩,⟨Z3321,Z7232,Z3321,Z3321⟩⟩,⟨⟨Z719,(R (R (R Z4824 u26 26) u72 72) u90 90),Z719,Z719⟩,⟨Z1787,(R Z5785 u100 100),Z1787,Z1787⟩,⟨(R u113 Z2623 113),Z6713,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3661,Z7714,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4034 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z988 24),(R Z5205 u86 86),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2050,Z6034,Z2050,Z2050⟩,⟨(R Z2988 u26 26),Z6900,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z4380 u26 26) u90 90) u96 96),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1192 24),(R Z5404 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u108 Z2225 108),Z6203,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3209,(R Z7108 u34 34),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z602 76),Z4710,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1500,(R (R Z5577 u26 26) u90 90),Z1500,Z1500⟩,⟨(R Z2399 u102 102),(R Z6548 u34 34),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3412,Z7262,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4860 u72 72) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1844 u34 34) u44 44),(R Z5806 u102 102),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨Z2682,Z6739,Z2682,Z2682⟩,⟨Z3701,(R Z7748 u34 34),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4176,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1020,Z5296,Z1020,Z1020⟩,⟨Z2107,Z6071,Z2107,Z2107⟩,⟨(R u127 Z3049 127),Z6937,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z375,Z4496,Z375,Z375⟩,⟨(R Z1260 u26 26),(R Z5462 u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2318,(R Z6255 u34 34),Z2318,Z2318⟩,⟨(R u127 Z3248 127),(R Z7130 u34 34),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4781 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5714 u96 96) u100 100),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R Z2479 u44 44),Z6586,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3493,(R Z7333 u34 34),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4884 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1922 u102 102),Z5849,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2743 113),Z6763,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3758,Z7797,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4244,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1077 24),(R (R (R Z5333 u26 26) u86 86) u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2142,Z6111,Z2142,Z2142⟩,⟨(R u108 Z3105 108),(R Z6993 u34 34),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4568 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,(R (R (R (R Z5532 u26 26) u90 90) u96 96) u100 100),Z1381,Z1381⟩,⟨Z2351,Z6318,Z2351,Z2351⟩,⟨(R u63 Z3267 63),Z7176,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z695,(R (R Z4804 u72 72) u102 102),Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5754 u100 100) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z6643,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3575,(R Z7643 u34 34),Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R Z5077 u86 86) u96 96),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z2006,(R Z5915 u34 34),Z2006,Z2006⟩,⟨(R u127 Z2846 127),Z6835,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3992 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z976 24),(R Z5164 u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2036,Z6006,Z2036,Z2036⟩,⟨(R u113 Z2946 113),Z6870,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z261,Z4320,Z261,Z261⟩,⟨(R Z1179 u88 88),(R (R Z5385 u86 86) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2181,Z6160,Z2181,Z2181⟩,⟨(R u127 Z3162 127),(R Z7043 u34 34),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4648,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1471,(R (R (R Z5555 u26 26) u90 90) u102 102),Z1471,Z1471⟩,⟨Z2377,Z6531,Z2377,Z2377⟩,⟨Z3328,Z7240,Z3328,Z3328⟩⟩,⟨⟨Z723,(R Z4831 u72 72),Z723,Z723⟩,⟨Z1808,(R Z5792 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z6720,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3670,Z7731,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4128 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z999,(R (R (R Z5226 u26 26) u90 90) u102 102),Z999,Z999⟩,⟨Z2054,Z6040,Z2054,Z2054⟩,⟨Z2992,(R Z6907 u34 34),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4396 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1196 24),(R Z5414 u86 86),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6219,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3215,Z7114,Z3215,Z3215⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1508,(R (R Z5583 u26 26) u90 90),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6558 u34 34),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3451,Z7269,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4866 u72 72) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1879,(R Z5813 u102 102),Z1879,Z1879⟩,⟨(R (R Z2696 u100 100) u114 114),Z6747,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,⟨Z3716,(R Z7755 u34 34),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4192 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1025,(R (R (R Z5313 u26 26) u86 86) u90 90),Z1025,Z1025⟩,⟨Z2112,Z6079,Z2112,Z2112⟩,⟨(R u127 Z3057 127),Z6965,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4520 u96 96) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1283 u90 90),Z5496,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2329,Z6268,Z2329,Z2329⟩,⟨(R u127 Z3252 127),(R Z7136 u34 34),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4787 u72 72) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5718 u96 96) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u108 Z2497 108),Z6600,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3500,(R Z7355 u34 34),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4889 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1933,Z5857,Z1933,Z1933⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),Z6776,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩,⟨Z3762,Z7816,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4264 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1082,(R (R (R Z5338 u26 26) u86 86) u90 90),Z1082,Z1082⟩,⟨(R u108 Z2163 108),(R Z6131 u34 34),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3109 108),(R Z6998 u34 34),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4580 u100 100),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1389,(R (R (R Z5536 u26 26) u90 90) u96 96),Z1389,Z1389⟩,⟨Z2355,(R Z6411 u34 34),Z2355,Z2355⟩,⟨(R u63 Z3271 63),Z7185,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z705,(R Z4810 u72 72),Z705,Z705⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5758 u100 100) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),Z6662,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3595,(R Z7648 u34 34),Z3595,Z3595⟩⟩,⟨⟨Z940,(R (R (R Z5104 u26 26) u90 90) u96 96),Z940,Z940⟩,⟨Z2013,Z5954,Z2013,Z2013⟩,⟨(R u127 Z2852 127),(R Z6841 u34 34),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24368 ok24368)
