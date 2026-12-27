import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s30753 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490127) (lf 57349) (lf 57349)) (node (lf 88858040197222780681601030) (lf 1134992876326158364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1071978770998018190) (lf 9298167939321234718810) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926084186217) (lf 801722101559345172) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 109960827576452) (lf 102258473984024) (lf 109960827576452) (lf 109960827576452)) (node (lf 1089971177462849682) (lf 837768490630152232) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 53332287348761) (lf 14967046232) (lf 53332287348761) (lf 53332287348761)) (node (lf 66527500640313) (lf 91266444918822) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403094675) (lf 7527172381168909221904) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109995) (lf 7527172397661583638574) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890977949) (lf 990866690986704904) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 882806686598266936) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51131384569877) (lf 1080962874132037656) (lf 51131384569877) (lf 51131384569877)) (node (lf 48933166948361) (lf 9150593966940080570422) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 7231925394598193938444) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 13154189380) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 1333122668064743462) (lf 7527091322972686172188) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 6241853523) (lf 14966423564) (lf 6241853523) (lf 6241853523)) (node (lf 16577896691) (lf 945837291111677972) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946296333) (lf 981863889643962384) (lf 1946296333) (lf 1946296333)) (node (lf 134702591025331) (lf 1116992771199516712) (lf 134702591025331) (lf 134702591025331)) (node (lf 136903762043081) (lf 5460866824533992112136) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056315) (lf 134151559610406) (lf 2056315) (lf 2056315))) (node (node (lf 99516339626117) (lf 9298167898639304491024) (lf 99516339626117) (lf 99516339626117)) (node (lf 516155) (lf 9297996781644673400884) (lf 516155) (lf 516155)) (node (lf 778327) (lf 111059801817096) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 120958627840056) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117288054694580748428) (lf 1116994970222805016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99740291233316286277107722) (lf 9298239979323086733370) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7181262891) (lf 990868890009960460) (lf 7181262891) (lf 7181262891)) (node (lf 3391789) (lf 9003074065242245660740) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 3441009) (lf 2617319431) (lf 2617319431)) (node (lf 7315365901) (lf 7896125283639350624284) (lf 7315365901) (lf 7315365901)) (node (lf 7852499013) (lf 1004413778987139114) (lf 7852499013) (lf 7852499013)) (node (lf 112434676557187077582389300) (lf 111060607123476) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1140973579) (lf 819734300642836496) (lf 1140973579) (lf 1140973579)) (node (lf 135802102669491) (lf 927853678659469352) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 7231790284410349322248) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084797) (lf 990885382684377130) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 31337759301653) (lf 1116978477548142616) (lf 31337759301653) (lf 31337759301653)) (node (lf 5167980613) (lf 9298086853637220974644) (lf 5167980613) (lf 5167980613)) (node (lf 1153045214564941984) (lf 8707854069482969071624) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3285391) (lf 107759119401020) (lf 3285391) (lf 3285391))) (node (node (lf 1319055) (lf 981897974504865816) (lf 1319055) (lf 1319055)) (node (lf 59929625469003) (lf 9150593976835685220424) (lf 59929625469003) (lf 59929625469003)) (node (lf 8389501005) (lf 7969903243938975268876) (lf 8389501005) (lf 8389501005)) (node (lf 3522871) (lf 120960372670546) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541129293829) (lf 3187075) (lf 22541129293829) (lf 22541129293829)) (node (lf 1433745) (lf 8855446047466539712540) (lf 1433745) (lf 1433745)) (node (lf 135804250415303) (lf 14966882372) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 8707836061681529323540) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224988445433233416) (lf 7600869285471334072336) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524279136281) (lf 1135026961187029032) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869853) (lf 6789167505832317108232) (lf 6241869853) (lf 6241869853)) (node (lf 141304224719069) (lf 129753781469226) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107144219) (lf 819750793317302296) (lf 6107144219) (lf 6107144219)) (node (lf 127008023060679) (lf 7527109351664846848054) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 666609717644263436) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 1098997064119550012) (lf 3490065) (lf 3490065))) (node (node (lf 1319069) (lf 1135030259721961496) (lf 1319069) (lf 1319069)) (node (lf 121509793800333) (lf 9150593979034708475980) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211051) (lf 9003074034455920082956) (lf 7584211051) (lf 7584211051)) (node (lf 3162439) (lf 990907373722501202) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548869) (lf 3408215) (lf 548869) (lf 548869)) (node (lf 127005875364007) (lf 8264925057125391384604) (lf 127005875364007) (lf 127005875364007)) (node (lf 7718232147) (lf 9298276029010826690656) (lf 7718232147) (lf 7718232147)) (node (lf 1657395039200723052) (lf 828743699323617300) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5033517067) (lf 918833285130903604) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579221) (lf 963869282075574312) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288969) (lf 1826920) (lf 6510288969) (lf 6510288969)) (node (lf 113643491687329514818043960) (lf 107763280150566) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161207443) (lf 9150485859658302554128) (lf 14161207443) (lf 14161207443)) (node (lf 137451504287898) (lf 9298077843139431333934) (lf 137451504287898) (lf 137451504287898)) (node (lf 139103322218701) (lf 7305793433487435923464) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105567) (lf 1062950674377441336) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280084) (lf 900819985864507416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 119310502125765) (lf 8043681238323460374586) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 7231952416195958210572) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 8117513256112264724548) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 7527109337371195686940) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6241804357) (lf 1099000914021089292) (lf 6241804357) (lf 6241804357)) (node (lf 16577880275) (lf 1062930883168141332) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321394720907) (lf 1134986279256260624) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416622741) (lf 927843783054671912) (lf 12416622741) (lf 12416622741)) (node (lf 136354476007638) (lf 7231754255613330292744) (lf 136354476007638) (lf 136354476007638)) (node (lf 8255135803) (lf 9002983976757023670310) (lf 8255135803) (lf 8255135803))) (node (node (lf 98966046916740) (lf 85764591550488) (lf 98966046916740) (lf 98966046916740)) (node (lf 2105529) (lf 9150485879449511854132) (lf 2105529) (lf 2105529)) (node (lf 1827031) (lf 120955406614536) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 8117513249515194957880) (lf 17249050865) (lf 17249050865))) (node (node (lf 990879889489035404) (lf 963880277192015896) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 113813212455051) (lf 8043699260418551283784) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906726059) (lf 7305793435686459179020) (lf 15906726059) (lf 15906726059)) (node (lf 3457327) (lf 134153707094086) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134560903) (lf 3539313) (lf 10134560903) (lf 10134560903)) (node (lf 164933992415244) (lf 9150503880653881835548) (lf 164933992415244) (lf 164933992415244)) (node (lf 12544308438262711205956) (lf 1099000916571226162) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 139104933028069) (lf 118757188632596) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301985295) (lf 963849490866176016) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418983) (lf 1135019264605519912) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 8117233999950018412552) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 7453367404769078444074) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 31337759285257) (lf 100059182333976) (lf 31337759285257) (lf 31337759285257)) (node (lf 918844288368394372) (lf 9298122882434240004148) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892581) (lf 9003074032256896827400) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 108858631045180) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 1135020364117164056) (lf 1826971) (lf 1826971)) (node (lf 51132458639373) (lf 9298276015816687157320) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104127639757) (lf 9396092940) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359035) (lf 120960775323736) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (node (lf 1466419) (lf 9298239962830412316700) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1099000917779185732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 9003001981259928535060) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956877) (lf 9150395787665754980368) (lf 9731956877) (lf 9731956877)) (node (lf 66524279021593) (lf 1117024657037197352) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510321741) (lf 7969759126551875895304) (lf 6510321741) (lf 6510321741)) (node (lf 1153060609606975708) (lf 8707836073776157229098) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537361547) (lf 963865983540641816) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489772093634) (lf 9150485880549023481910) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852564549) (lf 747674507984289804) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 134148204068924) (lf 3375385) (lf 3375385))) (node (node (lf 1843361) (lf 783712100156768284) (lf 1843361) (lf 1843361)) (node (lf 990904631520952460) (lf 9298276018015710412876) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449731119) (lf 91269397528596) (lf 7449731119) (lf 7449731119)) (node (lf 3457353) (lf 9003002018643323879512) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 126455515504774) (lf 7527082315773431414812) (lf 126455515504774) (lf 126455515504774)) (node (lf 63228026183699) (lf 9127583752) (lf 63228026183699) (lf 63228026183699)) (node (lf 17248952557) (lf 8117396136133673811988) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624254603) (lf 79167521751056) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412501) (lf 1116991671687872552) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973286937) (lf 16375513183) (lf 5973286937) (lf 5973286937)) (node (lf 136905775325369) (lf 8707745999584586399782) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7748434236364146507923) (lf 8855355968876922372112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064504349) (lf 7527091336166825705524) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232520908) (lf 7969876220142187741192) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2023663) (lf 7969876246530466807864) (lf 2023663) (lf 2023663))) (node (node (lf 86322065875085) (lf 1080963973643681816) (lf 86322065875085) (lf 86322065875085)) (node (lf 110514207752328) (lf 9150503897146556252218) (lf 110514207752328) (lf 110514207752328)) (node (lf 66528037642313) (lf 7969822179145682452492) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260711) (lf 8117540277710028996676) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 102266259726474) (lf 7527172387765978988572) (lf 102266259726474) (lf 102266259726474)) (node (lf 5570600981) (lf 14966489108) (lf 5570600981) (lf 5570600981)) (node (lf 16309182643) (lf 7748515297854340235284) (lf 16309182643) (lf 16309182643))) (node (node (lf 112710479126669) (lf 7379400270195359711248) (lf 112710479126669) (lf 112710479126669)) (node (lf 1098979476296319124) (lf 1135009369000722472) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794139) (lf 7969624018563054534664) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 801734196187250730) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 837755296490422296) (lf 5838675991) (lf 5838675991)) (node (lf 581699) (lf 8043699249423435006004) (lf 581699) (lf 581699)) (node (lf 12986944728738600517664) (lf 7969939270536971042824) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17249018081) (lf 1062950674377801784) (lf 17249018081) (lf 17249018081))) (node (node (lf 221207) (lf 1135017065582231576) (lf 221207) (lf 221207)) (node (lf 8043708269824413548682) (lf 9298077857433082495048) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846250155) (lf 7969876222341210996748) (lf 16846250155) (lf 16846250155)) (node (lf 3195187) (lf 1098987168515031110) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 8855364982673246896156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215151174) (lf 122608700391484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135043461982863588) (lf 134150351650836) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892722831) (lf 1116971880478474256) (lf 13892722831) (lf 13892722831)) (node (lf 1107986675685179542) (lf 1117005965339246632) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9224371956382669815962) (lf 6272640657369000624136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 8117450191423830261802) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84626873552489231146975240) (lf 113254932480024) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1630279) (lf 9298140896832749518900) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 6789068428839538032652) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 14764703804) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 1117010363385823256) (lf 1318945) (lf 1318945)) (node (lf 12249124504285601103884) (lf 9298086866831360507980) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104127590605) (lf 8117540246923703418892) (lf 139104127590605) (lf 139104127590605)) (node (lf 3350935) (lf 14764802140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605869320014209030) (lf 3539325) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 92487031319405306755432466) (lf 837765192095219752) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798001593970114710) (lf 1099000917913403462) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 765703203097755686) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715081) (lf 8264961079325340647440) (lf 10805715081) (lf 10805715081)) (node (lf 16711622839) (lf 7527082325669036064814) (lf 16711622839) (lf 16711622839)) (node (lf 53332555702301) (lf 101164197019656) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056891) (lf 9002839868166017318962) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 1135002771930857496) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 8265060179407863906358) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443547845) (lf 747674510937079820) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 8707755023276515573828) (lf 3490073) (lf 3490073))) (node (node (lf 15369412741) (lf 900805692213231644) (lf 15369412741) (lf 15369412741)) (node (lf 1695823) (lf 9150666037728258162766) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 747678908983590932) (lf 16175194287) (lf 16175194287)) (node (lf 3342667) (lf 1062970465587101788) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 8264952078723155656732) (lf 57728185999399) (lf 57728185999399)) (node (lf 981902380672499858) (lf 1099000913752653832) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896947) (lf 882786895388966932) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624369291) (lf 900799095143333904) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299797) (lf 918834384642424872) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526963769369) (lf 1062972121699680338) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315284664) (lf 111061815083046) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3556974613) (lf 9298122862643030704144) (lf 3556974613) (lf 3556974613)) (node (lf 4094074909) (lf 7379535397975390371892) (lf 4094074909) (lf 4094074909)) (node (lf 1135028616763637916) (lf 108860778528776) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105473) (lf 108863999754296) (lf 2105473) (lf 2105473))) (node (node (lf 121506840682645) (lf 918836583665713176) (lf 121506840682645) (lf 121506840682645)) (node (lf 50033081294923) (lf 9298140900131284402234) (lf 50033081294923) (lf 50033081294923)) (node (lf 108807456308923179341512744) (lf 882782497342455820) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457321) (lf 990899677141106756) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1220741) (lf 3244397) (lf 1220741) (lf 1220741)) (node (lf 1053944579064422538) (lf 8855337961075482624028) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6241853461) (lf 1004418176765280294) (lf 6241853461) (lf 6241853461)) (node (lf 8389599349) (lf 8707745989688981749780) (lf 8389599349) (lf 8389599349))) (node (node (lf 918820095555379338) (lf 8855139796094808195088) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 93696104730989123407855638) (lf 1008916274136809512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 9002641686692668473352) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 7969822195638356869162) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 963856087935844376) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 9298077846437966217268) (lf 1630403) (lf 1630403)) (node (lf 141302345474265) (lf 972852293282758664) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105569) (lf 909834881834975292) (lf 2105569) (lf 2105569))) (node (node (lf 516111) (lf 1008918473160097816) (lf 516111) (lf 516111)) (node (lf 1679437) (lf 9150548940839411433544) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 9002893890470824935436) (lf 7584194661) (lf 7584194661)) (node (lf 3424565) (lf 129755928952906) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745419407) (lf 8265105201110486532124) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038389123694614) (lf 122610042732604) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135043461982748852) (lf 8707809040083765051412) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 13892706439) (lf 6715425569931664982032) (lf 13892706439) (lf 13892706439)) (node (lf 31339772813337) (lf 1135024762163740712) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057755) (lf 7969741112153366380552) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245805) (lf 111062083518506) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84628054252200188107210760) (lf 131948911853592) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 98531217821732469624815622) (lf 9150666023434607001652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 81373255860236) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 1098993765584617532) (lf 3375377) (lf 3375377))) (node (node (lf 2214797329) (lf 1117012562409111576) (lf 2214797329) (lf 2214797329)) (node (lf 130306960629963) (lf 8855419052257054507084) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399416012) (lf 990868890815528972) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3227973) (lf 16375513192) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79174032212100) (lf 3506559) (lf 79174032212100) (lf 79174032212100)) (node (lf 133603213615283) (lf 1080959575597105192) (lf 133603213615283) (lf 133603213615283)) (node (lf 8120901719) (lf 1099000918181838922) (lf 8120901719) (lf 8120901719)) (node (lf 66528440295481) (lf 8707691956389057855526) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570207763) (lf 7527109330774125920272) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 9150404811357684154414) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369885) (lf 882780298319200264) (lf 8389369885) (lf 8389369885)) (node (lf 1007735) (lf 1098976173398392882) (lf 1007735) (lf 1007735))) (node (node (lf 8043618171440365453450) (lf 918833285130780696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 40136939708425) (lf 7896134305132256542774) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 7969759128750899150860) (lf 7047274567) (lf 7047274567)) (node (lf 3440925) (lf 8707773037675025088580) (lf 3440925) (lf 3440925))) (node (node (lf 15302295684) (lf 981870486713860124) (lf 15302295684) (lf 15302295684)) (node (lf 113813078204559) (lf 8855446079352376918102) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 93468420816916) (lf 16040911023) (lf 16040911023)) (lf 3539277))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 6641611578635998052380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 9298276025712291807322) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242088) (lf 7231925398996240449556) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1138699) (lf 112163272884264) (lf 1138699) (lf 1138699)) (node (lf 1089973376486105234) (lf 900818886352863272) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 66526426882121) (lf 14764728412) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950943320) (lf 1062940778772791334) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013707411) (lf 7600959357463881646096) (lf 12013707411) (lf 12013707411)) (node (lf 138001260044443) (lf 8265042160611307880494) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103053766861) (lf 74773770502152) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105595) (lf 12348522552) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569869) (lf 1116991671687872536) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729259970569) (lf 9150666024534118629430) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 97865930522636) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 129755526299716) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 1333122668064743432) (lf 7896026204447548293148) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 5973368901) (lf 1004418175020449804) (lf 5973368901) (lf 5973368901)) (node (lf 16846332147) (lf 972858889278554132) (lf 16846332147) (lf 16846332147))) (node (node (lf 42333143965709) (lf 1008885487810838544) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148170901) (lf 1135007169977434152) (lf 12148170901) (lf 12148170901)) (node (lf 136904298930377) (lf 6124949611188743929864) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389615707) (lf 9002956955159259398182) (lf 8389615707) (lf 8389615707))) (node (node (lf 810733704834072708) (lf 9150666003643397701648) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516151) (lf 7527172400960118521908) (lf 516151) (lf 516151)) (node (lf 778319) (lf 8707773004689676255240) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 12348883000) (lf 8658034785) (lf 8658034785))) (node (node (lf 990879889489084564) (lf 1135009369000722456) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99740291233317385788735498) (lf 9298276008120105762874) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040960235) (lf 76972793757708) (lf 16040960235) (lf 16040960235)) (node (lf 3457325) (lf 118760544075846) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (node (lf 164933992415274) (lf 8043699236229295472668) (lf 164933992415274) (lf 164933992415274)) (node (lf 6241689621) (lf 122607492366386) (lf 6241689621) (lf 6241689621)) (node (lf 139104933028083) (lf 909808495569223700) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140973575) (lf 837748699420753936) (lf 1140973575) (lf 1140973575)) (node (lf 101717107859607) (lf 1008918473160097832) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 81372987424776) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558077) (lf 93465468174378) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 48929945346069) (lf 1134992876326060056) (lf 48929945346069) (lf 48929945346069)) (node (lf 97926681079912863791333380) (lf 8265105214304626065460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564909216) (lf 9003001974662858768392) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293443) (lf 1062957271447273532) (lf 3293443) (lf 3293443))) (node (node (lf 1826977) (lf 1008919572671741976) (lf 1826977) (lf 1826977)) (node (lf 51132458688525) (lf 9298167929425630068808) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016824881924623630630988) (lf 115458116829196) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3178809) (lf 14093713490) (lf 3178809) (lf 3178809)))) (node (node (node (lf 40133315338245) (lf 3219847) (lf 40133315338245) (lf 40133315338245)) (node (lf 1974447) (lf 9150593952646429409308) (lf 1974447) (lf 1974447)) (node (lf 119311441649815) (lf 1004418178778546244) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130803) (lf 9002983966861419020308) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971784716) (lf 7896017190651223769104) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339638497305) (lf 1080987063388209192) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718605901) (lf 765686707470549000) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224653533) (lf 134151828045866) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3959644179) (lf 837765192095219736) (lf 3959644179) (lf 3959644179)) (node (lf 118210990497927) (lf 8264979114614571089974) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 8707529812508821061644) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 1062970465587003452) (lf 3522833) (lf 3522833))) (node (node (lf 15100813469) (lf 1117024657037197336) (lf 15100813469) (lf 15100813469)) (node (lf 130305886822541) (lf 9298167931624653324364) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211047) (lf 6272640663966070390804) (lf 7584211047) (lf 7584211047)) (node (lf 3227975) (lf 9003002015344788996178) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (node (lf 127005338427527) (lf 9150368772665060474908) (lf 127005338427527) (lf 127005338427527)) (node (lf 7718264915) (lf 9298276037806919712880) (lf 7718264915) (lf 7718264915)) (node (lf 1657395039200723048) (lf 7231952420594004721684) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9597722763) (lf 1116999922052169780) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864371) (lf 981883680853491752) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120967257) (lf 15838576703) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445145505848) (lf 7748515307749944885286) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013756563) (lf 9298059812248247402512) (lf 12013756563) (lf 12013756563)) (node (lf 137451504222362) (lf 9150666020136072118318) (lf 137451504222362) (lf 137451504222362)) (node (lf 123709890863261) (lf 7453367386077380771848) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056439) (lf 1098979471933276216) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280076) (lf 918834384642424856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 119310502125705) (lf 8265042167208377647162) (lf 119310502125705) (lf 119310502125705)) (node (lf 1108016365720617126) (lf 7305739392490930634764) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522847) (lf 945863680867319876) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 102816082649227) (lf 7600896313666168111132) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852499027) (lf 1004400583371014164) (lf 7852499027) (lf 7852499027)) (node (lf 16577880243) (lf 1098959680723976212) (lf 16577880243) (lf 16577880243))) (node (node (lf 112709673787531) (lf 702640709391581200) (lf 112709673787531) (lf 112709673787531)) (node (lf 16443187381) (lf 1008908577555300392) (lf 16443187381) (lf 16443187381)) (node (lf 136354006221000) (lf 7305541231908302716936) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980599027) (lf 990883184466690086) (lf 16980599027) (lf 16980599027))) (node (node (lf 98966516703364) (lf 783712100156669976) (lf 98966516703364) (lf 98966516703364)) (node (lf 2105505) (lf 9298059832039456702516) (lf 2105505) (lf 2105505)) (node (lf 1827023) (lf 9127657480) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 9002956965054864048184) (lf 17249050849) (lf 17249050849))) (node (node (lf 270363) (lf 1008916274136809496) (lf 270363) (lf 270363)) (node (lf 129207314784459) (lf 8265060189303468556360) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943819) (lf 7453367388276404027404) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 972886378143219782) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208302727) (lf 3424627) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 9298077833243826683932) (lf 1433647) (lf 1433647)) (node (lf 12544308438262711205908) (lf 122607895019576) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 139104933028021) (lf 120956211920916) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956875) (lf 981863889644093456) (lf 9731956875) (lf 9731956875)) (node (lf 828762948696850582) (lf 981897974504865832) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8191345281055680184474) (lf 666607518621007880) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 107763548586026) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 48929945329673) (lf 102258474024984) (lf 48929945329673) (lf 48929945329673)) (node (lf 8412634141899923931268) (lf 8265123228703135580212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 6124985642184786214924) (lf 1925349) (lf 1925349)) (node (lf 3482023) (lf 1098987168514752572) (lf 3482023) (lf 3482023))) (node (node (lf 1237135) (lf 981902372551442456) (lf 1237135) (lf 1237135)) (node (lf 59928551661581) (lf 8265069198701746569292) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 129751768203276) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391803) (lf 14496366680) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40134926082057) (lf 3441021) (lf 40134926082057) (lf 40134926082057)) (node (lf 32439284441139) (lf 9298275991627431346204) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191327264458147414166) (lf 13288333382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 1062930883168501780) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956873) (lf 9297969740255699828752) (lf 9731956873) (lf 9731956873)) (node (lf 94300641405253634983526424) (lf 1135039055815114792) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8389402717) (lf 765686710423339016) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609606910172) (lf 9003001993354556440618) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550643867) (lf 1008901980485435416) (lf 12550643867) (lf 12550643867)) (node (lf 7896134315035445444742) (lf 9298059833138968330294) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443613413) (lf 7231871351402665394188) (lf 16443613413) (lf 16443613413)) (node (lf 3408153) (lf 1099008059235991612) (lf 3408153) (lf 3408153))) (node (node (lf 319523) (lf 810733698323644444) (lf 319523) (lf 319523)) (node (lf 1062962225558880396) (lf 8265105228598277226574) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194347) (lf 7748380189865518874644) (lf 16175194347) (lf 16175194347)) (node (lf 3162443) (lf 1062968266563846232) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 126456052375686) (lf 7600869292068403839004) (lf 126456052375686) (lf 126456052375686)) (node (lf 133605361377491) (lf 14966390792) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663541484) (lf 828743702276407316) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476787339) (lf 810727101253746704) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286613) (lf 1135006070465789992) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120901657) (lf 16376389748) (lf 8120901657) (lf 8120901657)) (node (lf 141303956283609) (lf 9002893904764476096550) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1220629) (lf 9150503874056812068880) (lf 1220629) (lf 1220629)) (node (lf 4094124061) (lf 8264961099116549947444) (lf 4094124061) (lf 4094124061)) (node (lf 1008927827197264028) (lf 8117450172732132589576) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2023647) (lf 8117450199120411656248) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230805) (lf 1116992771199516696) (lf 121506572230805) (lf 121506572230805)) (node (lf 118760746303624) (lf 9150512904345811009594) (lf 118760746303624) (lf 118760746303624)) (node (lf 66528037642281) (lf 8117396131735627300876) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 972885278631592004) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 10000375941) (lf 10000375941)) (node (lf 128655344124075) (lf 7600959364060951412764) (lf 128655344124075) (lf 128655344124075)) (node (lf 7852417045) (lf 1099000914557960212) (lf 7852417045) (lf 7852417045)) (node (lf 9224480056519836713138) (lf 7969876226739257507860) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112710479093893) (lf 7526974222785304559632) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 918844280247222312) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 8117197971152999383048) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315739) (lf 8707664936990316838954) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 900805692213133336) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 8265060178308352278580) (lf 614467) (lf 614467)) (node (lf 106390194929471084095537184) (lf 8117513223126915891208) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105593) (lf 1098979471933636664) (lf 2105593) (lf 2105593))) (node (node (lf 221199) (lf 927853678659469336) (lf 221199) (lf 221199)) (node (lf 8634004080183119200394) (lf 9150512912042392404040) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 8117450174931155845132) (lf 15772246187) (lf 15772246187)) (node (lf 3227955) (lf 118760812511306) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208417415) (lf 3375481) (lf 11208417415) (lf 11208417415)) (node (lf 11745452199) (lf 9150512887853136592924) (lf 11745452199) (lf 11745452199)) (node (lf 103366625961301253300994070) (lf 778300) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135043461982863540) (lf 7969939277134040809492) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 11745222795) (lf 1134986279256391696) (lf 11745222795) (lf 11745222795)) (node (lf 1107986125593821334) (lf 1135020364117164072) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810525) (lf 6789149491433807593480) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 8707746001783609655338) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054144109948558278664) (lf 117653515862040) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 47834058006599) (lf 8855446060660679245876) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 666609714691473420) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 852028) (lf 3260681) (lf 3260681))) (node (node (lf 2214830105) (lf 1135024762163740696) (lf 2214830105) (lf 2214830105)) (node (lf 121509793849541) (lf 8265105227498765598796) (lf 121509793849541) (lf 121509793849541)) (node (lf 9298240007368016167116) (lf 972854492306014220) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3547567) (lf 129757136912476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014209028) (lf 3359103) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 102816619602099) (lf 900815587817930792) (lf 102816619602099) (lf 102816619602099)) (node (lf 1777753) (lf 13556768842) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 828753594928267302) (lf 16577650871) (lf 16577650871))) (node (node (lf 720655664502898824) (lf 8855256889685120040976) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711622837) (lf 9150395804158429397038) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057693) (lf 7969822176946659196936) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 882803388063383602) (lf 1056887) (lf 1056887))) (node (node (lf 12550627467) (lf 819754091852234776) (lf 12550627467) (lf 12550627467)) (node (lf 1646665) (lf 8855355989767643299894) (lf 1646665) (lf 1646665)) (node (lf 2007269) (lf 9002758782482003574796) (lf 2007269) (lf 2007269)) (node (lf 3522841) (lf 9002902928456405270596) (lf 3522841) (lf 3522841))) (node (node (lf 1474692) (lf 918820090991149084) (lf 1474692) (lf 1474692)) (node (lf 12322920488879339945998) (lf 9298276019115222040654) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943823) (lf 9002758786880050085908) (lf 16040943823) (lf 16040943823)) (node (lf 3391821) (lf 1098999263142936668) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 8855247889082935050268) (lf 57727112241161) (lf 57727112241161)) (node (lf 1089988771729391762) (lf 1004384090159480844) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255332435) (lf 891794094777925652) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624500363) (lf 918813493921251344) (lf 13624500363) (lf 13624500363)) (node (lf 11363716799950966136852) (lf 927841584031383592) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 66526426767385) (lf 1099000918718709842) (lf 66526426767385) (lf 66526426767385)) (node (lf 1121531563521802424) (lf 118758396592166) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3557007381) (lf 9298140877041540218896) (lf 3557007381) (lf 3557007381)) (node (lf 8389107765) (lf 7527109350565335220276) (lf 8389107765) (lf 8389107765)) (node (lf 1135030266232406172) (lf 7969885227341442498568) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 8658067577) (lf 8707755016679445807160) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682637) (lf 963872580610506776) (lf 121506840682637) (lf 121506840682637)) (node (lf 50032947060747) (lf 8855446063959214129210) (lf 50032947060747) (lf 50032947060747)) (node (lf 108807751456828358694338600) (lf 9395732492) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522857) (lf 9003002007648207601732) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 4093992973) (lf 9150485866255372320796) (lf 4093992973) (lf 4093992973)) (node (lf 7852466245) (lf 1004423674323501094) (lf 7852466245) (lf 7852466245)) (node (lf 68727597867061) (lf 9002893894868871446548) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 918820095354028164) (lf 9150287701274697891856) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407757334) (lf 1080973869248479272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 6272559592575707807752) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 882798990016872490) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 981870486713761816) (lf 14429642887) (lf 14429642887)) (node (lf 1663171) (lf 7896134304032744914996) (lf 1663171) (lf 1663171)) (node (lf 123709890961569) (lf 8707836055084459556872) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162371) (lf 13153894460) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614215221262) (lf 1080976068271767576) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132458688581) (lf 9298122893429356281928) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930637) (lf 108861046964236) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359031) (lf 134153975529546) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 8855401011470265925660) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748167) (lf 134155384815676) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147507) (lf 9002956945263654748180) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892968591) (lf 6862999522521609830416) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136309) (lf 1008926169741606952) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 8117315064743311228936) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245789) (lf 115460130095146) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 84628054252200188107194376) (lf 136347495235608) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 118211393167559) (lf 9298239976024551850036) (lf 118211393167559) (lf 118211393167559)) (node (lf 1089999768121016514) (lf 7748299120674179547148) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3408145) (lf 990910671452045372) (lf 3408145) (lf 3408145))) (node (node (lf 6509830169) (lf 1135026961187029016) (lf 6509830169) (lf 6509830169)) (node (lf 121509793849485) (lf 9150566957436944203852) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135037413930598604) (lf 8707854071681992327180) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3260741) (lf 134156257230956) (lf 3260741) (lf 3260741)))) (node (node (node (lf 900799099506311300) (lf 3539327) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816619585683) (lf 1116988373152940072) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973401625) (lf 14093639762) (lf 5973401625) (lf 5973401625)) (node (lf 66528306077785) (lf 882796790993616934) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570453523) (lf 7600896307069098344464) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 7379535394676855488558) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718491165) (lf 891787497708158984) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007727) (lf 107764085456946) (lf 1007727) (lf 1007727))) (node (node (lf 1286173) (lf 927840484519739416) (lf 1286173) (lf 1286173)) (node (lf 57730333745223) (lf 8265069186607118663734) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 765688909446594572) (lf 7047274535) (lf 7047274535)) (node (lf 3473693) (lf 115461874925636) (lf 3473693) (lf 3473693))) (node (node (lf 15302295684) (lf 1008892084880736284) (lf 15302295684) (lf 15302295684)) (node (lf 1071978770998051014) (lf 9150593984532266614870) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040714415) (lf 7969759133148945661972) (lf 16040714415) (lf 16040714415)) (lf 3359055))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 7379481341585722294300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 9150666047623862812768) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242088) (lf 97866467393556) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 2885787659) (lf 136347495235619) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376620322962) (lf 918833285130780712) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 48934106505241) (lf 14967079004) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643749955258445950943288) (lf 1098969576328626214) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161191059) (lf 8265042144118633463824) (lf 14161191059) (lf 14161191059)) (node (lf 102816283967642) (lf 9298059828740921819182) (lf 102816283967642) (lf 102816283967642)) (node (lf 121510733389981) (lf 1062924286098374664) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105591) (lf 972878680487854136) (lf 2105591) (lf 2105591))) (node (node (lf 85835946946058649289785356) (lf 1135006070465789976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57730333745161) (lf 9298276005921082507318) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 8707664920497642422284) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 134153572876356) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 9150404801462079504412) (lf 1400875) (lf 1400875)) (node (lf 7852466259) (lf 1004421473555382284) (lf 7852466259) (lf 7852466259)) (node (lf 16443662547) (lf 990873288056471572) (lf 16443662547) (lf 16443662547))) (node (node (lf 5167521805) (lf 1080943082922508304) (lf 5167521805) (lf 5167521805)) (node (lf 16443154611) (lf 900822184887795752) (lf 16443154611) (lf 16443154611)) (node (lf 1117015867454570696) (lf 6789032397843495747592) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389615675) (lf 972868785957175334) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771907383428) (lf 9298239956233342550032) (lf 85771907383428) (lf 85771907383428)) (node (lf 516143) (lf 8265042163909842763828) (lf 516143) (lf 516143)) (node (lf 1843423) (lf 115457848393736) (lf 1843423) (lf 1843423)) (node (lf 8657969249) (lf 129754720993336) (lf 8657969249) (lf 8657969249))) (node (node (lf 990879889489084556) (lf 918844280247222296) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 120410416455883) (lf 7600977402648716738632) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846266603) (lf 1062926485121630220) (lf 16846266603) (lf 16846266603)) (node (lf 3359023) (lf 13288407110) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 164933992267788) (lf 8265060165114212745244) (lf 164933992267788) (lf 164933992267788)) (node (lf 7852498965) (lf 1004418177570586674) (lf 7852498965) (lf 7852498965)) (node (lf 136905641320629) (lf 8707773011286746021908) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3154255887) (lf 900799095143464976) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669479) (lf 1080976068271767592) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 7748299118475156291592) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 1062942977796046890) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48932092846103) (lf 95660598951960) (lf 48932092846103) (lf 48932092846103)) (node (lf 112713432342661) (lf 8855401024664405458996) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 1062924286098735112) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 1098986069003108412) (lf 3318163) (lf 3318163))) (node (node (lf 1269911) (lf 1080977167783411736) (lf 1269911) (lf 1269911)) (node (lf 59928551710733) (lf 9150666034429723279432) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091627) (lf 118756651761676) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277113) (lf 129756465823826) (lf 3277113) (lf 3277113)))) (node (node (node (lf 22541666230281) (lf 3375485) (lf 22541666230281) (lf 22541666230281)) (node (lf 1974417) (lf 9298167905236374257692) (lf 1974417) (lf 1974417)) (node (lf 135804250415255) (lf 1004421477313478724) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130791) (lf 990873288862040084) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971784712) (lf 8264952072126085890064) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279119913) (lf 1117015860944044072) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398229021) (lf 7231889363602151653384) (lf 51133398229021) (lf 51133398229021)) (node (lf 139104664527069) (lf 9002956957358282653738) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107389979) (lf 900815587817930776) (lf 6107389979) (lf 6107389979)) (node (lf 127008023109831) (lf 7527172402059630149686) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 9002677717688710758412) (lf 7852630117) (lf 7852630117)) (node (lf 3522835) (lf 1098999263142838332) (lf 3522835) (lf 3522835))) (node (node (lf 1319057) (lf 1135039055815114776) (lf 1319057) (lf 1319057)) (node (lf 130306960629901) (lf 9150666036628746534988) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211023) (lf 6567788569145960087572) (lf 7584211023) (lf 7584211023)) (node (lf 3293511) (lf 1098993765584797778) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100067236438150) (lf 6715425576528734748700) (lf 100067236438150) (lf 100067236438150)) (node (lf 6107586579) (lf 1004384089891045384) (lf 6107586579) (lf 6107586579)) (node (lf 1657395039200706664) (lf 101165002326036) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10403029131) (lf 918841538581725238) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834773) (lf 1008905279020367912) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510288921) (lf 15838576735) (lf 6510288921) (lf 6510288921)) (node (lf 113643749955257345633878072) (lf 7969876236634862157862) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161240211) (lf 7896125277042280857616) (lf 14161240211) (lf 14161240211)) (node (lf 1126002723126591642) (lf 9298276001523035996206) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139103322218653) (lf 107761266884616) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 107764488110136) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663780156267462668) (lf 927841584031383576) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 119310502109321) (lf 8855337977568157040698) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642343) (lf 101164465455116) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162407) (lf 8707809066472044118084) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3260771) (lf 10000343173) (lf 10000343173)) (node (lf 129205167055019) (lf 8855274910680699322396) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241804309) (lf 1004410478975811604) (lf 6241804309) (lf 6241804309)) (node (lf 16846315731) (lf 7453367392674450538516) (lf 16846315731) (lf 16846315731))) (node (node (lf 112710479093899) (lf 6641530507245635469328) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025301) (lf 1080966172666970152) (lf 134702591025301) (lf 134702591025301)) (node (lf 1117015867454570696) (lf 7453115184498247565320) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980599019) (lf 1062940778773151782) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 810733698323546136) (lf 1237015) (lf 1237015)) (node (lf 17181376672) (lf 7600977391653600460852) (lf 17181376672) (lf 17181376672)) (node (lf 1843297) (lf 129751499767816) (lf 1843297) (lf 1843297)) (node (lf 2105597) (lf 972878681561825336) (lf 2105597) (lf 2105597))) (node (node (lf 270359) (lf 1080973869248479256) (lf 270359) (lf 270359)) (node (lf 120410282221707) (lf 8855355999663247949896) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943787) (lf 107761535320076) (lf 16040943787) (lf 16040943787)) (node (lf 3522863) (lf 9002983994349209714758) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355786375) (lf 3178869) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852390) (lf 8043708243428550230044) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12544308438262711091220) (lf 1004418177973239864) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 136905641205941) (lf 9932963860) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956871) (lf 1008885487810969616) (lf 9731956871) (lf 9731956871)) (node (lf 1107986675685277862) (lf 1008919572671741992) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029675162) (lf 8707529810309797806088) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 7748515309948968140842) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 48932092846101) (lf 109955994943512) (lf 48932092846101) (lf 48932092846101)) (node (lf 1026930679425286276) (lf 8855419039062914973748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990885) (lf 6272559594774731063308) (lf 1990885) (lf 1990885)) (node (lf 3383707) (lf 13556596796) (lf 3383707) (lf 3383707))) (node (node (lf 1826967) (lf 1008923970718318616) (lf 1826967) (lf 1826967)) (node (lf 59929625468941) (lf 8855365009061525962828) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507057823949) (lf 134149814779916) (lf 132507057823949) (lf 132507057823949)) (node (lf 3473723) (lf 129756868477016) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79791760605864921497911300) (lf 3473789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 63225878437907) (lf 810743593928343592) (lf 63225878437907) (lf 63225878437907)) (node (lf 9076798002144061571222) (lf 14966898758) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 1098959680724336660) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731940489) (lf 7379517363785671557136) (lf 9731940489) (lf 9731940489)) (node (lf 12416639157) (lf 1135043453861691432) (lf 12416639157) (lf 12416639157)) (node (lf 6510321693) (lf 7969795155348894924808) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054703836) (lf 9003074050948594499626) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14698127515) (lf 1080959575597105176) (lf 14698127515) (lf 14698127515)) (node (lf 8486430125394151096454) (lf 7600977392753112088630) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 91268860657676) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 108864805060676) (lf 3424537) (lf 3424537))) (node (node (lf 352291) (lf 819740897712603164) (lf 352291) (lf 352291)) (node (lf 8707854107422429315212) (lf 8265123242996786741326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 7969741118750436147220) (lf 16175194343) (lf 16175194343)) (node (lf 3244363) (lf 1098997064119681112) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 7896017197248293535772) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133605092909203) (lf 1004418174752014344) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679219) (lf 8707691946493453205524) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624270987) (lf 819734300642705424) (lf 13624270987) (lf 13624270987)) (node (lf 64325524332597) (lf 837769590141796392) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526963769417) (lf 1004421478253002834) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641107641) (lf 108862791794726) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 29139004497941) (lf 9298077826646756917264) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107771) (lf 8855256909476329340980) (lf 8389107771) (lf 8389107771)) (node (lf 1135030266232520860) (lf 8707745983091911983112) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958111) (lf 8707746009480191049784) (lf 1958111) (lf 1958111))) (node (node (lf 121506572230797) (lf 1135007169977434136) (lf 121506572230797) (lf 121506572230797)) (node (lf 118760746287240) (lf 8265123232001670463546) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129453998121) (lf 828739304229896204) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326247) (lf 8707836088069808390212) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1155205) (lf 3211625) (lf 1155205) (lf 1155205)) (node (lf 128654538793098) (lf 8043681221830785957916) (lf 128654538793098) (lf 128654538793098)) (node (lf 6241853509) (lf 1004410480183771174) (lf 6241853509) (lf 6241853509)) (node (lf 2007157) (lf 8117450179329202356244) (lf 2007157) (lf 2007157))) (node (node (lf 702640716170477700) (lf 7600761199080276983824) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339772796967) (lf 927851479636181032) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 630578721601978376) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 7231952432688632627242) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159251) (lf 918820090991050776) (lf 12282159251) (lf 12282159251)) (node (lf 680003) (lf 8855355988668131672116) (lf 680003) (lf 680003)) (node (lf 12987084341976450695200) (lf 9002956938666584981512) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248952545) (lf 9003074058645175894072) (lf 17248952545) (lf 17248952545))) (node (node (lf 188431) (lf 963882476215304216) (lf 188431) (lf 188431)) (node (lf 8634058123378647646346) (lf 9298086864632337252424) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1941613) (lf 882782499758440460) (lf 1941613) (lf 1941613)) (node (lf 3277107) (lf 120959835799626) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355901063) (lf 3408249) (lf 13355901063) (lf 13355901063)) (node (lf 11745452175) (lf 9298086840443081441308) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215151126) (lf 1826876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1117027414004498612) (lf 8117513229723985657876) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 13892706443) (lf 6641611572038928285712) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 1080981565829988392) (lf 1515577) (lf 1515577)) (node (lf 6510321755) (lf 747672308961034248) (lf 6510321755) (lf 6510321755)) (node (lf 114852565098911132447113276) (lf 9002893906963499352106) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 84628054252200188107210772) (lf 119852807553048) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 98531217821735768226848834) (lf 9150593965840568942644) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990891) (lf 7231790286609372577804) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 15838576700) (lf 3293449) (lf 3293449))) (node (node (lf 2214830097) (lf 1008926169741606936) (lf 2214830097) (lf 2214830097)) (node (lf 130305886871749) (lf 9150548943038434689100) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135039063399416036) (lf 8707836057283482812428) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178821) (lf 134155183489116) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110510650499207) (lf 3383707) (lf 110510650499207) (lf 110510650499207)) (node (lf 100617462112403) (lf 927837185984806952) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510288983) (lf 14966931530) (lf 6510288983) (lf 6510288983)) (node (lf 9150697582724241866934) (lf 101166210285606) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 9150404794865009737744) (lf 1204243) (lf 1204243)) (node (lf 136351858475188) (lf 9297969756748374245422) (lf 136351858475188) (lf 136351858475188)) (node (lf 8389369933) (lf 828737105206640648) (lf 8389369933) (lf 8389369933)) (node (lf 1056879) (lf 11945869362) (lf 1056879) (lf 1056879))) (node (node (lf 14698111115) (lf 837768490630152216) (lf 14698111115) (lf 14698111115)) (node (lf 48933166964805) (lf 9150503894947532996662) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876165) (lf 7231889365801174908940) (lf 1876165) (lf 1876165)) (node (lf 3375389) (lf 111063828348996) (lf 3375389) (lf 3375389))) (node (node (lf 1867956) (lf 927827290380107804) (lf 1867956) (lf 1867956)) (node (lf 12322920488879339913230) (lf 8265123247394833252438) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943791) (lf 6789167512429386874900) (lf 16040943791) (lf 16040943791)) (node (lf 3457357) (lf 9003074078436385194076) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 873778601320824964) (lf 3440993) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 57728185999369) (lf 9150395794262824747036) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089990970752647314) (lf 1004410478438940684) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7718199347) (lf 909808493555843092) (lf 7718199347) (lf 7718199347))) (node (node (lf 7453250302387237781643) (lf 927820693310210064) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416622771) (lf 1008906378532012072) (lf 12416622771) (lf 12416622771)) (node (lf 123709622509769) (lf 1004423677678944344) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153058410315055288) (lf 11140923430) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 83417800140907063963435012) (lf 8855446040869469945872) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570810909) (lf 8043618184630142189620) (lf 68723570810909) (lf 68723570810909)) (node (lf 794719) (lf 8707754990291166740488) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 111063023042616) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572181645) (lf 1008908577555300376) (lf 121506572181645) (lf 121506572181645)) (node (lf 99739700883462732043010058) (lf 9150593969139103825978) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742795) (lf 945832893065166860) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 1062957271447568452) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1613957) (lf 3375473) (lf 1613957) (lf 1613957)) (node (lf 7315365931) (lf 9298059818845317169180) (lf 7315365931) (lf 7315365931)) (node (lf 5973254165) (lf 1099000915765919782) (lf 5973254165) (lf 5973254165)) (node (lf 8121131061) (lf 108861583835156) (lf 8121131061) (lf 8121131061))) (node (node (lf 918820095555379332) (lf 9297861653864642740240) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101717107957927) (lf 1117002666804314152) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 6567707497755597504520) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 11408998442) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905047) (lf 1008892084880637976) (lf 14429905047) (lf 14429905047)) (node (lf 1728707) (lf 8855364995867386429492) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942040) (lf 9002983960264349253640) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3187075) (lf 972885277557686332) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 1117004865827602456) (lf 1319067) (lf 1319067)) (node (lf 59928551710789) (lf 8265123239698251857992) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389533805) (lf 891789699013197836) (lf 8389533805) (lf 8389533805)) (node (lf 3424567) (lf 8707836091368343273546) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271623) (lf 3506553) (lf 13745036271623) (lf 13745036271623)) (node (lf 131403384971407) (lf 8265123215508996046876) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415315) (lf 1004411581708681284) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147479) (lf 8117540251321749930004) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 7379508356586416799760) (lf 1187857) (lf 1187857)) (node (lf 31339772715033) (lf 1080983764853276712) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241869901) (lf 747672311913824264) (lf 6241869901) (lf 6241869901)) (node (lf 139105067180253) (lf 118758665027626) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269787) (lf 138546786926616) (lf 1269787) (lf 1269787)) (node (lf 127007486189767) (lf 9298276004821570879540) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876069) (lf 7969660049559096819724) (lf 1876069) (lf 1876069)) (node (lf 3440913) (lf 118754235842620) (lf 3440913) (lf 3440913))) (node (node (lf 6509830161) (lf 1080987063388209176) (lf 6509830161) (lf 6509830161)) (node (lf 130305886871693) (lf 9298140910026889052236) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399366860) (lf 1062926485121990668) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3293509) (lf 8117540285406610391122) (lf 3293509) (lf 3293509)))) (node (node (node (lf 109960357789828) (lf 810727101253836816) (lf 109960357789828) (lf 109960357789828)) (node (lf 837769598330101906) (lf 1135002771930857512) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 53332287348809) (lf 14966997074) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528306077753) (lf 11140562982) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 82814444134824463330082835) (lf 8855274904083629555728) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 94905178124558541550600218) (lf 7527109347266800336942) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890977997) (lf 9127297032) (lf 123709890977997) (lf 123709890977997)) (node (lf 974959) (lf 129754318340146) (lf 974959) (lf 974959))) (node (node (lf 33537050976269) (lf 963869282075574296) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259986953) (lf 9298122883533751631926) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 9002776796880513089548) (lf 7986798631) (lf 7986798631)) (node (lf 3490077) (lf 118760409858116) (lf 3490077) (lf 3490077))) (node (node (lf 1368103) (lf 1080949679992406044) (lf 1368103) (lf 1368103)) (node (lf 999912930287337614) (lf 9298167937122211463254) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8855513644349823500462) (lf 765693307493105684) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408207))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 286725) (lf 286725)) (node (lf 100617059360903) (lf 7527055294175667142684) (lf 100617059360903) (lf 100617059360903)) (node (lf 6107619411) (lf 9298240000213807661152) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792662171752) (lf 801722104512135188) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5033271307) (lf 918841538044854318) (lf 5033271307) (lf 5033271307)) (node (lf 1482805) (lf 927840484519739432) (lf 1482805) (lf 1482805)) (node (lf 66526426882073) (lf 852063) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950812216) (lf 7453367402570055188518) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013723795) (lf 8855337954478412857360) (lf 12013723795) (lf 12013723795)) (node (lf 137451504287914) (lf 8855355985369596788782) (lf 137451504287914) (lf 137451504287914)) (node (lf 139103053766813) (lf 1098953083654209544) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 101162049568824) (lf 2105583) (lf 2105583))) (node (node (lf 85837127537679366701088780) (lf 837769590141796376) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12101532535098123534344) (lf 7527172404258653405242) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16577781927) (lf 828739301277106188) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 7969939303522319876164) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 3959808043) (lf 7379535384781250838556) (lf 3959808043) (lf 3959808043)) (node (lf 5973368853) (lf 1062972117002059788) (lf 5973368853) (lf 5973368853)) (node (lf 16443662515) (lf 81370840268820) (lf 16443662515) (lf 16443662515))) (node (node (lf 5167620109) (lf 1116971880478343184) (lf 5167620109) (lf 5167620109)) (node (lf 134702322573461) (lf 918836583665713192) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159866687688) (lf 630578718649188360) (lf 123159866687688) (lf 123159866687688)) (node (lf 8255332411) (lf 8707836071577133973542) (lf 8255332411) (lf 8255332411))) (node (node (lf 98966516703378) (lf 9298275985030361579536) (lf 98966516703378) (lf 98966516703378)) (node (lf 1515681) (lf 8855337974269622157364) (lf 1515681) (lf 1515681)) (node (lf 1827035) (lf 118756383326216) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 134152767569976) (lf 17249050873) (lf 17249050873))) (node (node (lf 990878240020267148) (lf 927851479636181016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129206509478091) (lf 7896125307828606435400) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726091) (lf 1098955282677465100) (lf 15906726091) (lf 15906726091)) (node (lf 3408175) (lf 129755660517446) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9597689991) (lf 3506545) (lf 9597689991) (lf 9597689991)) (node (lf 1351139265865924620) (lf 8855355975473992138780) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 7852302357) (lf 1062972119552196658) (lf 7852302357) (lf 7852302357)) (node (lf 139104664576181) (lf 115458653700116) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5301739535) (lf 918813493921382416) (lf 5301739535) (lf 5301739535)) (node (lf 100617327796375) (lf 1117004865827602472) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407790235) (lf 7969660047360073564168) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366077) (lf 1098971775351881770) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 18143619751945) (lf 98959536488472) (lf 18143619751945) (lf 18143619751945)) (node (lf 1026932878649893058) (lf 9150548929844295155764) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 106994141370981130044981282) (lf 1098953083654569992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 13288128572) (lf 3326211) (lf 3326211))) (node (node (lf 1269903) (lf 1117005965339246616) (lf 1269903) (lf 1269903)) (node (lf 59929625468997) (lf 9298239987019668127816) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873101) (lf 120955675049996) (lf 132507057873101) (lf 132507057873101)) (node (lf 3326265) (lf 134154512400466) (lf 3326265) (lf 3326265)))) (node (node (node (lf 40133852274697) (lf 3391869) (lf 40133852274697) (lf 40133852274697)) (node (lf 16107552912) (lf 9150666010240467468316) (lf 16107552912) (lf 16107552912)) (node (lf 135804116164807) (lf 1062972120760156228) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 8707854076080038838292) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224996691971768328) (lf 8855247882485865283600) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524279119897) (lf 1135030259721961512) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605853) (lf 93467615510536) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975724) (lf 972870984980430890) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10537361555) (lf 918829986595848216) (lf 10537361555) (lf 10537361555)) (node (lf 127007486173319) (lf 8855337975369133785142) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315693637) (lf 6789149493632830849036) (lf 7315693637) (lf 7315693637)) (node (lf 3195157) (lf 129749620686908) (lf 3195157) (lf 3195157))) (node (node (lf 15100813457) (lf 1135043453861691416) (lf 15100813457) (lf 15100813457)) (node (lf 1062970472097464516) (lf 9298239989218691383372) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584210991) (lf 7231871355800711905300) (lf 7584210991) (lf 7584210991)) (node (lf 3424585) (lf 8707854113463434182744) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 126456052433063) (lf 7379508363183486566428) (lf 126456052433063) (lf 126456052433063)) (node (lf 7718199315) (lf 1004410478170505224) (lf 7718199315) (lf 7718199315)) (node (lf 16175194349) (lf 7748461254658811691028) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476770955) (lf 702640708586242064) (lf 11476770955) (lf 11476770955)) (node (lf 64325524299827) (lf 1080962874132037672) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120901705) (lf 15839518828) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554777) (lf 8117450189224807006246) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161436819) (lf 8265060158517142978576) (lf 14161436819) (lf 14161436819)) (node (lf 4094124085) (lf 7379517383576880857140) (lf 4094124085) (lf 4094124085)) (node (lf 139103053652125) (lf 7748515291257270468616) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056415) (lf 7748515317645549535288) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736230924) (lf 1008906378532012056) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118760746303684) (lf 9298059835337991585850) (lf 118760746303684) (lf 118760746303684)) (node (lf 66528037642341) (lf 7748461250260765179916) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211559) (lf 9002956971651933814852) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122437) (lf 3309923) (lf 1122437) (lf 1122437)) (node (lf 129204361715851) (lf 9150422815860589019164) (lf 129204361715851) (lf 129204361715851)) (node (lf 7852417093) (lf 9932890132) (lf 7852417093) (lf 7852417093)) (node (lf 16846315699) (lf 107762072190996) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321394720901) (lf 6715317483540607893520) (lf 86321394720901) (lf 86321394720901)) (node (lf 16443154581) (lf 1116994970222805032) (lf 16443154581) (lf 16443154581)) (node (lf 136354476007624) (lf 76974940848136) (lf 136354476007624) (lf 136354476007624)) (node (lf 16980599003) (lf 1098969576328986662) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691192343) (lf 819740897712504856) (lf 3691192343) (lf 3691192343)) (node (lf 565315) (lf 7896125296833490157620) (lf 565315) (lf 565315)) (node (lf 12987084341976450695256) (lf 134149546344456) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249018097) (lf 8707836081472738623544) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 1117002666804314136) (lf 270351) (lf 270351)) (node (lf 8634058124478226456770) (lf 9150503904843137646664) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846250187) (lf 7748515293456293724172) (lf 16846250187) (lf 16846250187)) (node (lf 3162419) (lf 1062958370959196230) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3277173) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 8265069172313467502620) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 1004423675531460664) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 129752305074196) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745239183) (lf 1080943082922639376) (lf 11745239183) (lf 11745239183)) (node (lf 1107986675685277846) (lf 1080977167783411752) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956933029609626) (lf 9002677715489687502856) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 7969876238833885413418) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 48932092846089) (lf 112155286634520) (lf 48932092846089) (lf 48932092846089)) (node (lf 1026932878448541828) (lf 9150566944242804670516) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876163) (lf 6567707499954620760076) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 14496235580) (lf 3178761) (lf 3178761))) (node (node (lf 999887088542466190) (lf 1080981565829988376) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12249124504285601153036) (lf 9150512914241415659596) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091597) (lf 9002956940865608237068) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506491) (lf 134154915053656) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760605869319544422404) (lf 3506557) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92487031301390908245950482) (lf 819750793317302312) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061472918) (lf 1004418178912763974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 765703200144965670) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 7527091316375616405520) (lf 10805715085) (lf 10805715085)) (node (lf 136901614297269) (lf 7379508373079091216430) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725987057741) (lf 828737102253850632) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609204256988) (lf 828760191998033970) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12550627475) (lf 1116988373152940056) (lf 12550627475) (lf 12550627475)) (node (lf 8486466154191170060422) (lf 7896125297933001785398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941733) (lf 7969741114352389636108) (lf 1941733) (lf 1941733)) (node (lf 3473689) (lf 7969885260326791331908) (lf 3473689) (lf 3473689))) (node (node (lf 417827) (lf 837755296490520604) (lf 417827) (lf 417827)) (node (lf 1062970472097415308) (lf 9298140911126400680014) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194319) (lf 8117315071340380995604) (lf 16175194319) (lf 16175194319)) (node (lf 3293515) (lf 9003074076237361938520) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 8043591149838238384156) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089990970954113218) (lf 1004423672310235144) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986896979) (lf 9002839851673342902292) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476885643) (lf 837748699420622864) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864341) (lf 900819985864507432) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287234073) (lf 1004423677276291154) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153058410315284696) (lf 7969885243834116915238) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1946361877) (lf 8855401004873196158992) (lf 1946361877) (lf 1946361877)) (node (lf 68723570860061) (lf 9150404814656219037748) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811278492) (lf 9002893888271801679880) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153058960071049438) (lf 9002893914660080746552) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 88521223348365) (lf 900822184887795736) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 9150566947541339553850) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 9002839847275296391180) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375401) (lf 9002983993249698086980) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 128655344099466) (lf 8265042150715703230492) (lf 128655344099466) (lf 128655344099466)) (node (lf 7852499033) (lf 14966636582) (lf 7852499033) (lf 7852499033)) (node (lf 8389566579) (lf 882786897804951572) (lf 8389566579) (lf 8389566579))) (node (node (lf 918813498284261508) (lf 8264843985735028801552) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424633258023) (lf 981894675969933352) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 8707493781512778776584) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 101166478721066) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 927827290380009496) (lf 14429642899) (lf 14429642899)) (node (lf 1614019) (lf 9150503893848021368884) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450662432) (lf 8117540244724680163336) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105585) (lf 891820483057057852) (lf 2105585) (lf 2105585))) (node (node (lf 516119) (lf 981896874993221656) (lf 516119) (lf 516119)) (node (lf 8634058124478159274122) (lf 8265105225299742343240) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194667) (lf 8707745985290935238668) (lf 7584194667) (lf 7584194667)) (node (lf 3326259) (lf 13556842570) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (node (lf 16040452267) (lf 8043744272225569259548) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215052822) (lf 122609640030268) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041812513980596) (lf 945837292588253204) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745222791) (lf 7379481334988652527632) (lf 11745222791) (lf 11745222791)) (node (lf 31339772813353) (lf 1117010363385823272) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555817037) (lf 91268592222216) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792886373586534460) (lf 108863060230186) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84628054252196339615170568) (lf 123151745089560) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 98531217785703672605851654) (lf 9298167918430513791028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 7453151215494289850380) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 16375513148) (lf 3326217) (lf 3326217))) (node (node (lf 6509830173) (lf 1080983764853276696) (lf 6509830173) (lf 6509830173)) (node (lf 112713566560397) (lf 8265123241897275113548) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218402152652) (lf 9002983962463372509196) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3195205) (lf 15838576744) (lf 3195205) (lf 3195205)))) (node (node (node (lf 110510650499205) (lf 3408255) (lf 110510650499205) (lf 110510650499205)) (node (lf 102816485367955) (lf 1008901980485435432) (lf 102816485367955) (lf 102816485367955)) (node (lf 5973401673) (lf 1062972121162809418) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 7969822193439333613606) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 7379535378184181071888) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 7379517380278345973806) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 8707691939896383438856) (lf 6241755165) (lf 6241755165)) (node (lf 1056831) (lf 1062947375842558002) (lf 1056831) (lf 1056831))) (node (node (lf 14698373275) (lf 900818886352863256) (lf 14698373275) (lf 14698373275)) (node (lf 57729259987013) (lf 9298077847537477845046) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 93467883945996) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 7969903274725300846660) (lf 3391773) (lf 3391773))) (node (node (lf 1867908) (lf 963856087935942684) (lf 1867908) (lf 1867908)) (node (lf 131405532717255) (lf 9298140915524447191126) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 765693304540315668) (lf 16040911055) (lf 16040911055)) (node (lf 3490125) (lf 1099008059235991656) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 1333096278779019272) (lf 9297969746852769595420) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 8929206034056095482002) (lf 9396019212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 111830139851395719213236274) (lf 9932603412) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1155085) (lf 963849490866044944) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 1080963973643681832) (lf 101716973740181) (lf 101716973740181)) (node (lf 136904298930391) (lf 1099000919121363032) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410180837560) (lf 129753513033766) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 99516339626131) (lf 9150593946049359642640) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107741) (lf 9150422829054728552500) (lf 8389107741) (lf 8389107741)) (node (lf 778331) (lf 9002902895471056437256) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 118759604551736) (lf 8658067553) (lf 8658067553))) (node (node (lf 720662262378037388) (lf 1080966172666970136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99740291179273090748661770) (lf 9150666026733141884986) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 972854491232043020) (lf 7315742763) (lf 7315742763)) (node (lf 3326251) (lf 1098986069003403332) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3408241) (lf 1105927) (lf 1105927)) (node (lf 7315218445) (lf 7600977378459460927516) (lf 7315218445) (lf 7315218445)) (node (lf 7852466197) (lf 1004400584847409194) (lf 7852466197) (lf 7852466197)) (node (lf 8389566517) (lf 891794097059708948) (lf 8389566517) (lf 8389566517))) (node (node (lf 1171471) (lf 810727101253877776) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 1135017065582231592) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 666607515668217864) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 972870983906459690) (lf 2072701) (lf 2072701))) (node (node (lf 963870385950048390) (lf 1080949679992307736) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1613893) (lf 9150512901047276126260) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191840) (lf 990866691792273416) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3219847) (lf 990899676335603772) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 1135019264605519896) (lf 1319063) (lf 1319063)) (node (lf 42336231399437) (lf 8855446071655795523656) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 111060070252556) (lf 7584194637) (lf 7584194637)) (node (lf 3506487) (lf 118761349382226) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13745036271621) (lf 3539321) (lf 13745036271621) (lf 13745036271621)) (node (lf 1071952929991475342) (lf 9298140883638609985564) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441748119) (lf 13154115652) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 972858890352525332) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035172900632860393480) (lf 7527082309176361648144) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279136297) (lf 1117012562409111592) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369947) (lf 8707610875103090622472) (lf 8389369947) (lf 8389369947)) (node (lf 141304224719085) (lf 11409358890) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3959660571) (lf 810743593928343576) (lf 3959660571) (lf 3959660571)) (node (lf 113812943986823) (lf 7379535399074901999670) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315726437) (lf 8117234002149041668108) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 1062968266563715132) (lf 3457297) (lf 3457297))) (node (node (lf 10805813393) (lf 1117015860944044056) (lf 10805813393) (lf 10805813393)) (node (lf 130306960629957) (lf 8855446073854818779212) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 1098955282677825548) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 9002984000946279481426) (lf 3342661) (lf 3342661)))) (node (node (node (lf 109960827576454) (lf 810727102260609040) (lf 109960827576454) (lf 109960827576454)) (node (lf 1089973376620331187) (lf 819754091852234792) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 66526963769431) (lf 14496292952) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305946681) (lf 972868784883204134) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10134659219) (lf 9297996761853464100880) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 9150422825756193669166) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218715) (lf 972852292208787464) (lf 139103322218715) (lf 139103322218715)) (node (lf 909375) (lf 134152364916786) (lf 909375) (lf 909375))) (node (node (lf 51129237020685) (lf 1008905279020367896) (lf 51129237020685) (lf 51129237020685)) (node (lf 57730333745221) (lf 8855446061760190873654) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 801717703512834060) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 120959433146436) (lf 3522845) (lf 3522845))) (node (node (lf 30239724216359) (lf 1116978477548240924) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998050958) (lf 9298276023513268551766) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974385) (lf 6789203541226405904404) (lf 1974385) (lf 1974385)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p30753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106a3d2c5790086166c0378755906e186640b8754840308043d2457d818a094215bc57d0c320adc2a382050e9220c285fc6b1061542f60b581a4a17716cc04d8236a1731c6c31d86d0a16f15cc15281faa16b158c2cd50b38bf217d42ad45438e6a150a858c901014228c2857d0af1f260df47b750af87060de47d550ad89362eda242c487090212145e04df5928202844534d519bea053c0a58d509beb36440a48d5c99c333846fa814b1d7142ae38587030d3942a65ec8be709b22f7a3eec8170fb907e62ba803d03f1429e01a81f2a14b00d40fd4d43807a07da699cd331a8610bc68950a3878e0f2465b46bd8aa2154c35e50a18a96153435e500d8b12403284fc11b0311082e386820b04bd42762458532a1371ce40f4832ca1331ce42a050978e5a1baa84ac5e7064a0314127509390ce21a441f50918bce16f4304508f8a3a1c9429a508d855e421a845d05f0e4e1c5a842c73921091ebe43087aea1130aa4843c03903f1421629281e90a85420e06880f2a0ff41fc7c190818ad23f6a83fc5650ace3e1283ec10f083d0ae619182b8a0f71d443eb5079804a0d0a83bc33900a2036c1b8507580ae41ce12d8210a0e33df41e58dc4a0df02441d8506d82da05a41d8506b8a52177400e8167039d41a643a87a4a0cf147429a818720cb206c3bbc8690eed418e32f9042a0c308043fd505f8d5a1aac2ad40bd8b5617f205cc0b9002202f282ec0910765414682d8f8320a23dd282dd05b077e0ef46e5505b9f720f2c6df50599a1a34b41de8d20a0af06cc07150558d5e141c375505382c212da828c3c5077a36b2827c5e70c1541362f381ff04a10ffe29580db07fd412e04883b4a09341247c183c91b9541261e383cd1b59411e6e38fd307963dfa410c8231041411601a81f6a0870c8c0ff85e704a206d415d50418a4e1aec38b503f8c62043c14041a98c42156c3328654834f069c0de81a890c715fc02283588ea3218c3a8503d81da01e234fc6b10e2d1a6e34f87050d3540ee40388750ed140e63f087d4a06f00ac07680b69073214441c5035849603742ff8266a063152c11a502f8ce604f416747eb8fd621843ea502b87c20d3a803c673027a11b27bcc1d7037614cc3c0887510313b2601b834a9d6b04c432e8e8f82b2360634587c78ee2208c42e47b5864604bc32f82bb0d161eec43a885282571abc26641278256004c0934081811e02d203fc081001e01fa3c6c5250a851bbe19d86ee8247018409146ef8b66026c1d940638d720c1a030c10101fe073a001c003003e40ac00f81f7004a15bc7c1405f8f8e1e32002c56f03ed000e062806300c2017c06380dd017e000c00243ff8bf60ffa201c52b0bf6100a1a4c33706911bb637687030ddd1e5602a801c8e7b0a9c80340038f6a40c401280231c5e007c0fb8573004a3e1400f90290a9e1524012805b0f2a1cf40018191032e02b44a8852b129a3a241c881cf202e403239ec55f0af63de43c6873d1066166c33e8f0c8f2b007c8148549017a02dc0ce8017011e02443ca894f1b0208444a8825b1d0f14ac1ff4d819d1e0f0474347958abe15ec7bc878d0e7a20cc2cd867d1e0208f475a47498e921e523f7c7930fcb205c3f24005818a40c4002420190ea20f2003c8610fd50016031806100be00940108023003e001c0028d55205e15943f79029040236246b5867d03ee07cc2a482871b0218546cc86c70c82213439e87af1d9209bc6ba82b304a6083a819c337069d40be01280210046007c6aa8db9055e407e2b981f88fc31cf43f04f79800e00042bd82029d93001c002828f205d1fd619b8575069d1f1e43088328f871dec42287f480130cdc80f4003804a008c00f80bd016a005c04780911c5e007c0fb801f20520ee400480030a9215cc2b787c31d223b4c7bc8fa11e2a084c2d0839f0cfa07cc15987f1050e0bac3a487c68f873b243e18f39847a3b2a3e1c5730f863d12764c59f0b3a3b223e1c549003e40a41dc8009000607cc1438f391cf63c041cf82130cfa1fac159873d0f860baa818c01f205520d61ef834e8e7f1cfc41a502f85f2185413847b5803e40ac0128f808e831d043da502d804200946d6502b8aea07da100c001000e15ec101878d0e7a20cc01280210046007c6aa90291b1240b40fd82871b020abc8158200a05b15742b9859b205719f46dc5029855207ca813c33706991fbe0108025003e1fba3c7c78f10c61ec26c0cd5505463602812c8630f1d407e2b8834e8fdf407c0fb47458e8a1fba810c7210d0d08060038001056a0bac8108200a04721843c650218f1a21843e1479d90a21e7280fc5751b6940760ed851d00ca14d480dc0e72033207c3afc8450ebd177609b813b003917662ee854b0bb1405e09c813500394056357816d0999404e06280e4a0231704807c0a5079d403602b8212837306e40d986a505fa1b4c3a6c7c910ea21923a5c5e70e4a147c06281dd0a6a206440f874d0e9620443af8843096e038c1e28608a0170a7c08182808cb3028406f46538cb215343295009891a122c23a89d0a00f040c3138280a00b06fc0e281a4a00726f45f0848117a940060b4816d07693ffe0e081c703493d8e7ff8da507923d8a7ffc3cb078e368268dc37707060dfc68d4ffd8e063fee0b583089ff3108c21a8e549fcf3fe46ea83c91fcd3fe61e583c71ba1) (ReplayFast.packedGroup 6 0x181a8acc53503b6260a8abc81b103e20ec4219150a2ab01944c151538a0215028a8c6d30df618228a7c0bf019e2bcc2f39135844e093a286c50d226945361ff8266a29700bc0fd51498416451e832818aa28b031c1f951438ebe03928a0c15f031544fe1328b58a27b1cec3ea513b83ce150289cc7770ed544de8958536a26b078c2a0513383660bf2898c1610d46101c25a512f8bca182a896c5352257208442351298bd20942893c0e520ce182a892c6a30969448e84986d2905f20ec41751218a66447e369911d9076206a88dc20b22334064072511783c61e3287ac7dd0f0d43be0988154a1c305b45a7509d80ca0284073501b83ba029480d8534a133011c02481ce8e871d0c3c35091a036082a83cc0e30c12419e3b18848a0c717bc2005053805602d4824c01700f1411e2f786129ef30d6c2374eb5818e039243dc02f03e521e638f887789e614ca43ac10f0c620a0a439c51d1ef11d2e26b874a856f07ac15b47a586fa1e92434c1d720cd219e16f906290c3121c75a4859a1fe4382428c7232139213e38e90908f6b0b843da484ba092411a422c52721e9208e28f90ee8afb0c942be48178a4a426240ac32f20f11f4e28f9052849f0c94127422983da08a21d1c333074514d628e853486ab0cc41aa435986620d6215dc323057508160f58204840707ac1014251864a09421cfc333073d0936192824c84e307bc1384343865e0d0a1abc33106ad12de28f84b687e7148c1f944b38a3e12ca3c0c7d30f0103f63e980fc8f831f4c3e047ad8fa61eb23cdc7d30f351dce3e987728ec71f4c3b141bb904606ea3bec8230ef91fde41187f69003208c40047d1904620523b0c8230ec11dc64118770801b1f4400647578fa21d5a3dbc7d10f6d1d0e40b87429087211442147ff908a1ffa3f4c8450fd11ea642287a88f4721143d14799908a1e6230fc8590c3d201642c88048f7321643dc480b90b2202a3f3c8590fcd20ee4348866902721a4409480390d2200a3f9c8690fe51f2e43487ca8f4321a43d0482b90ea20aa3a3c8750e8d204643a8810900f21d440347fb90ea1fea3e4c8750f911eee43a87ba906320ec42747c590761f123f6c8510fd91e2e430878a8e77218439d470190f61c02417c8770e0120b643c8700905721cc380461f9096187a2a3c82d0a8d20a64158546904f20a42a3478b904e151a3c4c8310a8d1e1e417854683771e240dd47858f0e06ea3c0c78b03751d963c281ba8e8f1e040dd40fd8eca03f2006c74700191d0e3a1800c8e771cec0065115807640ca17dc32105f50bf619082fc896b147c25a44518a42114222ac52108a91166290845888a7148422944578a42115a1fac52307e90e76199839c87430ccc1d045338a3a14ca297c51d0a5d14c628e85309ff310f47fc4835866e20d2882c52722090d3619b834c8257149c09545438a4a150a815c33720550d3e19b834ea1a70cf4869420b83ba423a06bc0d7041541b619d906ca0df0cec837507d8c6241f2825c33b2095417619d905c90c70cc44314ec9866e3b2280ac507202940a601c902886970cdc1a544c98a4e13221a3c337068d0ede19d83b687630cec1d843af86760eba1fec52b07f90fee29583fa880314ac2004417867a105a20fc33d083d106619e841886df0ce41b744718a5211c2237c52908dd11b6294846c86e30ce41b8436d86720db21b4c33906d10dae19c836a87670cec1d943b586760ed220ec33d083911a6294846888d714a4235453f8a4a14fa268c52709a1133629384cc8997149c26544cf8a4e133a800c33b200114f6292853c8a8314942a051038672440a889c56f2089432e19e90caa11b15cc84650078a52401a004c03b001144460aa876d903a196642c876c830b075405086590366061283ac58920e91e0e3c181ba9be73a346f98ea9087a3a4a407c823101d1ef642c87bc9d4705ac0cf4deb9bd63a8a887c255221b024c11a510ba0d21e5a80ec0a5203944260cf816d0a2120d62b68834a20f17142e5855aa20b05d4095510380ae16241b8510181ae034c00e4015802a153c0fb50ffa1fe109421f843b1c6143fe87f8433085e38ca87fce53088e3e1a87ec6af0a0e1ba220dc33d08353a3687e8e8d088e37b287ec43f0876379a6f5d0fd1bd6111c74550fd886610bc6f350fb82be062287cc4331f1143de22384331f1543d60ba80cb039d43ce391848b09da34040eb90f1904a06243bfc7d30efd43be0b286a9080e12d2876c6b1060d08b611683068a6f147429b434d80620d32875cded1cfe05f46b750e984a6084400b8230a1cf124c2458479139943962f685eb0ab5438e40e885790b2215a680c51d03ae13b42994cc99a0233240c0818319413326664817d1965340665f8ca702fe34026a1c5751a85438671d8f97084e3e3a86fce691f3610c47f1441b8c62106a86ec04b21aa00740ef80cb02d2073a751cdf31d4610c47494c339866326c2188c68a1b738ac7ac84311e89106e087841a9b3b36746a984311b31436619d85b30ab5435e4ef8ae500ca247a815c03720554356017804b00f11e7e3e8879e869f00f41a750d3820a1072868c02d024a433e00c8078a19b14a429284a884570a1400e822b02e60c2a865c5270a52105a864c5870b061c5a137c1ef04dd431e19e8105083543163588308a1871cb419650c1867a)) (q (ReplayFast.packedGroup 6 0x1f5a445c729111543860f191c296bb01840944b59805a426400e4b559ec2388c2238f3c966f426403c4b1fa23a14ca58bc03106912bce2d98e8695230d7c1fe4983a272061a474c5d9014e3692445c5ef0b9e184a22cc02d025109ee853845904ca2d641308af30bce260c0ef827b0a1a430c5aa872511162cdc87085bf0c12211c41091589117260c28788e884f711644c181df16ba09ec43d80f284f711641328b5904c22bcc427883d20d216f438e83251522260c0ef888b017e071c06580cd229e4624826819f163e089458b830504f600e400e4b3f82da14040d24a1d82ee0c224c1d0a7167e2cdc50e80a71306049c08b8d58969f152c2aa8654967f116450e8b4f04ca2d641308af30bce2cfc8d78b550e4a0c4c58f86b10e5a075c8aa8609108e20842768534a2ab16d4373913f8ae607d2891c235046216cc8c84b4fa14e11641308b3f1b362d3c7aa85d103e92d3e11f8ebd168f07cc0fa801120612cfe50e8b5d167e2cdc5ae80a7063e429c6cd4b3f967e287418f920e967f28748bf84d3143a116459f91cb16aa13f45a786a3063e09841328af316b216f438e9123109d2cfe22c881f10860984579884f227d2ca6405881c8e970d7c20046ad8d5a08da22cd0a70e9611648ae81e1218623a681481a68e9723a48ae84590a1a2d54269850f0a0e2cdc5a780a523ea2bcc1318b590b7e1d2c6e58b1f23c21b740b5822506151166853915d03c22d74474845916aa426c39c90850a820b54239850b166e02942e08d9b1b960c542ec8b1f04c605ac5798a91033e03148aa811301c2260c3ae81d922f911668ae81e111d2077438f91d70a6a207c3af845916b2098c5798a91018a455407244598e3e23a40ee915d03c2475c29a881f1086206c3f9881d101616f48f686090c0e2bcc37e86fb0bbe17948d98b3f15220c5429583ff01b610042ca8b1f072e0d44594816b20220d6c0e78b37168e04b41d28459080e2d3a8aed15d16ba48645ac8729243a02e48b4915d16ba48645ac921d0172173c4748a1d03aa02841318af3018a038c3af881f0eb21fec39491cf2392177c38685ef0a62425c59f847307c20fd41a88489071e2ca290ec8e9143a0754050921916b2098c57980c501c61d6c3bb875920d245745ae87291b3648848e78b5503d2150426984ff169e058490e51cfa2ba2d7490c8b590e5223a450e80a1239e13c48e485cf166d48862ef860f049e08f46e55169a2d22d5290fc5090a814866853915d16ba1cb44748a1d01420754548921916aa07a42a0915509a613fc0738b4f0eb605843bb921d9306486e08b8186a433287447480a1243213b46e3521991d2287454880a103aa134c8aa9090a2bb23a450e80a103aa0c7c6cd80b924322d6439b826315e60314071875b0ebe1ddc40f91cb16aa07a42a084d322ba260a90cc8e901420c7c6cd91a10b7a2d547aa873903d20f942a0474b8416206440886a902ca469c3a584b7167e482c57952179026206a90ac1e30a16470a909c1d900ca0392908c0c701c5483e27c8f50a41b179406390788a1b1cac286520b872e0ffa904c807103214da903c8210a6941ae057906aa38b057c8e2504d8bce4134100c2010c1148160b381690039438626984d721c1471618b91c4a40704bc0ac520182da06928ffc7630ff147f631290c6a3f7073c163825e8f0b1d7c3c247fd90261ff28fcc83d0c1147de2ca8069224d47d60ee80c501c61d643af9069103e14d437a871f049e2d741128227163e47ce0b590bea3e314dc3b6815aa3df15c432a51ed8e4a07748ed84eb0415476e2f380c51032207c834875f108642548ed80e2a3d71c1438586eaa3d319ac38b51e7873247962f483f28c5718ac38b51e38bd2093a8f0c5bf23bf082c40d87a1048947760f090bca3b708fc30451d9904214da8ebc4d309b2438687081a4a3ab1abc27f86eaa3a70c7c6d251d1818a179c83c51cf83aa098c5798a91018a038c3ac875f20d2207c8e5853516ba1bd4127857d044a089c0ff8b1f162e1ac485f8307037a072486182c10e2d473606280e2a39713cc38f8534a393134c26d86eb0d5e2d3a8e3c15f238b1a9417e51c38e6a15028e0c5a904651fa63f4881ea37f089c17e51bd80ce03928b5c6af02da45aa8ddd1370c1146e60ee8067092e46de29b91b58eda05628d9c725223e082a8d8c037069146be3958509227546b6033849701ce46ae80c8536a35341a43ac51a78d520e6425b51a5a02e0b428d1c0c907e9419e83380e2a34313cc8a4519f8d7613428cec11702a945260eb80a10416452440f81b323371d7c07151998cc204cc22b51458bca45128cbc54d050146563bc865902a9464e4088774a32305dc267518f8eee1e0a8c6c77f10e1462e0b286a905f9462605f80d1049e17a459f5187809608428c2d11f0a69415e82b818aa30715b41a35181826205628bfc1d3130545f632c815aa2f744e40a951798ade07d28bbc16d099d45d62f283f2a2e716241b75171838e03ca8b7c6a3096d45b63e8886ea2d70e94267514983ae45228b4c50903d215028b3c3a507fd455e38e915704154596352884f0bce089c899c83d20d21f24899824e83731a9436981b910ca41a4127516383c6142c2a0516182ee1aec267515f86b60ff28aec4fd169e05848adc117031118361ad84010e2211ba303c60d0dea) (ReplayFast.packedGroup 6 0x158c609533d98624cee38481c3267340a4196473f87061cfa99bc5a9046d30a601c800498270d0c1c1837706fe31b46098c2919014c2629281c30392149c98444118e7610443c55335a60e31f2614c5290a5630a2999c0c703ba46ae8d580e4a66315bc8444c5d8a5214ac2bd8579186a440c62e4c718a5214ac61e910318e14cbe292852709c213b45eb532d8b521752995d12b0c114ca63138103054e0a0a993c2ab03e94c96022857f06ad4a2601b856d25114c6601b883526314c8e2928529071a129a990c1db0e4614cc98fd0e30d154c76888853290c30ba4430531b8a9608da98cc70f0e12149429383e10dce1442954c549255100261f18008a62f0f7c88ac56d22294c5604d85b3076d4c4e00b80b4a623149c29583b1075e00442a59032a14b15cc852530f8a52149c9815305820604a297dc011076d24ee49d92fb13aa13cc4ed52fb89b6139c4f051e38192478a614c38b25f52fde294852709aa2fda612d12b0c15306e60d908d260a309421d8c2898374c14612843d18352d0e2438b42a60b4c149868c1aa60f14a42939306a60b421c98287090e264c3460d90cd055e1a62986c447086230a4611930b8c4a432a984c19f0a254c1e0828418a60b0aa41558c1b088e30a2981c33d20f94c060178004a10f15bc84352ff8a4e14ac97ec5a7075d4bee026836aa5f31c7c36b52f78d7605dc185517380ae45ca97ac51d09d618e4428924fa1c61a1a49dc93b249e24f2979c72f0d391a7e394869ea5e344e42cc5171837a45c2977c04504051f0632f87c0a5db155411b52eb8e22184a974c4a30a854b9e2d485d6a5cb094c91652e38aa6084a970c5a707654b7e2d983b4a5bb004411a52db8a2205b428d52d98a22146c0b684d0a5af12bc33384a6a5ab1ac437352d38af64872968c57906fa166a967c375259b0f2c1a152cb8c9e1b9a928c67324a14b2600d80baa58f12e486952c58d2a1952961c6950ca54a3e1ed928e8f6f09c43db8788a58300cc95fc10502494af62a592bb8aaa19423efc7490fbd4ae6009801b016d4ade00b80b6a56b115c1a88400a56715342aa85daa5270f7494952b180360a1294cc37d25314abe03687550b314ab62ba9044a55715e42cc47d78c4a43023abc7e50f0d1cfe10e80250fbe1f5c3ab873f00de0b8485a52a98aa2176a406c00f03ed1ffe3ff880ca54f15ac32885550ba54a962a485510bad4a8e098924925431f1c0aa529f872212aa94ec56b0dca194294dc4b9082d4a66021806ea52f003c00c8128a52b010c921c14900dd08e62d9809b0471400e8018bd3248626d2801c44f200611fc24389b8a3b347643df41bb8a4603240dd52938b4e412a948c04d00f90d562bc8354a51f12e4825528d809a0dba1d0c0890b420e82945c57120554a261f19032a50f189432847ad821e18c4142434b87c60d2a380c7ad0e014a162b981f6a50708cc118854b002207da940c56d07be0d1a93fc37d0af2010c1ac434d8ae20d3293ec45b218d49ee0828128a4f30e341a652778a9a49d600981faa4e71894869501f805e407a92dc48724b518be19086a51055105620a84708c5718bc31552718d4a1b4a8f2c0c923c947860ee80c723c214da937c0b103be06923cac1cf24821e52936c1770d76133288ec71f223949ae0ed806723e149a606580cd0039487e395921e85f7057c35282faa4cf07a440b52658ce20b4a931c71f09b214d2930c1e70f1948460ee9210a4bf077429b525d8cc204cc15d51c7863e089c8e3525b8262197422a5259903a207c42b88430d161bf43015247a02e007413a82ce9c2b17943044cf799ee052c70a514783ae058426d91470a6542b617092469e630b84097865f057512162428f310cfe3fda242c67b0d023cd2241c48513be26ac24189cc890b12148568bfaa497122c24489ae88fb11f49254d5d8302060c6ae52578cba492442e8821101e14dc92ac1ad08a944be2c9912e88fb125c23e52538b7a1b5a928c13d08e146de0ed91b6a49f13644a1524d83b60562925d24b177212644d4524b88fe12044d7447d892a11f44e852498cba1a1a923c12f247149160b3819ea48712648015241821a04240e74fbd9f7a37541df8f94a47f16541c3523d89de13c426b8a5ea47716fc4f24fe79fce3e4291cc72303b612648db523782d6073a3a5c0d90bde1d2a91ac16b061548ce0b683ab099d480e033920295e708d42f98af2a46317ec06d8400a32304cc8c8522f811e48b62d48234a2d7140c8b5522b82d64312891c16109c2427a1d6c3ad02ee448c1855229838e443c18551f9905647e282bc1d50ec21df482b5227818e0754912d1cb24474064071520d8e4a077490647858f0a038a910c1dd0a3a03943ac875f0e8e207c0a18536a43b0104102521980ce0562907c6a30da547d63b887bea32b46540c747cf8f9e06228f6d1ed14c613ec5f051ed89e613bc524407b805a01ea8f0c3f30ffe207a8e4c4eb03b647228ebc13d08dd473e2759156a393123488ec533223a1b423e0c2b90f821c020dcc2270371461638f9184a36705ac0d151918cc20ae21d6c3ad02ea133a8b4c3a522d1462631f811b1cd145fe0509078a2fb05c40e751698e061c1c26781c71d0d457635286a3172d45668c6818a8f9f1df43e751578b7a455a8aac0330169453e0e384ce82c7058c17d51398e7e))) (q (q (ReplayFast.packedGroup 6 0x3cc6798849923b1346e8578d1aa7c3018409f53df8cbe0b8434553dd89ea1b5a9edc35b0bf93a3e32f812f1d1d4f663e38158a7af05dc0b7841ca7ab126439193d382b21f1c34353d19066408c97753cf827a0b429e6c8570d054f2e24786390d194f266968fd706fa3e9a76dc42f1db54f1e24b925e9f5f35147ce83791f5d4bbe2bf92eea78b06fc23753c39d963b5c1bc8ce68f6b126c3da52cb8f760aea8acd2410839063e0b09159241d06360c681ab031d06b638687072595056e346885d0ee2055e0ad81ad02ad4f060d88188a77f014c10953bd92b21234571531f8e464c7a9ddc5bd0b7e2ec29d9d3b313c6123460253b980ae084283dd07b00e54e8e02993a2a76f16f42df8ac89b03197c6c091888b3301049c7405f8af64cfc02f8598a76b18f408c84931cc54ece249848b13b9351e32f926a9a3734e468d8d109a3f347c6a383771a2d4ec602a846306dd4ebe24b84991789492e246924aa75b029c6b153ab9c6e3464736429b823218f414d53a9846a4e9e008801700f94e9639181db093214da989c00f2625218e1de88148fcb1e4c3f28862a7470b0c10953a1890e46023f4c7e90a6d4e7e8888536a73b0d4c22b539b823205527b8c37d07063dc29ccc75500d94e5e33e8feea72b006c05a519583a646529c9d241083d4c7e24a931f0a6d4e4632f868aa71f0094036938da0f620529c5d0e30a6d4e261ed905ca70f180c345885710814e164218602a7071f749a05381811e02da9bfc30b246a05cc05d5355804a0e0c020933f26aa01b29bec1df033d4dee56285c115d54de6125933ea6ef01341b653758c2a03dc13852f1a5e20d0a9b9c7df06854dc614e8308a6df005c11a52f5812e08d2951c487254547c60ed91f0a4af11fc92b51ad83b246b284ec1d521394b3e01392cea4d71c6c97a5253892e49aa901c71d24a5472638f91c8a313076490143ad8d760eb28b2c31522c9439e27c918897f7439c5fd4c6988fe31a25fbc4eb17ed06ee19281baa3cf03248f351a782ca469a8d0c31f234144c6270913090a31474428532f89ee4cba969c21b25a51056335841485f70c5c17d515383c6454a919c50524652cfe0f18b3ea397075c8e5422d8d7208b240bc1e5102d405629390149d2b15e42bd8e94a683158c9a0536d89720ed29b5c3a901aa0ff28ebc67323ad4da631382a10ca94bd624592f4a6cf197c15c53658e221c3431990e4a6c31acc9b0536380aa0daa9b0c16d08261414266535f8b560eda9aec58106d94d6602881cea64f12242468898a013122424689b09a3311042238e649a13342468c900906fa3e0268ccd191a1934269938d191a114c9e8048f6ca6333ea41bb8fd8a0130e0c1bc8fa49a3334ac1bb8d18853f0a7c0d14c9788fe325a5fdd00913be402423d8bfaa5c717cc2ad516989fa0e948b48541037a0704267870d1d0d4b162de871d0c114a5606385e507e949e604c84c1076948260478236a2fb1c9c34b50cb8a4e45f283ec1e10659327e0eb8188993b075c0c54c978e464922636c575069d305e1c68c1698d31c8c0ed920924b5318e99d81a098bb13644df4c4581f203dc6224c4f805e01f2626c709038631bc1964c3da492201c4294c3b85de4cf261ac57318d9305e2948527219610642a68013204d20de945931885df20dc61d8c17022614942948527189a30d4223843d186630f464f841905de432a61ac5250a52149c61a8c6918c610fc20c90cb18ca0bbe00980190aa6153417781fa989b073429487130a4e313461a8c63067a41f420c90cb059e00649714c4d888e10f49ac8c9e982f30ec41b8c372616318c2b18029087a15cc64a8c4126b6313460b8c14988315cc9934c3b906e30dc2188433084e31a4632893b06a214942948391094d30e62b982ab2589305e866821d029219dc3d2493b8ae64d6a41bc8370a9a432c2b88c7d0866324a41bc83724f2320421f842718fa4c2c6494837986e0d4401e9027072630dc61d930b26be00f48138373067e044c29285290386072463784a903f2192c64e81a3106e24ec627821d182d24ee2928527085a24ec6208149189920de2928529095219dc61c859b106e186464b842d18b9327629281c30392149c945819f0a2931766278c5d182d325e6208c4d18bb008c94a4c3b98ba324c219843f26c2325c61d8c9d21964d749ac5361807a044c38787090a4a070c0e48527205620d40cf93578dce145262ec7090a4a14a43898445087210b461e8c9f1936432c2a98c5d26ad4d7e2af8561192600f49af8c85106a323a9afd30b085a31f29aec55318b931b615581fa986f14ac2948c37220631b29adc02f03ed31c60be892898bb07e429285290a4e106400c82ef84260bbc2544c3998723172637c2ab03f130e62bc857b267a111c2188c71261630e23ecc7d91072170a61cc5290a5630e48818c6e98bb350c62e53598e121494294871326af1a642545355a0461d3a9a9c08f04694d4634a90cc96874d445a1897ea6a311fc24c897c9837306c60e503d809600ac81e434b8ada00dc1a5509183ba42429a7c10305460a0c2a681faa69b00d4942534b807207da9a4c01b0022049289cd13921694d1e01c81f29883318c60a857524f1020e041933718814d1607d82709883021c0428c40a68700b48678128a6830e0c40a533f8af6010410d82029827) (ReplayFast.packedGroup 6 0x51342fe4f2b84364d52667cccf088e10c47954ccf9e2e10cc7874cc5aa0e3304662842f199d541ea838447086234d2a83cd170866343a964c013259132760eb8c9c976f11e45db5505a4963c7a0d6d113035a4112a81c64b095d54063929110a9ff1c3438386e7035a191c8724e9da9fe087410b8e9ca9ff3c8c10d8e74a9fb3c8c73a821b19e153ee2f9904b293d53e67868cf107063c8aa7bce771e5a086c67954f5a9ea125424b895aa9eb255c24d8ae4a9e7192c8be54f1a35e12baa77cabd09162ae2a76c25b041e0bb486154eb8b2e16545f254e996ca50c4580540fa81e339aa73ccfd1ea60e0c79d54ad8abe159c7c940bd87ee02f2a4bc423087634d283dc815004a41ea318c631295927464e89496a9cb1c3438386eaa9c71c9461254a983ae52a25c4c16102be2e22a70c2e128355376a6e8be0a3771c940ed91baa9bf1f343d491e2a9bb124c4dc54db891a24d26e5cdcb1eaa08ec77054d9a4821062a6bc22723c553569f185911849534e2c8860aa92f525c249847b17711c5638a9158a8fb39542178e34a497492ca3e89ab091e277aa68c7f3107d533e8ec94cda256181aa65c227049936f61bc8dbca1e343c429954c98e4a46ea90dc1d3243538260a58e08a98f192c34c54c587be0e42a2cd0ed28b24312a61c1bf039603caa60c6a502be50aea1586d2a96711cca5954bf877e3c729edc58127b552f62778534a7171c8c23f938b192d52ee31c848b09d64472a5cc49b231152de28c8540808b0114102515b89f2456a43bc71b093221daa2bc2e70932515a8e2c5bb24e11d363a691c4a96b0d6c23854b3867a11f2a58cf1f1f9e19f47e554af90761b32a56c10f083951fe139947f06114f169e2878ca957077498f547d892651f2a48cd2729223c7a9a2c61526894aae1bb92aaa953057c64e4b1f89e62c7a3f4c4af1e3d0e1e3f48386a7ab076c9ea54a78ada0e42a52c45b0721528e2c08370a9430efc71c549f81a20ff2a4ec0cd00b13e8e6938fa306fa3f2aa4dd49b06fe0e1467c549b9e820e0468154999eba3cf41c18cfea92f26a423c89ae93a31244247847713a152566938f7d07063f2aa48c1491c913bc62c083688a7f079c29f4eef8a925242720c28d1de11a367858e0905223bba241ce411c9e0ef4717447d88fa120a19ec33d0d193a5e2bd8e96a9273df47df84291f9152462a585fca91f05840af8b96a91b13ec2738bd6a91716ac1d95489811a022c0e7405180a20db2a43c5ad046952161359190a907025c0e7524f8916493aa40c93d023625faa3fc1c5059d51f62468491178151ee1c18cb0a8f302ec00d8124a8d30b84a3454778e3612642778532a783045c27c871f091a4f02a3ac6a5062a4722a2fd45f0ed11d363a69270a8e702e46e55411891a13b4a0850b98c761c8c85c487389b6058443954718b5a08caa37c11709ee4652a1fc1310cba124c173943ea543197409892a10d1551b61cc8fb8a8d31c6ca34546b8b7a16fc59c546983a6124c08b86392835519e01a8080a8cb0e341f354638e1a1c1c37383e50dd1518688881b121e53fee13c8ffaa1e7045c879531d8e3e4c72209c4130c65517e0b08746a83704bc32f941aa8bb057c0dd4a1d84f22872a2dc2cf059a04e410852f5a5ea0c22a2cc1730469515e38f811509e64f02a2ac4a324c14c760ed848d023213ac98e545386b611a2a28c1db24d5513e2d185d4a89b16041c8544b8b5a4d4aa24d0e30d114f060e98533103a206c32c87772782055285cd0b90a651f3e38687070dcd0bee27c82fb062e057c3e754478b46175a971c5f725c5511638d86390d0d510e285913aa8833cbc78883cb1b2150fe08c863d283550f615586e6a87700cc092478f8f1e09c219ec33d067211a2a1cc1950175444624681db022e444468054378d52059425a415b8232056a379c1190b261c84249815b8c7a056a346c5dd08dd1a2634686f30d1150ce38f9432a86b18e4368524f8e4618f4274924ea86713bc297543183fe37aa85cc81d1036215c41d86870df242e264ecc9d0a614fd623793f508d150be5f4863d1671479e7e58f7d06ee3e8a8d3d1a70ffa479aa16c1db025e504264fc15f0eee327aa15d18d031150a631f827a905f20bc90747cb8f961e0a58fcb1f24e1509e27a863f0dad200e27a8341023218fc4018154908b04f442254258e3e46da78ccf231e320ddc786524fa49e14ba9e9c63927a54f7638d863927b9508e27a942186820f42401c44d10061daaa0fc50f0dd5507608b818ca2ef141c8bb541ba5421a1aa0cc5c109f606348c686d6a82f1c8c29b47c1825e1f02a0ac1e9282712742a15411a22214c2a07cedf07063b2aa06c13d05a5502e0f4921ea5f3074c38d84f309322c7c97c540982661152a03c1170232286aa02c7070e220bcc34c540385e21a62a00c72315d132768328c9ca7ff372433e8dcca7fb32bc6e483831b594fee3f292eea7f31c7c2758532a75f124c2488bc4980b4ebc5df849b18094fde0ae826921894f6609782e127b24e429c3c721270d4fd609b841c9daf3b5c1bb8ecaa6334c647c253f3825e46da9f8c27321894fbe1cc83cea7db04bc9b353eb83ae45061899140a7d3133c264817121813cc63918f30a7cf197422b53e590762152798c1db1e614f8e3928536a59704bc0aa51d98e4a14ba857d2cb0ed1)) (q (ReplayFast.packedGroup 6 0x78c01687390a82064c84c807ca7c34f840e755c39b1a52fea5f8f0caa3b0fa4a8e83eea103159c84055c1a9d62b1c2c88ac497ab16fc2e08c0a8ba7174c5ea847b1379174e23c84931369155e2ab854f0ba556fe8eb90dd246556f613a82ca869348140cf426f807a0d22102c06108b1002e2bd82b50432166c41990230f5e0814005826eab774c04079408583da021439d5517807a545aab8c0172ae156e644a889704d6224a88ec4f303ae4472adbc6cf0df61812adac16d03c614040d1519389c2448c8c988229027199c234480990262022a2fd45f02a956ce2fc871682eb05b40d1412b89fe04aa0b8c17502e1559e0159566ab631ccc34e55af854a0c22ad6c7290d5e1baaaccd599080156ae2b585d2ab530bc483e55a78b26254aad0c2ed2135467e0bb919f08365682ad2ca59022e2732ad1c1772b431aec184559f8cce12847bc5033a0660e3aacec56b0c254f969f28682868f15c41a355898bee0d942005583867615acac155118e0e1c14a885033ab1240ca0b8c171003936061708d80ab370fec1fe87112b33072c23842fb822e0bea8a7c3fb07fa1c348a7519f82ee467aacbc2f30659565623087168d6f1acc35b855aab2717bc74355918d5e1ba2ac7c0d10801409e01d9026ab1b0dcc257558b88b612e49b68555082d56260188392ab0f00d405a4105820a140c20c5585822e50aaac1c5a70ab51fae013839d0fd60d0aac0c60f0e2d55fe1519304aafb148c28f85210a3a2fd41ad8becaaf71cac9305291805e4a4229ec72b0a7955e62f795778e5e184a092c019024955d628f851d0a0a142c5de5573805e01341c5807caae3004403c556f812200cc05b556d812202daab5c45b082d55a624e9084873b148c28f839caacf024400e55658116024474343558a4614841aa439d810e0e72a38c7e124fd487630e826e80430084036473f8af601043ea873f20464872594d3e31652115a8a5d14b0a92461a11cd47104723a1aab1c4ff24cd08860ff939104421e6c42f55618c861924971555f8cd21c5a6c0c49b1b0121860ec806510c14f7e24d93dea5bf026c96f555580ae5552aaec6670d31556e39a85ef0a8207042005559917e019c4a3555792ee019446e55558b120db2aa9c90b00ca26c2aa8c06b00d2224aaa7c66f08dd5536315827eaa9727c40328932aa932a940328996a85318e4a1446298c5a18a438b55478cd61c5c3168470aa8b074c0ea889aaa87269448080651565188e31186210e2d062e0ea831f0142062aaa0c5730cad0c36358830c8d73412c35c85b3061554fe35184df0d9945fe0ea917eaa7b047c0909100a2530324894553b8e12070c196457d8bd207fc2be55398dfa1a2a81dc11708f6055481d8454aa6f1994331855aaa6b0d4491855338b524822a98c73305e641f2a97c72f220e198c3218698aa5b199ca88c35b1ef2072c20053e78262121c9f353f581b617eca8883fea433076490c517d8d5e1aac38584a122fa19249fa836120bd54ae39682f3298d54a6392925eaa4f0d6c91855258e42497c40e881f10ae210c34186fd0c1501ce16a909a80e31ca4309400180e6000403855238e62128c29e55218bce03148fb551f824202cc0d3551d8b4e0edaa8dc3691de254662c28716aa2b18f4a8a55178aea409a7f2c42908823f92a8ac27b0c7e2bb2a89c591151d544685d825ea9a71c84a6952bb8ad64aec2ea550f8c4a105a9aad3551f3d53d62a485510ba9063e0ea831f0142063aa79c03b069153c62d783ae8f6b165c3da54ef8e1a1c0c30954d58e42535261dcc3b1911180e1cc85e50e3a16ec27186a30c06211c3e88801096e0fce0d983f2a8ab165430353ed9e1a0dfc79152cf8ace4b3a960c19d25814f3e17093ec943b1aec50e51a38bd2468a9dcc73128a93fee35a8ffaa2ef1abc8bb52338ce64f3a86ec5892771105609b84148f2b1adc9194411866a104219cc3390f29413601790dc8f6f07bc3db4bb9864a41321bdc37b178211d45dc54e3a9c64f8a74dce9b17c93ece7928d8d07963c327d2c7230a6506b60d695069d372f7c24c89ba976f0f246c6437b89162eda0d6c1ad1d350dd61ba8f6d06f63e021bac37f06ea3e927becdc51f660efc7be47998f321dbaa4dc85921fe10f42118e5aa87b42ec1f441ada60206b2a08c2f3095d4d76025944c9b7f0eec6df44c5813213140bc4daf886636ba9aacfe5086239b2553c9f306262a9a995d4f529dd06b613281aca3b3079c841512d8e4a4cac8ec4fcb83b63ab27d1c475139d3ab6392912d0c1133ae13990ec835b06b474d950699a333ac10c8cd0994732d410c8ca299bf3ab46a2821919bd3ab610e82171d593a6e38687072879383e0eb8117282106b6a78870724c21c44a7894f303ca383ca7893550b6a06b42ef8711298603cc84180cd26ba11bc23e8fa32936349c7e5821b1d35526e55c8abb129a53bc8dd5499a9365262a78d4f12a0d54367779446a9e30bcc0f281ad04c24d542d190831dde53c42eb4cab99560ddc65a550b87060de47d85509884e10e47f14e55887e10dc2128e54a20b44149704d35888210a469a5355a6aa079415590c2aa0f079486154ed8e1a1c1c3745355835a168c386870704c2079484186e91dde4d541ef85d69c1f160c0f294ec9c17382c70b842f1c1d51362c18210a0e7160c83953558b46) (q (ReplayFast.packedGroup 6 0x42e624c90b8a73b0bb483e5133844e179c899860487eb1c2c382964906110d4e1a987fb100e0fd437e939cad0f045c08c8a10a91717eca45549b86120c142d893528fb31a3c34987168a8b15143ec4bbd978628dc2738bbc9e53110c2188f28a1ff1c4438386969cc719942c54859a1fe2164a4d8e629f13086c6f54435887610947c44421886e10d42108f8ead0b138427c84ed18015a0e6cd8f5102fe387a7a0d68319f20df47a0568386f20ddc6815681a2e2067ab3fc4071c8d47460ee91d0accb1984b32567d8dca176ab3dd55d094e1a6aa63c727298d59e60df832ca357031c8d556778cd20b42b3ac71f0a65463e062918f031559ce16a9646a8bf147ca2f538d804a4e32a2fc11728bd59c6203845503624492a28c65f28a159be391852eacdb4da4b23566b8b763f6ab34c70b0dd151461709450accf1c842c88d80acc736b4b318dc2accb101ca04429f83c205ac14f5663885e3732a55c59705be52aa9cfc1db273d1db63b68fa48a9f07742a7547785c60ba413d516f83b651da88cc1dd2231200639b907c87e720043e8839907e645ba87dc31721f559860de830aacbf0c1418381bd0e060cb2a57d4af103559762138f88a43b10847184b7796ee211a3d8c1c90e2d0ad615a921d0f624094022565b82d60c127ded63f2a513dde00687f1074537067de8dc11eee0f146d85659a10a14526e0c3bd07963702aebc273059a0b2c38595d6acaf35bc1208e7e90c7159c431538da71a01ba022c57f0089398e73184311fbd595638586e6a34f135c8d3549b88e6526ab29c1dd01c559460ee9223a44614d20dcc3150371427e18c909ea24f1c8406385e50b26449ab27c2c5042559360ee8eacac9704c424091b6a4e316f49385649837a0cb2b23c1e1218559161de8fb4ac870284913564185e6426a8bac7210b2621823fec5e529911f4e8ba87fd0fa558fe40f875f242153561209210892b1254a6a563d862e49c2b1dc1c104bd58e67ee8f91085e3fa2b1bc2272c6558d62f783faac6748448d491e28807036c201429f86160c14381829f20f941ce358872d0dd104e61788669059e0b340e6813920e61c5ab18c167023e068ab17c62d082d506e31c8493283558b60f081a2ac5716ec756562989f22912b13ca6b05d2250ab12c717098657a2b11c6e30dba1c5ab10d621093612544bf5621964a12644bb474d862e1d32b0fc64d0d350e1e3928591092a0e1ab0ece511f8f10c47e344b7877e12dab0dc4950b2e0e1a8c2c4f303ae4612b0cc099076d585e2c28667251958565648a8521ce27cab09c5a30b4a1c5ab08c499025e0b849265457863a515ab07c48b15195836a03893f02362602319c7030c65445e398911697f312345fc4f33826e3ccab05c6250839582638887070d39581e32186490ab54e5e9cb8fea8f2f1ccc3cb560595d20b9c5474b5596aa581470c843b1c55581621e843f1e89580e333867305e94b5639692d4ac0308d411885b1061157fe2c2866706e13cce333846c9cdb38dc21f8f9e9c273cccaff8e6d05563cb421e8e12abff10ec2238e5e9cdb39b421e8fec9e670aa41578f32abfb00a41a155fb81163a1a799cf2d08763ccaafcc0272bef158c2bd92f0abeb17bca5155f383ae136c29a55f18b7e13c4756523f8a1e0fba3f3d3e3103a1f9c91f541783ba505aaf7d0930c09002e30a828b00155036339940ca2730e0c89c9340abdb0aac152902eabd716bc25f83b48b67026c2d98234abd318a420e54f1897e53c2af3c3b918d9579631295e389721072a8ac2872a29578623c868aa83f1cb4a0f42398462035411c46578a96155432b55df81ea1072aeec383271d47a629491e8abb70bb410955d98c560a120d7c2590421039e0ef81a281c303840d780e68f030c8c0978780abaf071418455d58a6a485c25b47a78f421e9aae9c4a32109565e90583ceab2b350c1c8556f89a6499aa75c6b1212d471638e91c4a99b1ccca41c1e50659510e3999596a8634bac34c536f8a92154c32b5159841e08342a8936ea09b0c6c8ab4f6b8e6641f2763d4cd0415382e7b5823f1d8d333e39995a8984b44fc3764b778e4a481a5b0c16d22ee141c82a81a3034a0f74ab74b1781b618a48ac4afd8b9e223628786ec910f08c4049948291070bb491947b585e6192c34d479785e219a434e46c3892e14da2acc725184a54a22a7c72523b654a219dc4bb082d0cde6678e0a840b1ce483e82d52baa574c842873928862c5c13082050a1a078c292826501da03ac92286c3093a01dc03a94d906920cec2a785590ca20cdc1068797110e50c4446479791060d22361c0ed26fa05ac0e285d9162e016c255959520a200bc00a9285189e41340fb804d0a9a1074a7493190d862b2431c8ac68d8753ac111879720d21eec7a986c317d22ddc584886717cd1b0e18a86c313322e4457e87b516c153a6a748ab28f6b07fc3da5595a0da40042f985af2b2a563aaead53110f5574e39c855720f9574631c8a92ab9b57346e655cfab9e09ec1748a84ab9f0b8c1738ac6a85f50a4a1755c58c62494258bc38d162d155e176887a840b078c29295c5213603ac1768204866f0ee419b855720a1487607d921cab9b3e141e58fdaab97377433e8de0ab931c449ae82d0ab8f169c1da55c5a10a571403a849d03c61ce42a081930a4a03ac9f055c58a4a) (ReplayFast.packedGroup 6 0x44f49a0447d810611f499d8524810b020c23e933b010a14965fb85270a5630d461c80110aaa0eda042d33d19124cec0e681c3039210c404282ab261630ec611819f18ae0bbe10d817d13d502166448c37267a00a419782ef261a111c0f583cb18f21bac9a080872279020e99d933d22261374642870918c20cbc60d8b99038607240cf856f0a56149cb518c890a4a4c2428a83b90dca304c0fa81f70faa0a7486280110cc2020c99b8085186e1c3e2238c18810b1cec04281ef187d1c2601e883488fb1c3c6a18c810e121c4c23e8697055645e223ec5250a520e5423e470f9882300c0e1933b0e1d300e3848713006a30d434b8d430a4a14a41ca847d19012fde0e1870f8392067c26e8c850e1e1c24292852726ad2f762a98654839b07345fb8bdd26164c3c6244bdd97ee0a1c89f933b050e2f725fbc5270a524cec5fb9303267a0a642198c5697ef073462182991855109e00d8236839b0734146933c839b073499e82911896316c9858c5726a2109c62c4bef801e08420e6cc89267a0bbc99e8289052e4cec14385290a4e0734624930317bb07e461941cda67a0a24149828703fa0b5462185730e260734168862724ea0a025ebd6af09e6136450b4b99973200a40128c0c973330b40118c0e972b14a42938c472606326248dc5910b2a27fa26ec4dd261631f4216933c89bb1c2438784d30dd2137429285272d0a246c26a84df14c9246e29385252d0a297c2758a5c8f97031c2f285bd20f11bae294852701ea03e420c8c9a8cc314a429380f508323112094c011003604a226ec1c909a6070c0d281a309ba02cc33087cb17ee315404f926f0a4e14ac27584d508ea2fbc37581dd018e2e545cc891b0a6d2e66391953118052e5638781c90a4e2d441878b99260a0c2248dc81f0ebe594a3e5cc550cc2246c3e584d3038607240d1831b062a137c38787090a4a07242938b4b172a4e7483e8ffb20160c2248dc4d30386072499a81a28f971494294852717fa101c60046eb89d6246a330c4dd0392134c0e181a50e1e1c2437583e303464c1c630842918f9137633084dc86430c8406487cb237d198626981c303922f5c3308c6503452f5e26e84d3038607248538c628cc31984292852717ba323c5eb4c9588ea12344da4c658cc2134c38787090a4a14a437586e9260e44543259003219a31942148c94991f137c5f14bdd89d613545ee4c5d98ba26da63acc21149613645214c2189b613cc5ee44dd8cc2149c26e84ed09aa290a3c7c5550a9a175a330c66118ea0eec630878f0cc231d41e192891841198697f8660986f01040218c3698cf003c95b478f8cc2323c1e08c748cc3149c295906f2622198463383cd183919861e383c9184d13762928527265e291426e8a5c8c3b19848c8940908ae18743c792ee962f17ec2958b16a27713fc89d51b98e3e46e2a3fc86f0fa221ac4059670a8131984a0443f585da0fd4a3f82cf0e0659e2b5dc489092226e2ac0c6112b015ae62e385cd0ab55ade1799506ad6b00ac59b46458c9a19142ad56b3ad66122c246895aad67255c2498ae4ad63040c1538128ad5f28642738b4aa44b028491247e58bce1f92a6fc36f1a1138d672e8ff91c690116097813100894d663bb818aa4db089ca6f91c6a0af1ce48b14b5980aa4d620c7c4e7031d1aee051905682ef05dc35d926d08360c220d0cb5903415ab694983b50b5e1baab55c50d09515aa606c801cad4f0774a5d537d815e4df288dc62527ae43123abc1dd22350d5e3ab8356ad4b1abc37343f389c617941f9562b8e3a16ec90755f183ae57c2b03c7110e0e1a62a68c5bf2842534430447e589de58aa01dc03b24f501163f28044aa331604a8c47ef8fde4bba92ac4790cba1354203925510a1005600a9606aacf0054ab346b7802a1ada0b8c01502e10d2600a8348a0d700548355205802a48128bec01522f954be00a952eaa6f0054a9b553d802a54f28d2c0152349558600a9560a9ff0054a7f52e3802a4b8a9b2c01526c949a600a9268a48f005492350b3802a42ca5acc01516b1441e00a9106a1cb0054872422b802a08aa845c015211506a600a81a8a0bf005482f5017802a405a2eec0150bb9007600a801c8ab700542ad46838dfa1a0a9cdc48d27352d0e5a1827aad470f6497e481789fa205a368c63f09d61b42b50c0f70c2a1edab4ed69d07d55a7e33384a125e554b62548392963f075c58f415b8926056aa0cc31f283149c618a9270886b10dc21a54ab8cbe52aa09cc73302711b0e0ed86c28fd70efc3f5473f842e1cfa316c4a12a590cee316833aab7b04d4ade5101802a4402401c4911005530618b94c0963f1c7c58f415b85ce056aa0cc0a7283153eea7d958ea2b7074c8ad54618e465182379c2e90de50a6e173829aa7971c6c9e552578e46495aa84c43f2a1121de0e98876a9730b84a5c569d87de14141db569b81a23a1a8e8c72523a1475639591d4a12b075c84742018bce1c941009094ad33089c75e55ef8e3a57bab4bc315044e3b12af7d5ef241d48060f09200ad2b164c30551ab83ba01948d5569389164fe2b48c5bd1fb51f4e1cc87d2ad1f02846cd568d822a0b36032815685970b3416587052cf15a2e38e85bd0d9d5a260ec806502a106163b5876f0eee1d7c0c252718e3a49c2b24c5f504bd1b5e0ed848d0a6d1b5636b86f10da9))))) (q (q (q (ReplayFast.packedGroup 6 0x39be10d8e6ead9708f467e4c7d843631f25f7c1f503e615245f752f5a5ea4a0ab64c5490aa61942b63c3b709820fbab62cfa71f060ddc7eb446588ca12a2990c49926415b0e0ff8b64ad8316c41194d75847a35d26bbd6c1048208f46bb56c19b363af611f8ebcad7f3adc6c6823f1e495af62d88528ad6b08c492088868e7733ecaae873a9af7090411e8d7aad5f0da41b5880d8a922032b53ce831a0a086c7b356a39d723cbc11f8d909a3b32ac68e8241192559f6549895d05ce2bb223ec16d08f9593e39486e6ac4b076445b56238b4e3a1ab10c2e905c22302722c66d059d35466a88e44ac3723440338abc88cf119c2945613812e08daaf4c7210d155766391871b180d56ce0a48e4e988716f462155819f9a34b41c08f82aabf3c3433e8f84aa9b54dc34b54d98e52536429455479c1a3c9c2238f0caa77303c2ea506b815241aaa8dc757017554662e885c90cd9490600b9240805300a41b854d9982e0dbc3359106a99718a486054a187523a1a85cc1db2171522623084a89baf374c33e8dd6984f1ccc613547d80520dba9f0c053041931a663488e49b7b19b42944caba7c232ac1c18dbca8f702bc73450cd83e607d400790cca8731984109543583ae075446654038a5219843368212a7c336a46da837d19514eee1628528a72f110c61853939862111c86f5357822200729a8c5a50d6a156a99ed1e90cde156a99dc4af2aba129a99ac3610b154cbe96b8c0310b149ae0ee96a70df249aa991c03527014c462f885cb191d4c3e00a9606a56f154495b530d9fb619f47eb4e619cc233340a68d3aa61712149cb4d519aa232840a68cb088271adc2094dcf8862111c6e753098c52359638790c09ab735546b2842f1ab539166a88ca48cf7364433d8d949ac752847224d579aaa358c1de8d56a477170491d5307a4624c52981cc1706d919b6338866d0ab5133e35b8171099d4bfe2309102a5e308dc2aa82848b5f16bc29452b78aaa19d2957c54b241149d62d4855aa483006c09f4fafa4ce12a27b8d3530a964112704c14f1c113da60d6944e9e0f3c1c7b88f690cfe3d727b8c67d0d023d8276bced71dbd34767d78f711a2a0ddc68e523d8bb61aac2ad52378e5e19147a0d5370d313cde05380a51161324e7a08c931e6d47ee9ff8d8ca3ef374ca3d8db0a3cf047c9344f079e163c1c33d8f04801719f42b0800aa37f303c5fb85daa36b0e442318394a34f1bbc8285003a0061c2ca63519d811e526c118516d811a02d289ecd99088e369a843c1c70382067ca9e9086a23b15bc99650cd8a92084a864c5872c9d426664785d49cc3053c0a48e609c1305247114cef99de3824782508b8c560b24607855aa0db0234a1c504999c605246fb50038c963d2639386e69cd3084c9029017039d396e0e38e3b8382068a67dc70b0e061a6264dc19b032a073a64cc56b2cf9324e7a4838319f5323ea9b852a99131b7c3114c858c46156a640c56325e131f6020857b255d31e63ab80b698ef198410a4c7581de03a40e74c6f903a2064405881108a2114c37c81b10969319663288930236223a632c117023222b2631c1c703960442630c6b71899316eb10827a98b302640e74c578032107a264c6b709913156083813e8d971b2c3648fda98a318ac1404c4d8b5e0eda625c4f309b228d20b9c17302de0072624c09907690dd61ba91e6988f49a40794c458bce532a3f3c1db00d61f9a1fac72303ba01a4b0d427384e60fd2621c1610e3a0c7c2738c3fa41e45b4892452789f2149a61dc63909f21b52360c71b0df21b043424c39a202097a61bc2530b65014e029804f039d01be0e3906d200217cc2004023808608741be8149004601ba61ac0f1039d30ce17f81ce986330c46198e5b088238c2619c429085638ea618d47d1cd130b6249919c9857025c0e74c278cd2500a611c6a5062e447260ec0c70bca47da60dc1e11d452d669dd8bad0b822f1a34ec66709421a72014c02916b12cde0148b36983300a4b5a4c17805254620d0c0290341305601495808fb300a43ec4c1380525532607c0292c2530360149624980700a4af44bf78052588a5ccc02927c12d760148b5c910f00a44434b95805257624d4c0292b6520de01494d8906b00a4aa3475780525222314c0290c51188e01486228e7700a4a8d47178052557a34fc0290d3d18ae014862a867300a419c4713805248da387c02924811c2601491fa8dd700a484c466180524322295c0292115048e014812280c300a4030452980521c5a0e7c029039d149e38d94348a4b045c24994e089bb00a4314939288fb2ad45598a7315722a948d38ab685df00a45ac836c839b00a436c86df0b9243242ad4085a47a31d2014c029039a021463e41cd805210c499e4085a6164c1c6498447186100a66308029010a324c64082ef039a31f2014cc61264600a2177c085084a324a0e6c029260e305c618843f1901072601580ed209202da0e1d1b51f49021e0638756810b3134630408388ea12344d44029aa764cec041808517ee0214014933d19124cec0e681c303920aac6378c3b033e307462882ef181d021601484dd190a20dc6304029a67a00a401a8c35067e4cec2948527208a153420b8447186500a699e802908623054985870e80534cf4014832f0106322461b8085184e11f42188c77172a0efc04381ef01ee) (ReplayFast.packedGroup 6 0x9ec9958a8f2a2634e424a80670bce5d4c45f4b0f92ee4edc995913f1a32134c58796d31a360994b88895b12ae2244391925f103e1d7cba6967d2c8e24a418c80a1193a06ccb294d1b92ee2c3c23593b7265644fc68d895b12b216447f68297268e397a68dc977227e4edc9958b0f2da611ac17397112dea350c0f981f504c2346c00785492b7e0dba9dbc977276e316c78f827b08d6165c62d8d392c2a55429dbd13f12ee4edcb2e8f1ea76f25dc9254d63917e098c033901314d92c3e4bb9504935f199cad842d7961e4edc16b82e3131125de89f869a88d7358ca3b89af05ca25da234d007201a11a42358587277d346689f8d18ae9f0c6cba792c4aeab16f4303575384c229b2ba7c6fb2d15553eadf820d21ba083c09d954eacbb5974ba757518bce5322ba7d47705ca5b4c4d78069114d5d3631d8fceae230b9cb0d56d39a7a0a5c9a38cc6acbb51dc13282e5135e278c2ca8d392c2b085c1308bef1d49358e6b18abca76f253416c8a96a6f7033c8864b0f961e25dc16e8a829a3334646a190a703ea15bc1f74d19a14e3462873c10b05053f9ea668f6b017134de9db937a9a33350c0f981f5007215bc34d81a70dda492c78f8fe728ee439c68c9705043a34da7f3d67d2c2a5b4c7f3521d996233fc11d8ce89ff351dc1729710976f2edc7864e35a5c60fea244c4890dd5297eb4284eb14bd10e67fc8e350872487271acff92cba38d2b8bd0bb07fd310e2038c42897f0fbc1f584bf18993ed62aa97169b7f0c54890402b805640f461c43c39f6a36fc1e149538926254aba5c11b023224d2ba4d5f50c25325664a8bd308f626e2ba3c43d08463882ba2c6df0db236f2a51c5fb29455d0e96f83fe9b7f0f246df4247814e091a2f9c3fd2b1e17cc93c561982e2134253fc16d2c311f960ed87e492e709ec4b9827b14fe0b844a35741ab8a12a2b9fc51924cd5cf6085801cae77401c1c59250ae730b745c250dfa66a417a7c7c3e708025862618d0df186211147c74e2dab9e253a4b9c2e912e5358e54182e71299355e6ab8d63078a0f2c71657378ad6303c36c85d4ae2716ac1d7410b8216041c0e7551384f6544c5418593164d544e2cb9512ab835704b8957358b560ed2b88c2d713255bd6a3b82d915414eae39386989a334eac68c97108b5f1cb4b7a45ab8b5616bab99c4b908310f0e6d683c31ee95cae7c0972b1f6d1c5e38b943892e70b7c4b957318cd2303a7d1cfa30b6534669d58d1908863fcab97c7271e815cb67a88dc702fa392ab95c3bf1b9137466e8817d1cb95ca67bf8e4b088e3f52b93d33d09515c967448d6d077e3a620d6c1ad17ed5c8e28381a6ae43277c16e8b8098472afc5528ab9184627c27d1d2310ddd2fe65fc8fa313b92fe623d8bf8ae3f3e4c72f84471fd95c7627684eb14791a5e38587030d2d5c6e2d983eaae3310a47ef554d8e4e55328ddc5e723755c5e2a685d49237246c533859713f95c569718400ae272acc5d7859317595c467cf84451f3153060e9811709f25302b87ca470b26292235ec6bd0cc1433e00990ceae1b164c489452583a614920e6c5d1039951fe26f947e8da31c7c368539b83b64e6aa0dc71b283540ee0e9903aa623171498847e7892e1f9a7b4c2651ed130862788c20ac57138cb15534f80724d3a13cc6b504f1576639095d890f3075c43c513b8e5644ea8c7c1d5231d3dde1998f76a8bf074ca2f422185be0882a0dc2e1283549663909258a07704c481d512f8e4244bab02d4772c09464e188919280bf086c02f570b87fe4372b63c4f514c9469e1dc91a6a0e341c47e653979eae3cec2238e1e89135b1c1f540838912020a167d017059d3ed67da8dc7077e3dfa7c7c42d272e3e3ab84c551002e084213cc279060d57863978698a72709dc18250e7927a2784873897ea23f1bb4b52851288db17742364d2389de447a65bd6a502f132b66918cad077a32da691c3cb077e348a87cc65d2bc1437e86f939321f230c2b82c4e92e095c1e2ee845b00b11c3e3878c02ae0b13ac2768a4aa23f1c7c88f9432ae071c7ca578534ae0334a47bf83831fa147a62e58729220e417c8f4533da67a14a258fc317163d55fe01c957e901b083c406820caa9b54dcaa686d90a515bfe007805320da1bb2b7ec05304215bee05480af003941ae09d906aadf31c4c11b56f78d62593ab7ac6af0a5154bea979002985b074c61656f3823e048400e4e81a0d244a2681c1df016203ca66accd51a06085c7404cd5843a086466a56f1982a303c2b586d90bb554bea978665298d5bbe2f585ed0c8a581a932d36324c95bb6a0690dd24a151f660b947ca4cb43749328368a6bf184c823935eadd712fc28856e984363202b73c1e701e55b960d281a7005a4812267c36106c6133ab71d215095102760e2809d202d5b86ab28370ada713bcb6956df88362162b6ec5cb0b8a1844a9b8f410db23052328c56b0ca13c1611d8f029d733c146c8823b1d715b562b596d4adb7006c97051218e3e4482014d171210600a2b6cc4ed09d62802b6bc4ed09d227cab6ac6230ca15b4e27d89faad872accb618b008b1719bc2c553358cde4cd25dbcbb71e415b4628a951cad9f3f5c1c18f829897539c11e940e977b2ef462584ed1479297e26a8a5ead9b15cc32281f4a5d71c149755031801e005c81881f6a5bb15242a892dd03ed)) (q (ReplayFast.packedGroup 6 0x429c9a695870a9a4ac41584e5f825e517a719c1d5114538260ee81d7111d37ee18f831513dd37de1898ba299ff0c7c18a8a2e92e733fc7fc89729a4717043528d2298c3318499e4ded94fa2ac44698ad32c6e2b9a6e9c473045d3706a6e848d091626f26c8c531203235426b7c9f5234627a26a8d6532422031453a4d398c52105a67fd25f12e533ce35b851499d309ec245849312fd33668068209027a5b8480b4cc7878a3c72658c8c5014227c25d9c2df1315262655d85bd157d123e248848f12b525dea348abc8c9b55544c4428182160a0230cc3e5017108be84d8082827337dc6a9823f1c510406117825e8107350c080864d12ee020c34d96092156587c32594f5265a0014152800f1cc204e41094083810625dc30c8231176635e230cc1010cee193404189770d36192c30c8bb31b823f325d9c10112ee587c822461999b233cc7968f2f1cee3c442bd8d37077244e2080cd4312ee18641188bb3010604048fb9499243a31c411d83831d9d04064bb861904622ecc0808083243a001401c8eb918e208746588395129932c675c8d51243931c66e98f5d04763b9a30cc083292a18624c4d23306d24d8c2c282d08c331864041864d02022ecc6c88cd9000a00e4a8381e5065a0e543828b6913120b440e2937c8c331934133824b010604045d98d9119b200142b7801f007233a4b2390c303821cfca4a86188e7f4b9ca23825e8c330ee439f8c710c32331c67f817d072a27c230cccb100824cfc77487931c6618649214cb1a1d637b40a4892898e334e47ae8e5f029231c239fccb11ba636c46b785630e7d33a60808005007215bc3268267010633645d9932d0baa4874b2480db210e33a46a8cd511c12052411d8dfa9e57029c05288aa9b2333646798f2d1b2239dc78880410ac60e0c774824b04ce0374a83938f07721762774d33f1e561e4c05293829c8b591c6ead50701712ece8898101810625dc080912701063f340418d43020225dc5d9912101ba45646e0d4ad1af23d7cb2b8dd51c8a3ba412583830e7e16cc6e0515999e63cb479794411e2239dc02094ad2bb944864bb808302021934133824b2242449e1188d78a243020c6a18fcd1ebf3d7c6ea8e4507063ba27afd4ad1baa595c722805f267e1e4c3ee8ee90b7e2052774cdb104823cf2722ccb1048233fa39fc73f102937566e982411eb933a64ad8957112224a44a89417014258fa5d9ccd904624564b51821d1ebe2eca66cccd929ed040697c810101064d346a1949529622af2080c083208a3c7c2a4897719b204046748bb29a4f01542ee8c5499d3349c10e8ce9047a33fa693cee7047a3d7266ccee91baa33624c4cabb129a2ae455e8abf224227c2332c5fb224d19366a1864d25e619a4332898904c6083a4c4c64d0d36020c8468d268c9b020c4bb8d43131219341188d790c2215bc002800f0072098caa78211041a154491396791c89489e15296de9ebf374c11f8ee68c9b350c041864d000a00e4693d4951a4d3ba610c82171a71349e1ca8d271e3e3754a48894c9bab087410b8ea49ae3098c916464d9312020c4bb92f91af217fc6a18dd50c9a47dc7e6824129311936132873704c641f494182730c9a2da66b8894c8c9b085432682dd05d22da26eaccf31e5a3c441c194411ba93afe1708a989bab33cc73b8f2d1b223c4410d95f8931341142a4898904ca1cdc131907d262608425d9cfeb043a34ea4c4d2f901063c7c6ea934d2226027c6a194ef2c9e2624625958093134bac132873720fa0cb482381bf1766262416882e105d22a5a6eac03504ca20040404d799af23754774823b1ebd3756120823f1d7d35e66bc8dd5047a367a8accd3b196208fc6744bb397662f245e08909244e28ea893c0db04bd35c654b82e1157919363268df499474a0ca7795ae842b0854626cca3043a085c6b8447785ba2dd2041c08308ed262644c89331356269c91389b08463094c893827304665c24118464d85be262221cc957112224a44ae964312a10eae0488c4c8107020c4bb872f0d36192c3268d4303ee423400992f32156199ca9b87d72a620cb40de84390a3614541d584d0a2ab430c0de90bea24f094c8ac50e98a52305c33a4125801e0492730c733299a0cb4b1d8266935f48c4133414d8b521ccc19697312cc22e52041c14d1a860e5492589af010533de4dd85bd137d08566ca8ca50436359a080d0e904a609cc818821481ff50ec9a4810101fe31d48aa4cef935a16f44d844779a8611da670c1df01e52ff6a838266850b042c1424bf9811e02ea4e6c06503b2449a0a6cd43029a11de1ca924a829f0b7c4c7414d829a4be44d58477135e27320a6c9770d36192c0a689af17f1053634d8977029a42345fe414d8d36192cb0f932d222642346a88ce1029e053465d823b197d33866778ce097fb398467b4bf997f216f423d8bfcaa0b5c2c88154879c2a418494a418f8b7a1c740c74cef847633ba9dbc26321b919ee33d8d9692ef4be44bb4f0784823c1a97ccd43072944862de81db0e4613cc43b831f25f2448440f867d0df64e1292fd25f12b60b6c4a4525f85ce5bd26b1d60f04f5346e41d88432e9d346612f8266993b095ca434b7796ee181a587d2e32d3525de68c84d312ee4edc9958b0f04f62a3454189470e46076c299881f0ebe32741328d62993b251c54681db1506) (ReplayFast.packedGroup 6 0x3c4639584ff2b21097612e910c9893312478895c6a36f549c254511789ae276a69ad351061534ceaaf8f808d1b34d4699428b85161a32881c10b04f9232e03291b6919322ac46588c111a2224446484070cbe40ea4a9c95315ae11ec4ad495388f2254a83cc593270d3006a468c00a0ef128c88b4fe983aa028c83c4fdda0ee440c12f4e77838239da702c3ff21ba381261ec4870cba04c461e84569c7738ecb414e5d9cba3fa42198fdca5fb0784b7252f9a5ee0ed2975c0d508014b8600e80d529411e360e0878ca4cb503493252dd9c5e39341c18cc2a56338640a58cf898032f8c2728c00a4bf11fc5a24e3b8302060c6ac4d319a7a10bc698406f880201bc71d5259824217740c95243aa7a448291bc6fb1d5931a64718c691125489e0f083489deb0a3c70f8f5705223bd2912caed15ca13cc4ff4fe59fca4cf290ec47f093225a28fbc7230d0d119e31484669e5706b43718f2aa2b3064c0924e0587fa0fec06c944c851f0a3470282991dfd0a36146828f1ca1449e2409198a243071c0e0819e870b02549704381a92a0e041bf83851a190e067c083811a5520b62f3882ca20f0fdc1c85105abb21c7c3928c0a81ab0354b5450f79fb23e141c18d2ea1d71c14b344f379e6e22aa86fd10525f942c61b2858aa157105c86096db27d1428e2f385e514e9066619d8e7728fa12f441b41938332064c0e74467a1a612ec2338fe09a433edc1c18d20a10f3e047e1842f1fb141d680690751b790cd619783351ef5413e82f86e885a7405c169504988b634e27f9c6af2c5d3f9638690de8d7b1af41084fe38946127c1b54fe18c52431a4bbcfe51fc1108e54b8abf13e225dc4a644218842108a7f0cf8b08563e7a773cff31f3210bc7f04d359a6a343c2158d16884310847f184411dcd3f8e21097191f2d3e6e26a84eb16a110d63828f2a884758e421a8f9b08463f8a7fcc5930c0d3e1e2c9904e9ee73f047ea842f1efd3d8e0ed87fc9ebf299426f8a5c9ebb164c92c4c138d62304a7a6c42b1ef53cfe31892f710e9131608684c49e6f234c18b88c29e5b028c0704f2b8e161c4499e4c498b4e312278ed231201a199277cc665201a100a773c42b1f0d3b6e60b855a9d7f13547d24eb9832e31e272bd0a31a2a0f346544dcf86260c7c5c74d1fa6aa43dc72b842f1c6d109e68f950b1ee60df47cf43018b620c042138b9499b7086410e8cda9b73004c00d931b03ed134635b84d09b5f5454ae8827a9ab7356c6e78daf1b7139de0e3947c9cc313e44fd4e2ba8fe54fa6e9c90f0142291233fc67f0d02377a6cec1dd24491e56b82962917c50a5e3ca93610ab50a2e6ce8297051638026cece2b05123be2615cecb1db63b8a049c093185535c600993949adf3cdc8584c2388c243a2397cac71d7e253a2f5d1f70bd632d41bf8ca88bd70e041c28db48107426c04145119f8a10c4727423388ba3032041c08322f2020c119872f227e50c221cc35d06ca129a1e1c71f295e59d20a6d5a30a21020e11996ef0e5e39dc0418cfb000a15bc61480131e82053415840839cee08cc04182632dde1cbc2b587d90d1e1694b7892370786398411982652dde15ac04187d90b4a48dc73186352a62098ca978dd30872129c1b29113054a4b74b2f8c230bd6539c11d940e887308cc13296ef0ad6020c3ec85a5246e398c1a886a10c6a54c4131952f1ba65a7c1ae84391ae2444c00282a518524b74009965f0fae367475c8ceb1bf635bc0508a009b3b41244f480a11b39398696e8e6087870ee42ff911307853af679589f30142231a73bc2331ce35bbcabb4e61a08a39c26b8c8d3119a22ac18f91c898ab3cec7a683bd1ea92ede1e58d128fdf1fbc9924aa7ad7a482254ad2dd06d91ace04a83b48d3f2abc4a582e115290f0ea7c8e76846708cc257808284672edc1ca8c550d3e08cc2b783b907221844307907d2226001461480111dce1acc2e291071e3a0d741d983c28d670ee42ed83b90b4e146c1e1469f8d3e45e4119409d8396027234fcbb7046615bc00280111ae2183c3088c291d7a0e44196907d038239c435985c50b9e3cb434f8f1d13e62a9cb4146b384ca1acc2ed96231cc11ace35983949e5f27fc17089ec9ce3313466a823b19a3334410e82171ce135be90887590ebe1fec40f8d6f234621e453e4ceb93ea0c7c569469f8d3e33ac13c85850ce93cb61b091e89e2302540e746b38952171c1c8835b06c24cf4b6886b32d712ede75e82331e220ee4ae18bb70b4e3c761ca86110c1e3c742e586dd2e4d3c76400851a9e233af41b985ff1ced3b9e3158623056127be64486d9182e441a4f4c9e9044e27ba75ed11304653ae64fd831f15cd315662a89729cef53f47918f0d1cea57e46c64e619582231c56189f32c862b22716d5cf1c5a25e417289bc9b33366475d823f1e8537fe7b18d991e860f3479f4ded80ca3206391933298ab48cc2544c3398aa30ca119d2eb1bda098c39b832d20fa06f40df82d1046632044b996be99470a3c14c8dfe990353bc18590470c2653fc13296bf1b9617ac1208ebc8bd731346408d9a84671cdc30985eb065a06f483e8263072253bc1ca85b3046640c45a392f519460fac96a97492afe146c22d8c309bdb1cdc1178e61095132066fd8dec8a8b0d0c2a28c809cc348cc1328263065a41f40de80ff29de184ca25830b208a))) (q (q (ReplayFast.packedGroup 6 0x3eaa088c1c7022137462fb91e8841f0b1410740a383aa028c0c34a95a0622a521e6d6a719e608fc1e68ec28eab4374932406d80da1d5496846338e0a18ca6cfc265235e4764a7a83708327077c0d2811f0242064a6aecd9f1aba37426cfce231b3e05fc7ad5197a18a568c28b51038dfa4c7a609c7270f9e304c7a446b58bae169c58745558026465a140d103050205ac35a855506150d8e2548363095d4bc60478af2a5db02c491d52b7a9ea4cb469a526986c649a291dc1df2d010dc61b6849d06e102f62c080bc827f015409f4fe5857e3f940e74bd597aa2fa42de8be499ef099491d826519ed4a9e1c883950952497c1b19356a4d31774a4e525f895252942574d6588be3592922c17d1b6d3a962bc857f1d49315e62b83708b374e642cd414da45605320c9d2690325343e37c86849a17305c1b74425884a343a656ccad1a1539f67a98e7d043633f28ced48d13fd45ce87195e8995718f4ae847b1813232ac3d8491b923627c451d8593147144362c88688a1d35c5c78e50dfab8a40ba2aad353233a155414050ab8db21b7c87450898dc21b6c3d84f4580ae0072789cf251de734b410e8fd69c233c4c7948e109d5715bc9734d3f9cf63d14779800b1e01336e2b785d69957131c1da421799b634fc10b8eaa97bb15245ee4c939956324a83ac00f28710bfe04b810b05fe4bc2655d3c3047632aa65bd2d5196d3fc612d93ba9fcb025c17f92ed21cd3ebe21a84709de33bc471c406380c63f92778c2991f4139be92f827a9b9f373c51e8315144d2f0655c8faf178137668b9825f0cca3bc21e6ce6f19c50f261e48db51bba0f1c6ec43c9879a3e741e48ff0879b0f341e58f989fd71c2c38197369fcb09e42ad4faf8b2e164c5df4eb9a1921cfa123c5c1048d38ce0b49001256e5cd2088c1cb022203526fbc1d31c65372e7a28ef30522386267fccff1bee29aa06fc1b501bd35de6bb8dca9d4f22a418f888e9b4755147048a449aeb35d46db4d9183ba3642679ccf31b4534ee69d8ea704363faa685cd151a160f146544c798172066c63c4e35a156437a715c35b1c6935a605c80331d710d868bc82f3260235a471586df0db21b941b083950ad60e4413392671f5e0bd49b486550952155483a940c9f5f1b6436f8c170ad6191c176855b21664412715c361257635a68a683618c1e18441b0856b1ad217142e786e50db227bc99e8faf206535a61b086112da90d869a893010722183c1b085cf0b961714394826321ba3f946b496ab017135a61b087290c1e17142e582630b9e40a41c890dd1fca0e4486e84a91e2214348248f89221933ce653821b1ad131860b381a286c34c041b049f98cba38aa1b0c36122f123262038ade8b9b35c4a1d4361a54e17342e3839105da0e5416a800522260a74844800f00224d94131922d06c2232492296e286c31cdc1ca839107d2499c254836106b63182464c391072a173400793650026171c80687370b6a232424e836119e64cf2464c4730952532c27e88c91f1228044fb89ff13f218e432e871b1c55232646480a11ab523264648f89998a3e2468f4dbf8d4a36fa9b2d36508b657d2953c2ed0e6e0e541c892b30c1e44148f6c56f0bb544162d28c23181d3c3e5a4848116ad115622a8153022e2902773c42d1e1d3986b6c8e6115cd26a68f68ee717d1005600a953713512a4638d86cc810b2a440428a4514ca138c52e4ee7a3da29ac2788c0896673b9c5ab84f516653b9e27484eb167125de4bb8ee6a1731c8438e8a6aa1630f64268851498c7097c6318c389f370e4486e808298434a9cad586930d1e303a5a5cf9b16ae137c5a547cb8e3a1f2a600c2e721712a466108c0081b3036454845f78bee42c2080c52d2209034e069810084bb16b412e532f8e0a4cba30ec1330c3951ee0ef947aa95b003cb8343218a460c821abc33106ad463e192918ea94315bcb67549581225ab2985c2912d413d7e16a930a94bf297c7af514d9a864c048a68394a91b2b7c26d8ae4a8bf0d7c970514da1164534a05914d093a45e4a7a8fb52b421ce433a944d8ade54ea1afc35f25d545362b7944d28be453484594950e5a43ac83986e90b5e417c88982671a865232a4ad44d0ade422c2ea85a72226350c1f45491866e347c10c8deaa89b422c1f283df260215bca2685c90e5a1b74254933d04ce30a412b92450721513684583e507be4534980911d29ea0014614800f07220dc4922c45b289945368459245229a15bc1f283dd2b0e517cafd514d8ade422c8a6945f2922169c2ea872d0dd2417c1ae89aea9230fa41c483faa29b422c1ec914ca91b0fa4a8e90bb0022006cab88c390b120e42166c2e905993cbe7978928a8bf53b4a275245a22615bc0f0908b185207dc6a181a718364914008850f0a0a4cdc7da9459883a51369cb8d5b047630aaa25d205034951061ad8390a86302846d0c31f1b4138ee71d972ca72b40bc25453878a16069a845cc2921154e0e5728a9d05c2255a9b1c5a928b24702845d08b26c3350c9a8d3010729422e8459179254a1e3c2ec856f1a864c04a23905f07221cb417693510dd10c061808528a6ab5d0c33253518dc61b746118bf6a64b1774254508ba2f20ac42b7800500264b9ca2392a50bb21cb48aa90c3172a07048458266a63743b42d49458a21b3af46ad508ba1161cfa704c1db1c11) (ReplayFast.packedGroup 6 0x3c4075807500ee0994106896d127e267c4c88227238e49b41d487cd138a1e8c04e82471375083638d82df04c216f42c9820d12c624c42f38605107e20ec61d420d990e16f413082d502822584495820d12d62c7c23995bf2439083638d908508e6127431c8c3b12d221ac32e93cc83130b94132895f130225d42c98c8702810516091826101e201d403b895b12ba09944ac89450bce0b5484d832d12ae1c0c383851d0282252c0b9830b044a16ccb4d895123c641a441e92c4828316f439085e7062a1a9443286792265048e13082d501e2048c17482e102820514861887b04c20b54132909b041a2ab45388ab103122aaa106c2d5213609941398aa314de2a7c54e81898b7a46ea0a2c2610246050416a95070289050623990850281051602d807700ea03ac07880ed02460ba40a2820d062a0622106c2d504ca280490281cf2136512c1a4812d15ce134c08987b28313051409182e90d4a1c6c31c91c90311081610281bb8a02499a0c4c26105aa03b4078807500ee099484d89fb15c629dca2584d31889051609182e904c20b54132817b02be541c0399337062643cc7308ae314ee3114573414185d20b542398bfb093256fc9c1412390f6048c50582d504ca541c0a08ae903762bb20a0c2d52a0e282c091815f05ee074c076826101e203ac03a807704ca0b740a0820d170a2c341d48313044e179c0c48c092be22fa404e8bf323c61eac410945d028a4f8a0c4c1d300b642149338473093a134c08b8bff031204c48bd420d84ca01dc03a80eb01e203b416a82611416048ca8382dd028206ee38e83170b7a49020a0c2f71616302c5c18313238e089c1d487cd0f461ea412391e317ca02745f8412384ca048cb028ae905ba28ba091ca0b02f60b5407880eb00ea01dc0a0827b12e651dc0918aaf02e6073c096813d0376430cb3e41bb822a0c6407682650d7e16f40dd8ac70bb24eb20ddc11503a6016c4a981530ed619643bb881d10f22b9440b912315bd050650581d302f6098416a950702820b7453d8aed0b7a179c84d8ae5244a3ab20a0c2d52a0e282c1308075174605041068aa10b7a0c7c9808f6704323a0a0a0c2d52a0e2e8c505817b01da01d403b826504e633fc2de814111d22e420a0c0eb01e20b54130950704e60ea45d180ed0b7a05ec67f871d15f2179c0e9809d1726050440b8b8109e63ab20a0c1d3172e4574a4784e7241e50ac43781410375027611c809c8753006cade81352196491c38286bc813b007497083a9013a5722505c0ed05aa03c4075805b04ca282c97e947705ba2894517cb9f04e62e0a512c2611416016c07580f101da0b5497e947705ba2be4a838ba300ea01dc2de85e7145e2894a25909b09a63f2c5c04a2f84c2282c02d80eb01e203b416a92fd28ee0b7457c85e72a0e2e8c03a807704e628bca25909b09a62e745c04af995fe09cc57c4ba3974609cc5c24b9d8b7a3f2a5c0cb8104e62e7297ec265155e27fcb2391dd18361c4c84d84d3022604b457296b30f65282e076826105aa01d41328a0b15d229ec4ff964715da1c7462284d325f9282e03a8077230e0b54a8382dd05ee098407682651416489c83e92fd0e32134ca6e957f05962be46228b82a9bb0b5416e8b85269f4d3c1654c458bce16f40dc4a0b85ee09945338a0b19fe589c85c82270d4a16f43d3d1330432090c3d38c44a30f09848c3854926b551760e9945c908b211486f52418d4a074c0af84f92b09219635287210c5e20f443286050cfa1b3a069c55b2166034a830c265014a22fa049d2410125083e38587050cc2083a160c705058231421ccc399228a41848974c998dca326495992a90b464a7491ec56b247a1f62929d25306e952c61ea9182a47b169491e54af853a429a15ec29d057a4332a52c3e118d952762b683d50bad523633493aaa2bf350c041514b88b65412761c0111d8648b2720c20d05da452a61ac0eb1869385eb9a801b180506a629487d9169e06a2651cca31c82385a06ac0d522bd512691d943b83be01dc03a834880df01bc82e54398e0a59529a9d24b0fd1321603388c697bb2f742b98c849bb33764201506b9872099a802d06b2009407638f84ef20391e369a9878ca80307140f09029033e4f160768c18a78717c4a2753bb927608ba9bbc4bb0e1d494e9bb8380a373164ca9241b78e3e46e40db9252a287207c0da9142a73304bc16c939a836f06d40d881b724414dd69549046a6d316546955365893e42123c6c49d06b654443c68400a6af34bc2238cc286a7031c75a83530eb144de3929137225d4d4e1ad87070e2212749e253518d520c82875d0eb0b5d4c7e98f89faa66f4cdc3929400a66f2b8c3908ae48edb12640ed876d02a94cbe494831312954c7e1898aaaa5cf067407f4c4783ca311a968c1e508c200a2426c6e7097e447a41cc6af2a391ece0ed81530cb2207429996750e4a2baa3d7c2e324990f067c18f7507823dfa2e1c3c72c89151e2b287b30e821ebc41c8547109a170c320c58d0c81499680c80e0a3eb01fc1174c4987f610040e58c48a3d318e4a2493f8883f18a499e841ea3b30a449ba4fab84a608c45a34f5b88c604fa761c263000a00440099179053a0aac6a193310ade098499b932d218a06f435892e72b460d8490f825706524cbc2944ea58a1e069a74bd4b923ea4f3a711cea51d2e)) (q (ReplayFast.packedGroup 6 0x405c63a4b818e425a5258fcb471aed2c363788d0e96173edc1de95e71f01141e2838630960f066c6b28c9a96030ee467b4aff802e52b257cc563255529de06d8dd894e301d41ca4a6f8aea52824c3c4eb130d0b0638882c0835f31049dd404f809e06ba517c04b1c8105be0b79392944b075c6fb461d8c3a49722afc1c71f1d15162af8544846708cca654511879614421afc00f06bd282e171968c93df525c69844138aa6104a4cdc3151a45264e39489ee8be7071c2f9498f8ad65d12404c4b51012496a4c3c1db091a59d24bac4af23e925ce8a1923885a70b4c17a49718e421c745e4496f9d8600124b1c9630b5225a603a82612751258e2d4910f12c60794079496384c248ba4b0d5332879252e22d8c56928b10d4a9b84ac9263033c67047ab80ea01f2387cc890c4e095c9b146138db200521a5c727002a5cba107c22100fe083c55985d904422514309834b0e1e14345188d6f19e60c4c8bc829d1d5624c2387c221041e25142ec861306962eb42da8c2904ce3aac4a586650bca2e92309c72d20fa35bc4b4434b841e176439692a50ade45e4002905f05da41d2107c7ab03d2426c131860f0696083c2b7861286970d2c3d5909b044201fc55982630e1e28c46b78cf3063e0c4c8bc829d17624c6c5c3470f86961eac84d9085044201fc559860f24ce32640f4873722a6460c99891210e1e3e221a5c7ab210a088403f8ab30c1e499c64c826303d21cdc1a580b9257206740ca850d22a64aa460196fd1f111eae889822104c62c044b08ba512022eac0ee896312de478c3d587612a86404a4b7c227170e30a460d49639202031c5188d6f1b3a366cb198bb106260c641128b87164643b414e915492c317bc5d582211202098c58080c512c22ec46ce8a31222615bc61485db2242588a4b0c22112c2258c6b7930112d3550c65749638b9617142f7873703c22d841318c4921ba37444b18c151b7a51f473b95371c663a1a4b1c70b0dba3ffc0d287b11d0d25862f787370172319cab280b703c22d8401992931892564ca6c86dd1cb5252e5d689011756077475684d3034e38ec518422184ca17641308b011566541c39692a5134a2eb42b7917926020014614905f2d6e0bb40078c77175e57045b296c30e42088466e814b1be1251604f85d90e5a16d45d680b9120214340f08bab16c248348e89293174a0ffc5804931a1da2e1a39ac71d188917f62d185fc8913079403a935b2602313c9d38d430a961222309c7350c2646fc2a048e99cb60f948904815aa123972300c041004a159c9a08383043615ec3ea95f7271e4e3489c90230c020764a7092d286f30de497787df102921e6076807e882719ac20948658bba3eba422c0671e6d1d5e7ad8756907b0e0c69247cda0a608ba3d3c5cd214e0aa40c881970f4e306411747a7a14e0aa43d3880104cd1ece2a482108f4f429ca9890a7055206440cb80330f4e54f40e785dd0f511e9e04790a7032e0644a9e81cf05460aa43d3825f208a15249df902f2a621ea684d84a88f4f023c853811f055200cc12d86788d7b317427791168d6b067437646a78d4e257455182e115d91a9e353973913cd1a9e17482df132906a6382870b0e2206a233cd07d10021c1c83545578e0e520a0b1c6a704da058a29fc26519dd10860f393770a7d0ea69049613033d0b2e28792b884bb0fec12e83fc858f3e347d084331c7108d62b68394813b3c0c7a9867d1ead025e13286b480eb4c0403a40938a2a1274b2c4077a48a38e203ac0ed04c20b2c04e80ed10f60bcc176902928760a7404b84731a86098407880eb00ea01dc13283eb20a208d46bb8e3b2506024c0b9849d232d087e5838bcd16e607fc10f910b225108d652389f314925c3c5038a210e42088204bc09d0aae027443d90851a860e3c19480ed04c203c4075807500ee0994620902903ee0a74a1d854b058e35e42d98093250608d404b83eb27b6568c00d919718061082163c0ed04c20b1c165c5b31aed0b1e6a1809d01da21ec179908507d641446e04093ad6a024c0b98c332c010936b04954c848f169ca4e409d813a03b49808d8d1e4a0904781410b82160b1c62c801c841b3c946638d8c8313084c2a98284813b0b54a66809c828b13a48964123822e04644f5409d85aa03c4861812304c20b54078807500ee09940a2809d13c625bc4f385e7028226840b98189132607fc1968703061608941269069107a213a0c4c26513c609844b789e70282091c4d041418e3a16f418a86a5044e1e9a04ec145024603b413082d501e203ac03a807704ca0b9416f809d13ca26544c282730752007410689d312e2268c113859321360cb44f0870708fe05044e491e320d220f48974141847210041c58c70813b03c416a832d0e0e1c0c84d871b028a0b7c091826100ea01dc132809d12c2263c4c885e70a3a16f42c981410c0a261c41e8173061641a411285b323c65a6c4c6409d828a0b5407880eb00ea01dc04e831f062a0624817820d2e79062607882e5024603b4075807500ee06240b98273039e24b480b81291835062616a909b024603b4078807500ee09944cf8931133a266c2c98349230e11fc16584a92d6218e47f6409d828a048c076826105aa03c403a8077048e062404e8349230e4d3a123c27310f5083613082d501e256fc1c58844813b0b7c076826105aa) (q (ReplayFast.packedGroup 6 0x16fc9c741398b6a04e411e82411a9905c6713823d1bf905be67c823d19c902ae6668d49088e345202cc05104c20164076817280b302ac02c80cb205231046a18d0907025abc22d8f888157016413090dd1a8628bc684405980a2098415b82f304c201440b88d4305de3dc407682b705da203406581e51cfa016490f924b095e3b7411e8d3a80b3350c028817104c2310417780ab016241142a580cb056e0bb440680ed1cfa0cd41f3829d006a3dc407490291b9e4bdc0b7949b003a071402c96af0a2a421457f8f88866b0f6c1db86ed07590bbeb8d8d76856f429c58f417184ca05c45ac80510652098462086e725aa5b046bb805104ca05c45ac8c410dda0ca437394f104c24b54b608d43019603b485382f305da203473e823d1db23b7c76583bd2b8106b63758c4e82e301446a18c4120520ada065c05103ca09940d68335019605c482280350a92152c1778371156a2aec2d080bb20ba2acc0b685bf28da2ada2d0c1ad06e2032c0b890450a920db400c81e505de429c1798261295e1d540749291066a310402883291a0632dc2114371819606b40b8826125222a540288d43208a312c5378d2c82e306b40658261152a1f02065c1ad00a209840f28171019605ce62790311aed032e0658d7682e30cd40d68d43065209840f2826501d203b4a5790a7208a00d468482f305da15242a68eef14e62ad455d8abd152e25344068721025e0dc402c81cf02ba48140b8817313e22adc55281d306264d421b8cabd152e197c2918a730bd20c940e285dd293619d45528529044e1a8438091e2866b06b46a1805104c20794008801700364e9c0f981f7188e5bec14e85490156023404882ef293634244f88ab3154a0c4c62a41ad9a86079403a87ff214e0bb41c88395035a006c3ab41ad9a8601d43ff8395072241142a68549214e0bcc01a80e9013e079413080cb188240a4028832904ca06b437692d52d4a134c4a583350176487c2549337236a073c0ae8371272e4cbc98f811710d10dc64f48c2a866b1bb42869325193506b63ff8c411a8640a40288265035a02c469b82b79c9e3e0c11ac4471fb506b619480751a86099413087ff208a3bbc85382f30a9a0bb401a80bb17561a841ca847307220d44406854b0a920144620907f295e079406582d5046a148c4179267102e0dc424e938920921e0401f81ad066a1c742de90a319163b847dc8efd1d3e47e42d082b6905f098403a83291a8609943ff90451dde429c179854d05da00d45d58395101a52bc814882f095106b6132895914f22ba40d68ad4905f01d493491b5254e05c40b990a08fff079403a826101961f060288d7681973dc45a380f322e20a7406596008f0325745698a0114fa2a8c57083250192397a3a6c31f278108d6028826114ea08d43a68ad30f0247cc55482271dc11d3611a826114ea0c941328acf2146254402882d50b7a1c74646874d06360c545438aa905e60bb491a965b15a22a6c35082690f811d361328acf0b7a01447aa423584c229d41928265159e428c4a8902900a227d411a8ceb15a6314c2de871d1d8a38a4113811515522a1c97b82f305da2b2c5688a9b09ce1a8c32f882e846b098453a8951205201443a687811d8a38a4113811504691e061328acf03ca16fc3c0921f15811e065668265159e40a4028832903ca16fc2de8ac115a61e047528d43091231041f580f3012a21323c0c265159e16f456985bf15821c941308a7512a240a402880ed016227d43a687812d322aa23c0c09f25ee4b54a7590ed15964a2c31891472e8e4ac23a6c313063208d65548a8725aa0a8487642218362206c3bb921a835b468c3ff93e680a309943a694f5046a088481481ad2226258c2da826103ca350c24495bb22f20a742b7923b00a20bcc0318d09132d1d3611a8221205206b488989630b6a09848d78ea5260245c485f8d4322f20bcc4cb84af070108d69808d43035a079488980f304ca08d4a7a80511a12013c814923b22e2258c8bc829d060a373c73e439383a658f43a68871044e1e0457b4235872608d4889917104c207948bc82ed27c239f21c9c22103ca444c07980cb019a06b419493030dba1abc6a1951c846b08d41c2cd431a1108d64b1911322e242fc11091af03ca03cc05f9029247606b42da826104ca08d45028933147228cc5138a37044e076c3fe8ce7029637e211ac31906262c6457d8b8d17160bb43928bb916bd088681481ad2226258c13081e504ca4a942ec8d432b7645e414e9301070a013c028912105e60bb48768d0904425cac48d80a7046a33cc1898b5f15f607fcb924235954a0c4c6cd41ada052079488980750652098413281ad254a543411a878f1a8645e42b78391072a0bb488285d6835b01d4889923b03ca03cc065917104c209941c98d4322f231042b7839105e63da486e81ad07d254742d390eb0ba906b67b48075072229c492f84a9266a11840d690b08727079403a80f3019a42149338d9f298908d603a80f3019a09942fe82350d2212846078029294e426211ac23507264264aff8c0e932f09945398abb132e46bc5d243ad875a373a5d5c52914e2308c1c84997957e2a9455a926d13e125964b289a7136224cc9368996974b2ad44a6932b1ec62ae25d1c15d217d2e7e5b3827317192e767fc884f14e52e5e83e902918352e4e0548191170b) (ReplayFast.packedGroup 6 0x25bc0028013012e2cfc28692b328b1025e154856f00c604e488980050022051c007829d12de596c89080971a860d8402d814b0bb2176c95495930b4a168c1b68c152192342412f820f064e5cacb92819f043611f20a5c2a90ade018c09c9113000a003c4b781a72242025c0a5944717ee432468c414b80c60aa488981a70dc61b742b78139000a00440a391770026003c4b79121012e350c1b0805b0556564c2e293031a12305430790c90cda54dc21a841f04be12944e88f7d29d1051e2d395c72e46176a09cd1130552018c04b8d430ade0aac4b78005001e004c0d385051d4a23a409c860f0c22300c9c3836105e612bc42c4139a9ea175413395db2c91025e889806300b60aa491d40639a86018c1b08265028e15bc3c7809700a1018e889806312de350c1d64063a226018c02d833480c715bc6a18139028e175c2d3829d12de018c889800704ce0ffc17982ed029504e64b781472226350c2b78007053a0aac13281711ade44f409c831306e1051e6a1911312de0c1413c82b704ca0d842e783651b9e171c2b78007053a0aac30786110c520dac1b78835086a4cf4209837d06e209c409681cb2b321a845c4825f12ca5a3c0a389030642235a1b7c2a90556350c15b826506c20c14308860f0c520fc442c436b856e183c18291131a861844314896f04f209941b085cf06ca373c2a9800500260044007856f053a0aac154836f06da104c0bc8b5504ca0d842e78dcf18a616d49d8836b2dda0bcc193837104e2073c5c480bf07f25a3c1f4890b12122264269871b07250dae1ff83d918610d966a1896f060a09e415b82650b9e016ca7384b1108a4cba182c2b71a86016cb5c836b060a09941b083811a120d941f8430586d60adcb5c82651a860d842e7911312de0a74154839f1b9e0bcc193830508e20dc40e385f706f60f64ac9439f9a860adc132836b2d720d8415582a9073e0d941f88b5486f7470c1bd84ad1ab90e7e2b790e50b9e58d420083d9074a07048e18bbd1ea10dae6a1911312de016c1cf836a896301a40358ea686d7350c15b826506c2173c1b58371063e554c55f436b9a860aac154836b16a9108e6c88ab886d712c414e8d43000a003c15b826506c215141b5940d0b9e50447f1842300b639f22a2c4b1056e15bc8728d4304ca0d84b5c8e630b1612ac4e88f4e89630adc238c2ed04c620321f8c2f309550df66a182b704ca0d8402d8d092226001400790c90b9e25bc003829d08e2071418283711b9e5a3c08b8898856f0df4889805b056d0eb602d839fa81e539c11d93fc86fb0a748898d4312de15bc03180050022003c02d800706c2099c17982ed06523c740a58c9306da4c0ca7a86dd1071052e1b085b505aa09c41b883132d1e226448388c5121223b4481814b0cbe179483c4371aa9622c2003c2f3000d09c61b0813880db0df4021806c81eb41b463a8c78800f0aa407a80071c9d03d607a8005222600f41388361056f0c9c841805084e3444c07a82a9056e48ec15480f519860aa48898005007a25bc14e80f525ba0adc70f965b04e208ec6fc42b785520a7407a856f2226001401e896f25ba0adc19a82ed06e20e7c0318e1f02720c4c48d8e4c80c743b4a7a806286e30ee4002803d003e15bc2ff82630b9e20341b8839f997e328411d8cba86e3387c6e780630aee0dc46b0823b1bf90dc61b88d552dd2352a1b8ccb10476086c6f142b782e20adc19ac3272106016215bcd6f1942354c138cd4f1a9a0be409c4171a1da4aa40314139aa9223da07ac2a9000e00bc0028e4e816b4abc8224089a17616ccad1930680bf55c401a82a900f20c9c8228049008e073cac3854b02d60dc2003c2a91c3e001c15582a91ca20a7414382411a863eac02f8de71aaa380c7b890450c2a092c71b854b0a9a482417b95a30112330499f87910e8209c49a280f5083a38c202fc0071f56090415582a91ca2159414e80b50c2a353c6f28f71208a092c703854b2412022465e933f07061e4c02f87dd0b7e4d0205ac0071f560aac1548e510d8e09042b2829d050e02d46a78de51ee241140f5824b1c0e152c9048089197a0e0c15b805e816b001c7d58d4305560aa472886c7048215942da829d050e07bc09c8025088202d41c182b702e2352c10d805f0a8a092c2d98d5682e33eac6a18e511ee200d4822808f049609542a5854d00be48246f795a31bd63a349eb8417160e177463a8080816b0aac1548e51050e11040038fab1a860a7416a8171208a37c4732854b0a9a4824ad180b50afe38fc68f956b1c2502d690482f71ca2159468f928f016a16747214171855209046b04139800e350c15582a904820a7409c8ca1005e4d6c2a5854d02e2005c3d5957082e308dcad18d5b27ae105c20e85dd186a433a09cc00705524114047854b046e022466140b5865e577c3db4089855203b4a33816b2c5a066c60c4007855204e401a82ab1ca20a746a1904502e215242a5854d066a08f470c8e010c2a02d465f84411c4a38641c1832f0b3e07b4728856516aa10bc710928f1c3a02241de88630faa001c3c583a1073e15e425883f11296386a05ace191ca203b4ab880b5088238940cd8195166d0dc6176903701da0f6cb16816d06520edc9af90e904cd0cd61548df8856f0cbc2b285bf0b6e4d043ea87db0f1620c432041738082086c012838318fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1256b428a5e82032f0455f8abb157a040446281dd09d6423c40f884313124b1437d86392e0504065e0894d03b64cac55e8abb157e04044c48537103e210c1308b9c88fb0c6408d8e1e88e307648de44278cbe10843e395e88843074c965441f83b6074c5224413892a164488143f9824e0c6408a8e1e87e34bcc91e95e087af0df41ddc1271c3d0eb6323864f0ab50e7e31a92d4872705ec093837d285e194c728437d82f6045cba5897886f710ec21e8e5086df0dcca6f436b8b863ee41dd8fd286cb001c158425da46216cc12e433987ae55b2190c57526b506369e88af880bf017c776823b1bc1037e0ea818d0ef21dec32c875f01be054a181c0a113f90aae003917885532c34367429d85d241e20f7c4e50fa505be192882c829b0e0c7eb4109800e429a07bc9290236251a07ac3df0dca3082077c65f23ed010602080250ac615ec1c1859a819f03dc08e40bba1124b6a05ac45b0fad025e00381f880ef01dc7698f43000e429c11d8db680ef001c8538f431f3a018c68a8fab205207d40f9913f1d2201dc2a580111de2086c11b8c1b13d5018e003887a80b3550c034806b113500f61328958800f025c00380590866018c01e836b0642111c22281ef006a042411e8ecd1da202d483680b90176022c822854d18ea03bc6b240b5812e00f400380590866111c76681ef006a042405a81cb01e902d60f78063006a2c1c2a681f6812f001c02c843300c600f40b783210606111c0f78109053a0aa41c99323016a411413281df02d648ac7fd949b0a9234dc8d980cf0436326c58393a31d15018e01e800700b20dac223843f088a07bc0848063053a0aac1548f9110b20ce40ca8097264602d40a68ffd29364dc4067870d08410ce61c9809686070c0c0038059088a00f419c843f1f250c0e1818058867300f402c81ef006a04240038f9908663e2c82280f50a9a06fc0e58d64864307bc9568059000e111c1bd41ef80c607bc0038059007a111c7c141ef807a01641b5800703de0904223843f1b6107be1b58059007a001c0f78241088e36d20f7c36b00b2018c01e800703de09042238d74858f116c16341ef83de09041b541ef80b2018c155803d20fe0c8430a800703de04241548445088e356c6d9836f1b560ccc2ce83390f124c2c3a482f702de3eac94193791ad50ce62bc857b1b52452c6b540598556018c02c8fda80bf08f41208d7c80b30dac1558365007a01641be836b000e04241558035264641142a680b70172022c11e8ed508863bac2188b071dc901660848c6d05563e1402f803500b20aac0038443073e02a40ef83ad032a03a419c8fc6875b0aac7ea439f80be01641be8035021203bc964951b08c60bb409f405f85560d941b540598556017c213806304ca04241c88b590f9e563c02c437d86fa0aac01e8f8486fb0aac003843d1f9d0dae1558f57060600f479d419b88fe3e920b7c06300be05bc08482ab055231b4055416f821231b4155805f02de341c003844719f105be084805f000e0dac223816f18da0904654416f86d60df402f8007088e4ab41cf816f006a042414e9045264602d41c9854b20da0c240cd8ffd26f61c349bb439f80be001c2228d12872700d45fc437d8212017c15582a918da33121b7c4b925bd0c8614e810906420dba01ec03d02121fd21b7cc6d1df50c8614e82ab06063bfa163d7330036562a084c0070642111c1908007088a042215bc713075104261b78109255a3cea084c36f255a3dfc1b782b700be018c15582a9072a0e441be8109058d0df619086c706de0f6c1be83b9000e0a741438f39208a152c90482f71df63dd42ce833303de18542a391d886fb0dbc15b805f05560aa49568f99072a0e440848d1e85670acc806436f9a863cec6d6806304823e0a190c2ab1a860c847c2410988b641142a684172182141425e810918ea35c21b5c2ab00be34ba15bc2ab056e0daca8b8f84856f545c1b58f3b000e0df41b7836b07720a7414386c707263bec0f78615088a3dfc1ed8f750666167411e8547056e3b2a1c9c37d06d60e3e1208dac86fb545c1b5837b80c63e0a1b7c36b2a2e3e021b5c007088e0c86155833f05524e5c15580631fb60ee403182ab21020cfc02f90f7000e57f43ea832106d6408c11e8d2f1dc63eac7b893791d410dae155836584823732190c2ab1fb10c16a3382611ee10c0e223800685df111c6e642b7a3b20bdc05a427983c2067a138d4e30dfa4c820a5c8152a1211142168fde810b36b40be8f3a80bf017c0a5957305e60c9c042807500b206b42f99267095d021602f802f03ee152c6a18063053a0aac1548327166e55c40e483291aee08dc0b592d52b4652dcad1851b010a5ca20a5c05f0392051c01781f70a96350c0a58969071e01fa0b8c9112e1a231a0a5c32905e6018c6bc814b00fe4984925414b828e350c1c74147805e0134948813980ea01e204bc139087e025c7ca41399daa08f47d04097847a3b3a02fc09701da01fc04b8d43005e018c82980792802011c026805f193651941c74097812e01d401781f70a9a152c2a480630556350c176829d05520bcc19383292ae2433c59b8139193a08dc181945f0a52568c60d92d5262a19d404983ec8273018c6bb409780c6350c03f826105dd018e031800705564c046a18d0d088e34ba031c0631a860aac15481392226) (ReplayFast.packedGroup 6 0x511c05883e303220a1403783612c8d0a1631390b304cd064636c86df001214a460a856b288e0f748bb86e50c4a49cc72d81e10e2901be36c86df001214a460a856b288e02cc05683e30dca05bc28681910c8e105c859806e83231b6436f80090a5230542b59447016602b4058816f04ce0784196825b05a501be2948c0f0bfa305c43294b3095a524a004c6e50a3e147431086e502de0a140cb8191006600240748c7501622e4c80292a50ce90026142800900de49cc267856b0dca05bc28684650b9210d4254949288cb0a14004806f24e6133c372816f0a1a35a42329492850b01bc94987110dbe0a140ef969b00a20cb2142c51d050a15ac3728e5b0dbe319c0f0832d1d72099a26ecaef164a23742a78b26850b1b9472d806f0a3a1884388856b0dbe1724a8c81cd016202cc21a84dd03c246cc142920918c6099a26ec1e109b901be31087110dca45dc80a95830b4e161433791fd034e0f7403744cf82de133c2b585c9086a14345fd44cf8dca133c28fd08d034d133e23986e502de1434267924b03920e5228ec6210e2215ac2e28993086a173c132856b0db21b7c372816f099e5aac819851f13a2147228fd17716c238d40e097148a3b543ca4944cfa51244540d3416f8c9619240fa40d581aa05ba25dc0d5231d11ae06a862e88cf03543c2443f81aa1d9221dc0d50f0510de06a87468833035441544178c8e193c97143fb883249dc20b43e182060b021eac05304250dfe8a684ae86ab03a43d3433b88e61a6c92542c799f61c5a082d71d178613e451b40d5820a15cc82280d4821b15ac36f85c91db5035606a8355185d035606a83e101aa043421e8c7e821b0dfc6468c87058e31ac08283d518f6307c06a83cb0ace189419f85210a3a02d422d810d25360cec63983eb0fd62f4c1b985390a7651f2163cc1f01aa009c1bb82c686ff321c1ea8c7b01aa0dfc1f0c44319050dfe06a8563020a15ac60f86e5250e0f8463987eb06e60dfc1bb838318fe31ac6088693009a116c19d8d0a87c30f642d3936d003657921eac43101ab03541b9951718bd0d3ea2787d925750d1637287d90ca103561aa8c1f18be30bc06a83d5183e320c0bf8345020a15c41a74345820a15c4291851f0a4214741f0834507f6293c52e8a59074a133c8a743fb990604142b8952328164a1c2168c7a87c3148c28f851d146628dc8b48a3487ab31b4a8b8c2f0a4614741ea83e1149e05f462943e187a604142b883e106b60fecacd862525c50f8661785210a3a56921eac51f0a4213f41ea878d14ae045c4e543d58a46147c5268117138103560d38c6d020a15c4291851f0a421474aba83d30a0a142c1a28bed17ea55f406a84151c550d568468105820a324460f835507aa31ec1f08c5f088e170a1f0c105183e52941aa43d5885e10cc62f8c2f006e0f840ce947886ab0d54641439d81da1e9a1aacc91020a307c2158441088a31ec62f8c2f006e1e9ca8b8c6d01d201d468192be820b0414646824118a50b1e2e3846a820b3244889810506aa317c2b48373183e1fac63982c707b2110464142c788760dcc2178c7b0ad21fac63985a7088e30bc2208c8309724b1c16383af0d66418c3c74355820a0dcc88984370712307c6438c6b06aa1f8c3f68c6d07720f541ce8c72886f324463f843f07be10dc641443f98fe324421f9115185d11763148fe121a6117425d8528820b17dc62f8c910882320c30a8c2f0c8219c46488569085e1fac3368c7b0be6119c346927d08b604147da45f3992215a43208671085e31ec3f583bf0cda17cc291851d08ce17643c786e321a649f478890fd1796527c6e944678c22183c233868d990e0ddc6354671a226307a336c5f71922317c21dc43b18fd19062f98c728c2b17dc648844718bd17de648856d0bee4a0464145f7a04e111461745f3992217cca588c5e8be7169c2fb844119060f64371842f0be631ec3c784b90c5217bc1d745f78b4e110464183d923d917ce223842f185e4b1c63d45c7a0720d522e1d2c1185d162e28685d888ef009c235c567259903ae64a969f1b81039e07382e91765039e23b89bc819b0334073826101d601d407681df005e01f40248713110e35da073d301019b039c0668c4d08d6337c1208cd488d730a491d40cd819a039c0ef826122e24f820c9c19304f10336073826103be03cc06694c305aa08bc6a1858b246659dc16887050ce24b449ce836f072211aa2c5cd4321ba2fbc1c895312b4212ba16bc04f01e5039e073911319aa337c1308f71047a334209ad46b166a17045ad40e7a55a02c40ef80e7269a04d402b82651a12444cb7f8b591de504d605480af016203a4a3d92052df615242c48c750b163b24684813505ad039e07485c3015202bc0ef947b240a5bec2a4858900c20e4481580e68b87015c95683908b633ba473945a596163f5a2d1d4710e9d10a62148e588b4316bc86f415980ce076440e881f0cb21d7c0ac81b508e1167e0038cf08b3716c43ec458b83be5bcc9be973d06c915ee29486af2e2515e62de8eac8aef1ce42014565800e541a201c49d24c104de33385fb1ef20d6c2018137181a204a0a5c5650296395472845759b7a31422b2c14b1cba39442158e528aa7071459b454784b64d722a2c8b3149228fc6408a44897b25dc618807b21ee1a341c18f4d1ee512c628a83db2c31)) (q (ReplayFast.packedGroup 6 0xb74465421194921ccc33482112cf20b42108c07104220394523852d126a107c9f1881f108620648348a4903fa0d1c4598261140e4374894884f147e292c61395612b1d0d1e038821101ca291c2968935083e4f8c40f875f103a19644f98a490cd2019490981b50f5e28441e1952b1495094603a822e8423536c03840e5926a29241a389f306a6094451f85ef01ca55e43a596dd25520fc41318669140e084451082dd03fe4c0466940e594920d1c4f9835300e2099445981dd1462125c072853727f214c437a8a4b09a6098c50380c520265b743ac94eb20d244d451440e586a60994459881f0ebe0d74072425184a227cc1a9c2651166019449a4251926a29241a38265116601c40ee8eb50eb241a44f98353144219a43ae8659018e098c50385e904a2478c0fe822724660b445148a41025a09cc24087af14210d4e132835311650d1e0388265116629241788935144227cc032834704ca22cc0ee85f10bde281c51f857d23523ad21a3c265116629244f9893500ca0bc4510807103ba0d1c2408497148228c43168a3f1d6a0994459875920d20d4e2be8352868f29241788a21126a04bc13288b313e6019416a8071249a1dbc3af8347146211c41aec0c506a7098c503434784ca22cc52489f3126a01941788a21025e0b54038924d0cb220743b7875f03ba4fe475a80e5149628fc05f80c52af21004503835d262101c65248a450a46421413288b3126a076429c8a3100ce11cc24f8a4102620d4c51f85ef00e21cc482383470d1e567460785da868f14e4398893504ca22cc0ec8a3100ce11cc24f8a4102620d4c51f9047230617bc038834706ce01fc1b74367801e006409292eb29964a34662434784ca22cc0ec8a3100ce11cc098835326ea28fa038c93504ca22cc29c8a3100ce0764398807108e6127c520813106a628fc2f790470b8a172c8c18c8f2a6e2fdc60a955b1fe61b641b384bc80e314e451880710bde17b487f834724a501c603885c50b96553229cc1e925d1148e5248a45148e27cc29193651481148e49a81e928862844171968708f6148c9dc8a310b2a01ac111879902ad148e0f4893528865a1c09388b300ca574c03f8cc28a431bf42ff970f14920ba4af484730932421452242a98e3a148442b82a90d0a21b437e93848a431c74420886b2b6d1156962831b2126480a1e1ca47148a54a440f88432eaa11541e1893488ab291c38e84552e1e27ca22ac2d505e224d451089f300ca4fca1e1ca47148a54a440f88432eaa1d7c40e880b0cb216f40ec94c90dfa27ccb87859500ca484c3998a31036a1a740a9845508661afcb8283c30df6593228fc51f0936164439093df221a288431e95a11421147e522841f0825147649a82e913e5139620d9233207d133e2fa85f92c0e4c3c2b593c28993426c1bf84658e664cea0adc661274503d60ad80f526c1056e06e80f5055647d207ac15b01ea16d423984650b26132403489ab00d203742da85930e4217fc13392670c0e211c3fb84cf07fe269c06385e522fe24cc285858a899f134c2da80dd072e0f64807805889930374123c07f1a55056e06e80f500fe164c0328d2a81eb03742ff87210b2603d40328861139a076423982e91d1e099c0ad85b508ca091c67a838b24622fac5bd867321be48cc264825b0b5d091e0318d2a82b712741238b7902b6426c1768b3a81eb19dc2ff80dd04ce03d48db85b508e6119406e85ff0cee164c26780f50e42270c06385e522fe24f469580dd0bfe19dc07a80632c8e1322267c5ff0cee133c06e80f583d21ce42a0909b06c203d48a6424787fe091c1b0909a899f17fc06e82670cee46dc2da847308ca1c844e1948706a2016caca44c98cee17fc06e92bb06fd11967fc912b2a5110eea938266808f011c024915887c725e42df898087bb2cac2de8b2682474994a0b40f7824603da1e0d01927f10dae29486b72e690cc619783311edd0c1e1b583c085eb116c26442d38d620c1c12b8528850718c488d428183ba1c8c032849905d2538c91c91f10dfe06d40d89220837314345498281151e17040dc88bf04c629b40629061128e07a4870854309a6140454582cb1506574c141827a859711c48ff94228503143454981b9117e1c742dd82cb0c121bec05282810eb61fcc41d82d328462a0a169c50d1526574c13d942909ea2a42165c8470ec20a062868a930b7606e445f85ff128e0ee405285d901c2019c54195d304f6194c6558fda83731ce40f483b904ca2a3c165850d152634dc38e826114da499c2f384d303722a045cb816b015e02a40748c752936405c14042cb85a609841658a6c85a71ce489d82d308e64982169c9eb014e099454785bf128e2a2c272816104c229b4169872104f64ee4541921b0f865082169c9eb02c21394053894703a6099454787390bce541c16a812329a2486c5418779080619648778a888597099454785e713d62a4c27d8265151e1c744a380a702465344a0c8a832ba650a215fc77708750a0e23986a30d7e12745448cab0cba51fc548406f80de193c15f86270506059c99481e104f20b2c0d142bfac8e0b4c39e91f300de152c19382bf221e1c4a169c6b123e601bc327854b02de591c17a909718360afc8878c9a850b0b242c3821300322e520c8d0192a5101be0b7966c80131b9428f86d90dbe00242948c150ad6) (ReplayFast.packedGroup 6 0x14b4b5d40eb88e642144dc87370a5a03ac4d9853905e6370229cc2651136031c39b907d00d6098c0508d9d12ce58cc4df8225044e45544cc40eb84ca411c6a1836101d50cde0d383368a6f470491693630d62006c2ba45239e3e10f4706451f805e08ba212cd11084a345a267c351252a2722230c1e30a1642f221ac4f72d8d0056324801487af05bc32b43498022005c094834886cf01d48414051a13601421a1c3d700d50cde71d806a866b025c1ca40218e9e1f5401080a506850bae24b8159278d0ace0f1850b03450ac6003887b214e0cd2142d4ef212d011e023813884a71a4c370928684a30acc17542118072001c93d4139827201f20e6c02f0097435402587aa80a7430c0e0909b0e5a014413385fb00a645342b586d9191207344c7933d215648c20e6c5a90b4e3814b24405384ce426c028872d00a616a42d397311df1014e133872d00a615ac30940538e5a15bc7a040518ade014402981cd23e9014e02990c300a20704133873f0b921cb419b82112166191c8bc42118e5a430c0e082670e7e172419b86d9002a4cf49808210839b014c86180510382099c39f85c906761cb44a281cd04be14a43588d4312c1073626784ae80a7014498082ab04ce0734029872d181e08bc97f825b0a96094c84d90c3037a34d41428d43072245e4614950305610736128826680a7336c133825b04a61cb42e881cd0ab6417c3159403002e00641b383270dd243b421a805286cf1cb4133825b039a0cec37441cd8c460732028c0512a0d094639685830b0e0d9c33086b1041209448bc44358a06143c0bc43678db20d9a1efc1a7199201aa1bbcdad1b924ff41bb96171b750cee2e795070dca0cec1ef42bf82c20afc90d43df899247d219dc5cf0ba21724a8386e30dca0cde7a0914c84a330a4002836500262e520efc4350dc61b940ef85c90ba23d04128914d04a21b9437181df0b9217447a0850f07be142403a8a7109523cac093833684a31b9437181df0b9217447a0850926a5077e28f846104a2077c6b786191b19077e12886e503be3c7cabd833a84a31b940ef869b086a094484544618dca077c34d8f1f086a11848458075072a4a2498b923a88c3143492541dfac8e31b437281df1baa365c6c48461085e363a230cdd503be362429c84350dc61b942309507211511866cb960708ba111c70641df886a147c37186e50a6e55740ef8522866f497c19b41df8dca1b8c29b955d013e10d4286854303be4cec03a854528924c5c84183912a1a11845fb4545a67601d449845438a1a10d4372837e8a6f591c29b45398dc61b9484d933a8a6f1b9429b85390226523423984350a3e134ca838d6f0946150c03580a5116e22bca16888e8a870284053890d1222226c48781312a0114e637284351c1a15bc63685d70a72169c0be94bf00d514e678584471e0114de21a851f0dca5aac291d507211635ba21ac6dd0a4617142e58c15086a5b743d44523a10a3c7c2e285cb0dba305421a96dd17f5147e84d83730a3e4a049f68f1e8a3f147cac64521a6aa094c78e451f86e61b949d592811e32585ca7c451d8ca650a472844c3852a0a4c72844bd9c223ca47734059aa860164642894e8903501c1dd443faaa25562219ce4b1f8210cc7ea442d822e261220fc4e909ea2b9a19cc38904dd00de01b833887e3032ca4143c39eaa1b147a840819ae2020461c436f9ab238bc1e58e4e80f300bc818807886cf1b7c294435d83c246ca1a9c2870ca654540938e50868f18fc7284323891647a2036c56300d9015e2c480571cd10c367e986c71fa9088e7df8fcf08663922108c4a9045d04ae9d596dd287103964db9665136901c60ca80af01522e12035c93500e201ac52084870422099445989f300ca03940ec91810ed2201c92d8659103a04c432e812b148a3e9421593d4825701c4072821104ca22cc49a81d900d6290424389f300ca460432c8769100e496c202877110ba04c432e8263140e0c94062843f288a101c0ae8a4b0256290a108c06b148201c423c807113e6291c0358a41042222cc8ba89348423291c072807100d6290432e867713e65c3caf4885d101e1c8449a925b0422291420f9321085a4a82108c07113e603940358a410cba09842038a071486179c89d90790b7a292a072c51d00e101ae0728a3100e208444598265148e147449a85910a3e217c3cd89f300d6088a108c0710a3a03740728a31126a019c0728a3100e224d41088a2113e601fc2cb8cf505da049cb438cca8423039449a807114620844523966711660d1c518807105c20844523849b0cbe1644af488530f7641a443389f2842301c4097832304ca22cca5c81d91d2e1da4134906904221bd438d8a4b04c6281c062824f086e0894113815d061a28a2108c07104ca22cc6c0859713e5039610887372ad2291407288b300e219dc4f98935093201942a285ef06b6549cb1a8a0706a6288433992510a52130c70b435385d2197cb08812f03fe42ba108c935148e55a452280e5116601c433b89f32e1e0a02072c07104ca291c49a867701ca15dc52293a5103a215c4f985211701039649a8071108e20849d28577148901c603894db126a03945238071042229241788a21025e0b5417987252d0e4e7a1a3c261140d084652494cd126a01c4459848d00e20394523893504222884097872513e6))) (q (q (ReplayFast.packedGroup 6 0x806100831b04f6001c1008315155e018456384ef0b82036457481e1065a1c0c91a822704c2256c3f28a7a844f089457488d1014a477a100c061158e13bc06c8ae90402455c468420180c22b1c2e086bf04ca17647aa406180c22ba406cc0d9100101860308aed2c8e1cb40f0810902cf4ce47524061844e29ec13088d103ba1c940f0895b0402027c05987cb235a2b4455e85fb01b6517c1ff806102ce0f6c0d14201844e29ec13088d103ba16f42ff81e10a5a13ac2bc8ec722ae41342ef85e5062a09ec5688aaf1d46047c090945f04022af2113c5bd22ca213c557884702d6208411388d124de256c26981db211d089e2f391d12c9a027c26991dc81b3099446880d9158e07740f0873704c629ec05280c5239a1d643af9069103e08e45768b6115be135c29a86f5049e089411391f3155d08e638f94bc81b308e413280d911a108e61318a7b04ca23445578227092e206483487c90ff6535c25d8ad10a6e08e4576831523163b042828ade81b314b429b826305421cdc57682d512b65acc24b846b103a207c32c875f01b209eca148119268e394206cc1dd273a2a84097815502260d7460d8365013e02cc05683db04ee484400e80d915a10a8657686350ca6256c15082ad28ea2abc0b5949b183514de2e78c41111912ee27584e909aa2bb45638adf22d645dc5688397228a4794574826314f5125e29696b312b6076c4c3952915da2ba4394853109d213545638adf0b9e4152247c81d103619643bb81550362061a110c4ed1c1e0884298446b85aa256c620846b091e11ac4ff8abd04ca23440ec849702b213b4298448f86c22b92235c2652c362af4468921515ca06dc57e8aec887f48541b041438286256a1e6c5cf0a0656b21b0c9ff06c213e42708aed079a2b7a1b0c9ff06c2058456f83e189fa499a1e6c5cf23a90d861b0940b15d90d864ff895b022e099446881e904c6421453d847301420c7c25d80df0262586ca098ad685d70d842c88201a66e2b9410080dd05d60b544ba43618402019c2c8909b06c21d7432c82d50402019c247918902ae2a8408c82ed2a250d8639c80e1014202944ff91632b8108064ac895b0b22253207ac959119e019c55d40eb887e555c54140e581ea26e407589bf01ca26ec1b0889b0402266418a91ce840303d44dc80eb137e13ac07a89b901d626fc07289bb06c2226c8d0806b079a568c134820112ce07840ee85bd041641347638579103a25e437d85e50f7a54c41399703136626f44c580db0cfa4d9c0968712879b03d44dc80eb137e03944dd83611136468403581dd0b7a26dc35e86a3209a5c0c4bc95310c7226f2100c0f5137203ac4df80e513760d8444d85bd0bce08048b2964d044a266497b86bc86c30d8403580eb137e03944dd894f019a16f42ec8f551e4a0c6c0038978872702a405780d103ca4bdc389965b29f6405c693436181d626fc07289bb01ea26e4123c31f03ae13cc2de85790df6461207ac073048e03d4ae989a4848f091c03580eb072626f41b089b50cba26fc31c80e513761c742e9924910a621743e89131136e0f343dd9069101e56844a7898b20864664a9a8966879b03944dd80eb137e1c744d985e508d6266497b86ef233d0d8607a8360848f03ac4df80e5137616f407a89a50e721c7483b90852ad2454c4de8473136a26dc31c89f881eb03ac4df80e51376253c2ca80f5137a0f34420885700e64f2a07ac0eb137e03d403584f9063e03944dd85bd079a20fc41d86d50c7e091a1e6c0e51376253c2ca80eb2eaa26fa07ac0e51376253c2ca80eb137e54c44bc863f01ea20fcbaa40f581d626fc18d80e5137616f43d0883b04921b54b45809f09a61a948ee899881d7253c075800701e90d86ab489a481eb03d431a909b137203944dd9507113603ac32589bd1b8246e207ad09b2c8e1cb407289bb2a0e447c44d80f500a659ec4de42859a860d840294247ac8225e2075c0eb03ff45e461240eba14e03ac396897909a607fc193824706320c3c03589990d6248ac75183e10a51091e4bc84d303fe0c9c85381f901d61cb48bc913f268e07cc70f86e7002204cc6cc834322424ddc22390da83ff1cb407289bb213641f4a8389b900d6226c18c914882671cb496a86ad0dcd03ae8bc913f0f9d03960728263129e03ac0ff90a710f604ca0ffc0e522f103ae13180eb01ca25e439b830f0632266403586b1246a07fc30785cb0b8a14da0ffd22b04ca01bcb7b40eb81ca25e44df80eb129e0c6c131805b214e45e4099cbef168e0f32075c0e510f626fc072897904c60c6c8539179168e329c682823f19c5039607289b904ca226c07589bd2a620bcc0358fe709da0284a9789bf0a363682075c0e5137203ac39b8265113604cc0ff82ed129e262ca5589a5048e0a1440c906904c6411c4b3857d13650a1639181dd0a66134c14242479a860d820ffc13301ca26e439180eb0e6e099444d907d065a01ac0e0826309da0284680881b103e1ddc3af93eb242226644d995930b664552099c265113603944dc81dd0e6e26fc275813320fa01ac05c851b286104ce16a82ed1a8e262a072c0eb04c6259c4a782472ba650544de89b50cba426cad082d5131604cc0ff82bb0f7e1eec407885301ca5114ab189be848f590413289a5129e26f42cb8059048d03ae23980eb134a14e484289b88a73) (ReplayFast.packedGroup 6 0x12bc1ba404d8e665572013cfdb004e0c8483f804d00ea099c1b9935b0642018c34d9085005e07340a390cf027200fc024807d1fda3abc7cf8fb10afe2fec7d88fed089e11bc1ac87050fc241f43ea87cd259e377a03ec24b00f9063611b8c3880fb153434d81e700fa01843408e2306623aa47cb8fad03d64bbc0c693fb204a16dc2278827081243047ef41e783ce1e9c101cd9704823c2a0f3cf1f06f63c5a03ec2191d523a4c21e8e510f4e3a141208d72804f01341c6907f071601d41b98063005e099c12581cd027200fc03e8c672b9a3f6474a8f271d423e146e682190406009c9b9407d809a01d48679571039a0e2c1339231049600bc150838d20fe0dcc03183b903ce434403e8e5083cf00bc133910126b6152c03181e12d3a19e4389920880fb3f647938ea11f523e1410c92ef0fbe57f2026cfdb005e01f4026832100c601fc43c950726322d6424485572b1d00a621f826500521c2c381944c805315bc03a82ab045e11ac132843f1f6a53d422985d50b4e350c1c881e71852444c1f4802925da14520f3c0750722079c17a93e883cf114c03a83e509fa45c492f84d0805301d4ab481e7005111ae15594cc88cf128434d445384ca176421fc2ab2a0d10d627d86ba884b0b8421040fba322502407d861c8577199ca29421b843a086c15d441f87721764425428ba6020e42113c22705151046b8284350f29100e6a18f9a81bf019406f43d78142019c06f43cd83f221ec5f7808287870f0c1e6872d03c24ce426983c3079a591c1eb83c309a6444c0d343d798821bb21e6d56f083d0b9e1738060834707840b69201032e068a1e1c4f7078655bc4fd43c387725b5a1b3d50703ca0ac41b380ca8737194c77f43459cae0d121aac3c31ead065e003819700660d545ae4361833a499a1afc9ef08490d166598bb71a81066e23f924921c6066a148c28d0522387a17fc4851ebe3c7a169d0a7000e200416942eb82da157a169d0a7000e09949898263208a350c3d9820101050056393801485970f5c5a742bf8e5a0b4a140c59305010a860df8552849f1c847c3404184360102113c4c3194508162d587b0840303b482941ef800e147a0c3c00900dd04fe0e3813e82bb00641af405580aa336209fc1bd05fd041e158807e81e71b947da8feb0689036605089110b7a2452038c0a5014e22ea030c95b01b22b1c09f8ae90b7e01c455e810713fe029c0308ae509ee50843fc876301e60556158909a827f041c4ff826501b22b1c05380710172256c03f961b195d041e06c8ac700e22af40308ae50a1a256c57685c1020e2ba4132826311a229ec05280c50595041e06c8ac700c22b942868aed0b8201c455e85ff0bb242147eb82eb11a20d041028f8306724f2206cc06115ca1ce406c916313fd03660308ae502f603641b08ae881b30184572940b15da1c742de831f24ce134c27e8adf02c2483c437877d22b6256a038c06115ca1ce40388a7b04c62ba413088d101b22bb40838ac722c627fc933818f02b9041e0308ae500e229ec1318ae901b22bb42de826111a207a439c83b9014a176408389ff12b607643e58ad101b617ec3c6930922a62b5c4648fc4820f03640388a7b04c60ee42ec826111a22ba40528aed0b7a05eca3940d980c22b94ab1806115ca502c563807114f6098c574826111a2143405c85bf13fe029c0f4873915be041c5688b170f1a03646e141078bca031c0f786f11fd101c60308ae50e720c940aa88d124ce01d4201895b09a62b5c4a9813100e22bb4286940b2ac627fc5638adf014e074c0b08407030e486c05f80c90ef25b9c568880b29f60d44229407180c22b9439c815511a2100c56b826515d201c45639163102e27fc6218ade80e30184572815511a2499c269826515d21cd4557871d0d7e256c12583b900e214044ff831f022e5064a148a1d04e6426c70f900b2b4501c639c840324ce5cfc0b58b9718ea0fc4074807129361ae4083813f07f90556192806115ca07a439c80c5206a2ba48429413087e11cc56b895b158e04c40ec80a5030e08044ff80a508e641f416a81550232001c13d415583b205548cd876e84032bb4052895b00c22b9418f807328dd061e0308ae524ce134c286956313fe0afc56f415d89fa2b7a079c8d12c363cb206cc40715ad0186030852d01b2489457689ff01e62ba413288d1028736748e581b326b2206a079c0d915da018412389fe81b301844ff84ed01b22ba403089ff03ae03cc46880a10416206c40f87770ebe038c4ad81b3243503ce07980d915d201844ff8143104a42520a1c95b0efe1cb40f294830562032c130807501a2420c978809f217e057490d40f38a5a036499b806113fe075c557815f09da0c4c4ad96b3022e43c206cc26511a201844ff81d70a5a028406c8ac709e25acc298881f0ebe098c8e68a7a81b30994468806113fe02840eb852d11162b4406392110eb61d7c3bb881f079a2b7c8ce95f302c214c437b84670286061a030c52d03c2018456380d915d208042df8aed2c8e089c13080cb056203444ad8a7b00ea076cba880f308e62fec05780a90bba1832113c20115da1cb40308ac701b22ba42df81e1110a23445b081dd014a13a456f8ead211e424476386fb0bc6178440c881b103e20443f9875f07a20f3cb298383216a158c012839b0366030c41984110969)) (q (ReplayFast.packedGroup 6 0x1e9c0768d0d043a423469980cfa99a0182042c0231b5a3e0425e8f0d010a343449d8d33019e018410c81cd1d11033e7b58200810b02147c184bd1e1a05240118dad1f02087401a8f3b250a429c7c28d330d8e0184801895c810b008c8898dac804712ec7c18023185238ba011c4bd1f02008c7c284bb1f063cec25b856f071e4cb4755833b088a3dfa011c09f09763e0c9808d0d205a15bc25e8f0d1e760a4c1c7908d1c5e10240428023019e047477d80f9216e0a947bd801109ca4b9479f40239fd61d9c3a880231eda130c36f8c1704763b2c387927489874cb425b44bd800e429c25e8dac871f0b4c6d6838f097b0aac7c184bb84823cea1c7c2d31b5a0e3c49d913f01063cec11884b784763b2a1c7cf0d071e183c308800526023e04699800f1a1a020c10e82c700c10e3e79d8f8305a60e3a149c29505263e148468e2e878b051c1c888c4841b169410682191ada3a7c1e28e98892f1eb4799827c869f3fac2b5834e868f04641a34125805a049409c44919b960a3477f82991c05122612b83008663049c19840bda91602f2242c017002204e2240c0e70e5d11feab0852a88df520408b8119143111ae6c6817d1e051196048958688af12f470643f18bca0fc2229c9c7022e294a088c1112e2910fe2038808887756cc69644099a1a052471743f38bce0fc6390860a87af0fcc4238e148727128cb2c952286ef1c7c277922286eb001c84d4367824e583470643598d5e425a1a9c2ab045d0cc66d780f71ca10c0e0cb812685eb1afc28e42d992fe0b74589423793020b7458a41eb944a3824b1240158e4e099c00a85a9181e169c3338a7700a10056133801509921a6a00ac6d9002906e6b2382ab02cf05bc7a48cfb000e429c03f888d04de1bb419383492bd6414402c815f9a5a33f41208cae82b34a440a340af825a115a02fc0af00be369a0a1ceb30476361208ac31b14c903d6ab39464815f017c70540a383c20d740cb90bc80a706e4542403d80a6256407a8a9f025e045454782d9263a2b8c01e88cf03b20464a0d8061014627f4057850b158a200cae98aba815f014c4ac80f5153e04bc08a8a8f05b24c7405740f582861ce405189fd2b5200f408a8959151e0464029863f0d7e194c7289343119e0764030871b287e2b54249815902863d8407a8d0682b3014c08a831b151d050e571895900a60454547898710361ddc275803d119e0c6c60080d100c2333c4fe411580a6256408a814300c218e40ac8ae328ea09cc5564159ab4204520a1c115028656845714143822a014c4ac803d119e261c40d87772a6209cc4fe8dfb01a104560298959007a233c08a806102860b5484d953115c627f44c3831f20ca03420a1c11500c2014c4ac95312c8227f43a68ae2822b2a7c02986bf12b21c6c31c849328d2197ca2882e113fa2b8c343811510aa2b7439c883b09be1a8c8b18d370d990456029803d119e25640ec941b05c2351c08995b515c503d624e80f481a313e4050941c80a7256457580d113fa045c01e88cf03b2028c57193bd09da04540de814300a60184428881d103619643bb8425153e4fc4556815f0606486a029c0d113fa028c01e82f320060bcc325805308ca1ed20a1caeb01a227f40a18958822b2bac06889fd0e5a2564196811500c2510c0a1c1eb151d045616a8aeb01a227f40518ae309da4ef44ac8117007a233c0ec88510606123a068c03d119e25640ec850d2ce62b8c9de81e10e5a2d8456e84d50a62207440c881f0cb22014408875f01a22b1408a8a8f02324e6c9cc81b503622a7cb298ccf00c218f4927844d0df212da08ac1e1000e430a068c9590a1a4ef401e88cf2ce6076457181e10e5a2d8456e84d50a62056455d881f0ebe143c13380d1159e484404f816681a32b7401e843b162e3f042038ad4815313cc0a140a3822a018401e88cf01520c4c18c831f21362ab45478aeb05aa5684a058a9f12b22b140978117185a0f0c3b4876b0f761ddc9e793f7014502a6068895915d6045403080a928d2568454f40d182f600f4467830328162b141e1908508e6034455d849d12b22b5408b813100e64652068c3c3007a03444674115807a233c0f482372886502c5478ac506320f0c08a423795d60c7c01e88cf09f20456ae98abb01a3256408b849107ad02a6547811502f60d4a01ec0a913fa08dc575803d063e034457182f5299a0184130945710ee29e454788190f92471c5568273153e0b8478142f581a22b8c11b8aeb015227f418f803d05aa4f02068c23715d602a44fe831f007a426c81481171c3d02be9338ae2815308dc575803d01a2426ca66948315c601840ed80a9015e2ab43528315297502be60d957f1ff902a6068826114f2426c571803d299a018424c81db29061c0c11b8aeb016202a405780e9158a34dc1e1916f1b7e2064556906926fe089457991e3159d03461588075005240a411b8aeb04c20ca41f88a7925da48ec0688d3725e20e4cb4b8aac846f00f42b28a8f046e591c0848366846f27f40f5c319090106160328319141604540c2415582aa19dc25782b11e3e0ba455f41e78bca1c948f0414786e601f403f8d0880fb079c68483730562051cb6280ed00fa313c1308733127640c434c8ed7047e0dda0a3c3731a120ac407881470e620cb20a3c3730562051a0f3d3011a11051e84d807d86e6) (q (ReplayFast.packedGroup 6 0x32c0258fab19ce007c03a96cb1a59007e132950729ea00a47da856f0baa169c587944f000a350c011815500ea037411781f7208a45e4007801f298645c40c983e906da4adc0798dcf1ea6047467e809d00da3d1a002d507000a350c0aa802306e601f403a838101ce0794130908321ba444c853934d01620134a6684aa809b220c026400586e6350c0aa802300fa0334073864d06d20db40078005250a02c4026c04d0b7a1a9a066c0750a92411406681e521050336073807502aa350c1b980010a924d2c96e81491a56072c03e8551208a07dc008826529ea1604b5784bf0e664cf2058c07502990006a8380011a86008c03a8265016233dc2ec814c816300046a1802300ea033405894c322e2064c9a3913f09c9033684d80cd00ea0984117950700020dcc6a1815501ce520ca668705095a072c03e8d2b08c643741688e9d1e5e091c35340cd80ea0984a83815501ce278449e895712d60c7c0a0828b133a09cc4068cd48003350c01180010ac6135c2b49507005201d413285d913623f648468f5325da0c7c4994001aa0e055400080cd1a8601d4025811d04c22fbc86e880d04e60e446e7404186de111cae64001aa0e032c6a1802301ba00043a987c5041a0ee4012815500ea099458085d91eaa0844727908d1fae4c347ed804109e60a541288e9e8423350c0118443087a111c2188fd31f9a3f6c7e2857304a6520a106c0dd20f6032a0d6c19d1c9d05ce03a843a82ab05544b18eb7222606b20aac07519e2039c06e8f250b72350c0aa80231cea05cc7914155a99a098403a8d4304ca53e4117847301ce43740f283912a0e0554792911329ea0b5a0aac5bd0a7e05545e441ad9e0a002a078d6eb0fb103b655d8bc505d226b2065c0f100ea032c67880ed005234b407385bd2a0e533435340cb80ea07940658109210503b615880f100ea33c4a668b6880eb01d40769301189e35dc130903081e3083410882ed00ea03c4076930126b607340d68d770a96575cb0942118422083210fd2ed23ce340a108c59f19fa0b541088d2d048208f40058ce7006a023c7d591a50e0a520a108c96319ce08ec889800a841b21ec853917902bd039e13080e7041a0aac1798210841b5334073c26504c200f412680e701da444c7b88445052608f478940e784ca00f4126826304c2079407395bb260253d40e396fd0095039e132803d049a520c38382610516102419f8d770b664a0c118820d2d360facaeb8e9d01ce087a126c26104990a2e5f7887b0095098e130826517fa093615580070423042458f41d189e258720acc30d06a902d6156830280f30b4c131808304ca02d403c8d76816b02d413183cd016a020c7388263213608bc20184ae816b001c1318083163d011e5a78bdc8017002c0238d8d1b920c0410c81cd1ad9002e0058dcd008e47ec12680610d36581c0ac8447088235646e3873308b9002e023824d1b92002c8469285035e24ec6ac8013003e32bc18084311b861f5c05a844f1b76168c94c4159849a0cfc6e1966308620a2a023c007205244fc6ac83c11b99002e0059029008d002e0058047211a47ea023cd59049a0bbc0238caf029231046c6404783a2002c49d93fe805b00b4023400b801624ec108400b8422018c6e4824d1b9a084419f8d8d039a35b40ac800b1b06111c6ac8103054611620acc37302b10846126833f069637341a683c11ab20844b3143c1888e09321a6c34b195e36340a48d590602018401c824d067e598c93d9531257d0d2e6578c411b1a0524145d08d1ab109366a18dac841f0abc09341d180c636320c1c0830bb1060604185d480130604004820f0b921b6437286df01060aaca418267069612ac257933d0a8242cc0df86251f5d060625e820e8013083c25e86e50a7a172400486df01060aac2da824d0302060c51c828b146e28ec519848b0bca53240e8832c83070aac0a3834d045d060615585c9049a1b94004853d0556541c9258fc91e9e060c0c08dc50b9a3922145c2ab01061b7ca4189ae841f350c0a3820f03fb350c14540838c22020c28e85ef08020704155832c81074c040418d430a3a051a041cd43055607f4169808306030c046e440838556020c7d58293047611120fec2ab045e11cc28e8391010607f41328ab5078a0f0c2e78abf078232c490a8ab903ba4fe413188191d0229ca1e0cabf2136098c55c8d5103ba0f021e1c2ab15660f0c052909b04c6108a28ed301276e0aac8af4501a6020d4a27bc2ab2c8d13ce7d387a51a5913c6223842f1c8d0deeb8f837b1cd9139687b844725b9137e031935689af159c2b18fd6829b053469644d1a46e5c0a237c12708de38320a1c24102851326072811700d5130e33e806086c716fc5bb41e38b7a2b9a0e5c5910b2a0182074c36303c6071c0e580e903264d1a153c187054e194a1b1d0291002078c133953d268d078e0f081e309921ccc26181cf02d24d1c1b196f28993078499c44c388c612a20f1c1e30e724ce225ec5cf050b00a414244bbaa2e008a186c6cb061912de7878984888b047478144099a86008a1c7ccc31c9a087470643019b1a0874657429385263ada12ac329064e0c0412a82ed1fc90a4e76f821d19cd047667e821d1ea5012e74e94fd19ae086469540318062012a07cd6072aba3f82042c0292299008e25e8f0d004636b47c080851c5e) (ReplayFast.packedGroup 6 0x20f2015c02b00120414041801f0a0211cc0bf85b500a20f641f2800b010a44b42f385e5050a0ffc5da8317015228ca042ca3701420c32028c02b0012041498082ab1e423f44694821d013900ae0048083055600ac0b592b70ad60144042837f0a890146a9891788057020c133800901063ed48bc802b2a624a74980808305560dfc117402b821a45e419d817f0012014404194f505560d4ca27829707d2047c0f09631034e00ac117411f81063ed408f812121a611a461c43e98012020c08684a1069e0dfa1a9c56b021a0aac23384cc8677545c2b7800902fe020c2ea85a7208a0fa2028c083265a15b44b04009a2f205fc02886d90011014615590c3038205fc39685d106760434827958900a107f64f28315133d0436041810d223a15bca2794f50baa169c0fe826707fe3f720fec1fd2602129c1a941918322594a266c08301090436028810d09521402086c17f0ba21724155855b2e5d014604182ab00a100262e883b90c8e043400443ab945a02841d540f981f213322c1cd891b1636546528d670ac60de22c0c083055600522bfc2ab21350efe3908604861f0aac19d9072850b2c14581830f234228120efd1192a5105fe980828503060aac7228d43030630a40418cdb0b4e002c01182ab077e077cb23853700d64b740bf970083bf0aac0ef96730a6e01ac96e817d29cd0efe15583bf2b863484b3985368afb19ec33f8dd680e301c403580a105ad0a1604185d901060a121a7c083069d15de43481b32ca1027604e8abe8ab7020c32186d9021a156a2bac38b246115c609384d705e915a60e880228acf0f7c85684028acb26c42afcabf00ca0d2a23fc5bb2c56424c7fc41a9a09641bc2a8854b169e195c0d4847e805342cc12f4001800200a2153c001054d1196000846481d7000407541eb800207aa26ec00109b900560008014837300040dc4071800201c206cc00101b100de000803681030004040455b800226ba0c3c001030d0a8600082a086ff00041bf4171800205c21b8c00106e1155e00087a68aa7000433c4545800247d22a1c001144914fe0008da28a7b0004634453980023af229bc0011add14d60008d708a630004704452b8002319a02cc00100b114a600093128a3f0004867451d800250d2279c0012b0d13c6000962089cb00048b644d78002319225ec001270112b600095b88957000495c447b8002551223bc001264d117600090d688b300046fa40b7800202da05cc0010171099e0008266888b000443f4441800221f221ec001114910ee00088da88470004475441980022372201c00111b1100600088e287bf000447243cd8002224a1e2c001118d0f0e00088be8783000446043bb800222aa1d5c00111f90e3e00088fe87030004461436d8002225a1b4c00111a90d9e00088fa86bf000444e4355800222a21a6c001123d0d2e000890a868f0004462434580022262197c00112010c5e0008902861f000446b430d80022412181c001122d0c06000891c85df000447742e38002243a16bc00112250b4e00088e085630004473429580022332149c00111210a2e00088f084cb000446f4263800222b2130c0011145094e000889e84a3000444a424d8002229a11ec00111a508ee00089268463000445c421f8002223a108c0011175083600088b683cb000447a41cb8002248a0c9c00111e505ce000892482cf00044884159800222d20aac0011179053600088f88283000449040f380022462076c0011229039e00088a081bb48242d68aa680ff3ff483e407580ea01fa067c32f21ea11da066c34507bd032e33985a080fb019403e40bf840208ba058ccb50482351204ec001118a27c40548ab880fb25cc9d2407b87ce0eac1f7406f817e06d495a406d814a0dda026c47b21dd007e036807b177e013400f89ad091a3c7c96b806f06ce01f4a638bc680fb007c03d8bbf135a01bc1b38a390e3e4f048888317025e2e7a03dcbbf135a013400f873300fa2f1c03d8b270c9659ea03ec9ad00de28e408b84ed03b6261c40d877721f62e3403e8b2704e62d9c16e803c80fb26b403dc2e3007901be026801f1ed501360768bc5003e0134036c01f213501365df848b0fd1007e003804d14720aac00f82b100da2f1c4d68b27258640a41a3406d8a1a059c257401f80da2c9c4d6804d14720aac158890700de065c94b807b00fa2f1c31f801f0d2e43fc399803d0a52019433196032a2e431c1af401f8562241c9d7801f1a7901f6286888d02ce2eb4a798c0520e101be1a393b5178e059c5e2406d809a28e403682b1164e0aac03e806f24560c3c5c6407d964e0c6c5e3406d935a2c9c08c908d1c3d01365938319164e046c0bd83ba807f357c6c98149196500a691581870dd9007e032803c8003093400040058c2e186c20c400184ca09845fe801f000a00040aa82650bb205cc69b82e9299a2f5200fc15518524234abf934b0a92152c130950729065334382870328b64bd43538d7725ce0562002c01f000a0ee40008d430046055403a80dd09ae00a40a4803f071e4e3c2cc80431bd238f413090dc807f055400080290292007c6a1802300ea08bc26b8473000a0ee406e908d00724d1c9a5821f257e01347ed8fd90c020874750938f04c200fc3d9404d9a86008c0aa804d00da055433e80ce80db10bc7e1404d843a421a014c075000a))))) (q (q (q (ReplayFast.packedGroup 6 0x157c0ef8157020e04620abc01f05e625c40f741199656077c2af801f0232055c3b487bb03f60bc455f86f3179107ee59582f70abe04445e18b6b04d652149e78bbb1792127c24b8cec83df0d2c0ec801f05e60bb455f8bc916d6164c9ec41df8abe0482088c5651362044400f834b03ba40249f181df103a06d432c8153022e046451e9531165504461a5801f17922afc14089b08113046419e404782fa2aca014c0bd07b6140c3728029262a35da014c047055e0a9404486470c9e02f401486db0dc205bc1d38417075a4cf460b929b094a07bc08840898dc21b6c01480bd008e193c1e98089182e4d6c1c84089875a16ac327816f26b60e44a448394808f1b8405e8503011205bc5a78573008e07ec1fb92fa8113407c05e83d307b600a4372839102de15cc32a8627095e02249258d78817b1b8417d829701720bec0b783ab169e1b8414b86e507620ecc6368047203e02f4883814708e1046e035811b16450ec604d8d7687571b8417d82970172191c32786e10db61b946bb8fa3182e436217dc02905f6144c370800720f90bee0b78b4f24f20ed482580290a2604a413c4029a136142427f86db0dc2421429d82fb0c9e191c01483b106a60bb4290407980f20eaa0fec07903f9007e03c801e817b01e405e423780f208da01ec0790079137603c84dc8b2f01e45ea441f80f2107a013c079004d036603c80d88b1701e4b0643dd80f20f721f1c07907c504d603c8134820301e4080417180f205c22c4c079266d161603c8e6e8b0301e4a89456d80f258122b5c0792765156e03c90a8887b01e421e455980f2286a2a3c079133d151603c896c8a7f01e459e453780f22712291c07913c5138603c8a60899b01e45bf44b180f22772181c07906050c0603c8300856301e4158423180f208c2253c0791301126e03c8b44892701e45a9449180f2273a247c0791321121e03c893e839701e40e5419380f2064a0b9c07902e5059e03c816688d301e45ad444380f22e6a219c07914a1109e03c89d687d301e45c143c780f2296a1dec07914d10ebe03c8a6686ff01e459a433d80f22792191c07917cd099e03c8c0682b701e45d0409980f22d32014c07925be025404c81cf02b600a413342fb80f21b8427f850902de421429d86db169e49e41d786b3039e056c1f442e3818e484a146c02324be074213ac3bd1f75011e3118047002a5502138c31b165903b629180ec82d318f41468efe829b261421180651525048603a8cf081db008c1908cf0810f0054257403180f2350c076808711060bb4018902f001204f41ca83910942497c86e825908123c4c1e583c72bda0a8c0058433193602e2018c2ed205e220c004813d0ce600c4b9d903d0a8e18c442585af04e1013e176902f04ea220c09e867303c2048402781cf02d205b47a29741067903b617695ed184e032e2578544810f220c04380cb027a102407280650d7e09c407684112a620532138c51b25b607840e7825904cd0536275844317be05f45f040ed839a34a2065c08705da40bc134827305c6053407281db019654c417d806a8197076c16b817105d20c8a043c2ed010e059c17180ed2c8e0394035853f002a13b416b817105d212641384087827a021c5f18be701960dfc5e880e5018e019414081df17d211cc3cb437fab3e2fa414080e481972f9c5f1872503ba2ec4a908c1d16122f4491883510fce0392043c2ed2c8e0394035801500ca021c06580752b8234aa065c72d05da591c1ad811f082e032a043c0e500ca00540438bdf1d362f946408bcc810f019400a81c317c22f3c276808683870a044e68bca82fb124c390859305d20b343b787711086217434586fd1701054603c80150902054484d837f0a1a05f45b98b7522ea27345b78b6d0f1a109c5b2417d80d6045c0ec8065025e070c0be8bd902c213840508468838701ac08b8bdb02c21384038846882fb045c2c98493036d054600a807903b201940a88b7117be2f842c987211b824f620a8c015090201e40ec8065090e04bc0a8806b050a37049268659103a54a45f28ebf17b1054600a81d909da05440be90911d36070c5f2448796e60a045ba415183b205443b6865917ca207410544718a6e002a234c98302a1119e2ac93e30dfa45ca213c5910e42126c213884910be54e4a6944278ec61dcc23881b524310e0e2dd84e3079d0a3e05c800a825702e4052800a802b05bc147842702560e0c00a9002884f0bcc147c42702de0a3c2338f49012e33ea233c16f084e0a3c7a4917d1fe64d1c2b44427aa2e05bc2c08c27182606e409380751dea03ac9ab802286fb0df4035433790960cda07ac3ef0a6a14a407a43e9a6aa099a1f2c0a10e4a15da0cdc7230335075e24681d687b313dc91f4383851e400a187c30f25a90dfe15591d486a701e413342918c6a0a421a7c4f70d690cee84d800880ef0aac03b431789ee2232186c4f7212d0b8627b941e852f13dc82a400189ee0002147d5d300110a1627b872d20a90096258851a80430094010422183a6123a0ebc1d7044106de1708426826f121c950411f82fe447a02ac05521b9043600491a681b3029c06c4105894204da042c067036d020e87b92dd0532539a028c28f09223d4c1c18cfc8057166c322400980120fa42804009aa2e1404004834f260204340158d0908b6008c87b9087085e) (ReplayFast.packedGroup 6 0xb4c1b486fd101648c406d952706a21c4c0578400828f00b424683cc822300b435f811108320f342de87250d86207c42194550785028e2de8139005a07740048f55062a051c7b5814f09a613640d180a31639053e39985bd005a00242bc84d11fa6177c2828409085e111c7e28e4f0c52434a0a3c0090b7a194ca148fda822316f409c802d00123d54088827b18b6051c2c086c92a4904467b581070221051e01681dd2852134201dc50502da00ec0d34139805a04e450f814709d6287c39281dd041615e48ed85e51406459c50941478272287c2de802d0e4a077450b8bd724c615e42688ec7103a207c8ed85e50c6a202c4218a03142627ac2ca8ff9141e09eca939231184e28541a8892d224e283209cc02d0142468409c8b5109b605348484139827200b48d080a10e4a0e940a38b2122c2134c2168576828f00b418984ed229104e601691a101421c945a080c709da594207ac12701e900ee265803b07d902ae27586d7130900b60558139151a00b416a82d90cd256c209cc139004e01d209cc493028e2d5c09c85bd001234b2055ca8d015600b20a3ca8d005a0054055d47712fd00b6016849300122a3485381f9227e40a40f98011015609ec2c98f53029e16f40a38d7a829f01dc7fb84471cd502ae0169029227e07e4546807b09260f7c004801516ae25fc2de80650155051e0998b56805b00b4678813987be25fc0328a8c805b04e4016935282733dac2374125805a33c208dc2e10a1e0c5c355803723de0f9a088c0eb1a5903d62c582f508d102ce059909a817b309c5ca40b3a4ce421405e8041016613f4285839305e6049c0f487392586127c0cc81d1097502f602080b309fa142c1c982f3024e4214961951700ea01040118147272e03d49ab40b3aba6545c842869100820bcc9619267017a0aac0f48739016606ec084905106925cd2059c2ab024e146405c9051097202ca07ac0eb06e20c7409040bd80b2039403a82f3008233f405e8ac906362a1205ec0bd06fe0c6c19140bda6d2044418d8b2280f700b403a4047877202e46ff4041a816421403d850d024e011c19d8c6d00460104288828e808331b4023833b008203d482880bd109503d628692c92ac6582a020cc6d00f614340938047067602e402080228167356c2888022808f07a40238c412135011e02384a3093a01ec286872b0a82055c27f84d3067614340938e5101ca01ac39592d50dce0d0c35080b30c7a2cc45978161087d02ce13d83111721011e03d850d024e01ac23d872b0a82055c07284ff038602cc24f804725ba0ce41c24047803e2ebc023832e816701ac13792dd16462ea45d380b3232620dc3188b87038e4312059c11b175259fc5d3407b8676558c286940b24ce02e4059816f05f601ec636905081db4d241b240b3a816001c059407b8a1a01ac07281170c6a56848468e1f00f603b40b38151007903b607281170e421494177817d153101ee16b815100c1018e33b938305d2053a024c3e905ba148a017c24d05ba0792016c93b005a018c013802f0a020bfc1008f070af900c61d780a1039500be01380630d360c8402d802d00c2073409280ed06f608646f9402d80c600bc0fb854b039a121428f813906a644042a9804903c25be2013c0272602018c018838d005a24ec9ad854d00f60fac1f781cd0a3e578ca48407b839a4d6c2a5802f05420e34018802d00c60d4c28f82012202078415b8552805b4c041ce802d07dd009e03d930100620e349ad854b004e519407a83ef012207842ab8175076d009e980893b004e4d6c2a6838d004600c4239802d038605742238e4e82bb134c011803d00b616f40b881a102b9070e031909a82bb057411e41a1807a1c94848809f01424ccc4fa83d915a505c601e81e302bb0744281851f083903661ae90ba812b092c1a9407b8aea0d4a018c063260207241c5838d00f600c419b908d0dd900c6b2393010016008c0168095006241441e5836f005208d2018c05b006202ce39696472136047a018c473005205bc84d90c3038212a42408e2d07fa00c406c40959f663834235806a80f74c040e4838d071611cc1a9923100f6107c93380951ed60394092841100d6045c7254095a4ce002c02d80d9012a016c93380d901ca147c24281e1034205b40598f231e4a3c840b885970386156a06cc58915860f149998ac081670394174907d17c20b5c5e78719266501ee0e4909b00f5025603880e500d60ba406c8f2480f700b428d92db04f100de27b81e10e5a0a1401b831728721f3cb8982052e6a0574008801b0122025491392eb02520d6c9ce8b98806f0a14b2381e109ee00a418694e50d560de41be80370166065c03d8c6128bd0df600a83d91d4a0ab48f7437989ee47aca7282850e5a0784a4a820503490cee155833a869714a4a51808085e30bc423442f79cf23c541bc8f1a85e3108c5ab8fbd16810ace11885bd02a90abe00390cc852f250c2de848684d70d540fdc5bd087907be09085bd003d077e1e680a11259055e284837c824304444d84119818e419c897411182222f0c039811908e604448428bc28233157c0908119171e157c0888bc30556055c08381df02d606ec0f7836105662ec435c91b120b107be0888bc3037607a460d90bd08c253cc5d88349195a4b7caf5923483bf157c0ab810719fa2cac18c8a3c8233)) (q (ReplayFast.packedGroup 6 0xcec022805b000601040599057285e09ec31c898500a6000c0208469016609ec0168409139a45d41a08b4116921e34090405b8006415c02080b30ca604d47ed40458676000c02080b3008a03d400180410166194c02d94292d21016e204833f000601040598653130a049c0a6947709be551a022c003008701040598653066100ee32e8479288900b600180b3005a134c9338002805b09ec15883c30b2600b4001804108461c742de9755079a20fc41d90850da611cc37c86fb053900b61e1827b0562164c001873904f60104211802d04ca458c2b8402d8562000c02084230b76426c16a8607108220fc42b883b0d8218e454840058cbe0b7c00240218b2603da002c5932bd1000e1a98003056200b401e800506fe008413d801508d24074253402180060ac4016867700750016001802d0562001429f802104f600ee253803d03ba15b403e4021856200f400a8469094e1c7c032848d26650016001803d056200b4002827b002a11a4253871f015201942ac8ccf046e0214b25801f2a4e126a002c003056200b433b80052a4e48c48b3849b0b0a0d4404c865d282e2074405840708a10016001803d056200b400f953507e9000e016803b002a09ec0368021079a4e9440f8843000a000c1b483c3013e03aa001c0050076005413d802d00420f349d2881f108620643fd90690932076c00185bf04ca0c942f3824f29a602bc16991a323c644a406494d7044a011421b8ba30875001601d801504f600b401083cd274a207c42188190ff641a440e880b1042126400185bf04ca1114220806d0b6e16e439284010a7a04c432e93e706a2010c02d8369064a179c1f980d529a600142c686a110520d5c17087ed23c603248f2826310e60e8202dc3c3225e48c4169402180da00ec00a827b000600b400481dd00422d0ca94854f103a207c405875f00b60f8c4af80a312fa25ec2fd827b0cba03ac08d806f03be038a02dc02d007600540108b432a522074405806d04f6019c140805d150e2a249f38351246200ec00a8b4300da016ca9684dc80bb00ec00a802d00422d0c2a780032a52207c3af8009242212a4035402180da00ec00a827b000616fc2dc802d089e021ca94854f1032207c3fd875f108602ac033828100ba2a140578a87252a4844a6a83f127f608fc93f87e1004207e475d8fab1cf502be0579527150502be01d8015001213741ad811b04ba4dac2798d768157153c13d895f014625eca9380ea8147077489b8946810f00ec00a8ce880db00ec00a8ce90076005413d802d00da0f340ed93a50ace207c42180870156475c1a8838701461062055c06d0076005413d802d079a4e9440e865903b6100409893a102a659cc26b40878076005413d802d079a4e9440f8843010e12a4051c3530786027ea93912f05a501b601d801504f6000c0168123048201ec67e406b813e09046bc807b03f23eac67e8f3d1ea63ba473f403b800601ac016803b07ba108c3928985235a019c120807519f900ee035802d08460774392806d0416476c57a8985091a00ec5a880a31682549c9188b4906a2101c63740a388460534999403b80d6108c001946b027200b4004803a80db01ac211800328d604e401681dd0e4a00245a58985015612348ed8af50077459c5a082f103ce027c1cb803a800700b4035806d0846077400180a30a9e1ff457a8b411666459c5a540a380da01ac4c2848d005901b600184d303fd000e035802d00da3b1c00180a3002a04842ca8a928147000c016806d0b023b1a001c02d00da082c40f88432c9a17942ef86fb0dfa077439291db000601ac05180af002a09ec7fc8a85005a01b4105881f108601ac00181dd0e4a476cb2686fd0df6177c2f280a3015e005413d8ff9150e00b403681dd0e4a082c8ed80a31d8e00247e98fcd06a6009c696923107fe0e241ed8023001635dc7748c371d3d02be3928af516822ce48b395272462036c5a88b4906a23a1c594839703625752051c02d00da59342f281dd0e4a082c8ed806b014609ec00a8af51682549c25b40a3805a01b4105881f108619dc7fc8d6280db01ac0168423002a09ec245802d00d601b2001c02d00d6000c211801504f6122c016806b000601b6211801504f6533c2c983c2801b00dc8bb40038e4a0774105964d1d8e029480d881d1032206c41291db0dfa1bec2f285e30bc259443e488110f421fcc0d981b50182030c00183cf07a20ccc2b180af014612d41d18f770fe21d14036878704da058c006861e81470ccc05183a31eee1d142078786815f07b412240a3881a102c3a1400d8666028c036824503da0be4006842f088e03f2051c7f1074610bc25a406d8f3e08a4122406b805a1c9412385bd014602bc0ee81110416455cb268ec709a2207440d881f23b60c5437e85e50bc617842b086590f7a1e843f9884300d60294036901101820ccc12281ed04521e7431b882880d701ac4448af1163609c40f080db150a1c4c7fc812d04f63dac66780e505aa2c44b44930b0571044635f8b32815f0f3401680a304ca1234277824704c616f4a19899b225a533c40e881f08761bf42f285e70f7a210c169836901b6078438983c3025a3fe413d8f6b199e0f3416a840304365092051c5bd005a091c35f800902223d5418a80a304c610ec0f08147015e076c1e640afa7c61ff4ba894c9103a) (ReplayFast.packedGroup 6 0xee42fd800b2aca008e01a80b68043003400ec3b90255003621e802304c21c94006821f003a039caf9881f108620643e4824706aa136c0b08015049a122c022836d0d520c4ca5482fd047e0082022c02304c210f4006821f048e0d54392801d01ce57cc40d877709b605842a1909f00060054126848b103a215c00492d504e618d412880ef05be0a4a016d52706a5008e006821f003a039c0b0843d008202cc1aa826b049a1c7418f84e7187e483c4358857210a499c23984070c72094c04983450b221a0caf740219ff20a4a00ec01d07c20074020800d043e039405c826b0306029c21e80b3049a0a4c2c98ddc803b003410f843d04c2150c276801d004203941b180150526164c1264021803a00242818358803b003410f8261087a091c1aa400d805a0114010800d06aa008c1308009003a000c21e826b0e660d4c029881b0c7e13ac02d850501ca50cc22a84750bca094c082835e80b73fd49b782cb2d99014e41d87a1005a0084006826b06aa0074001831b00460984121822525ee0db435286d080430114010801506a900860fd80e7003a000c31f802304c213643518045005a10f439286cd2e0621bc43681ab10421f44421852f224a11cc202805304a60aec0104053804611d41304045803a000c011804504c100b60118261003a000c01683550372011600d824c805b00b44238821004610f41308725010e008c23b8260805b1afc1a2843d04d6515414940238166010400e865300060d54126863b087a45e4933850b2cd6039200ec023000209ac1aa9531049a10f41498593000e426c130824d087a122c27594ce8003078418b850f09ee0b84b23872d0c9e0ab400091eb2c62069ca8f905f06a6037405680d70039008e072843d004601041aa81bb2a625684073824d05260d4c2c986030a420d7a011c43d01ca098439285bf09d2008c1aa9531049a18e424581450a5e1bec40d883b1521008e21e8725002a59cc126848b0a5e3d7414940219c2a0d7a00dc63d0cee122c029801b0042008c202841b008a016c02e84912a52207442b802c80bb18f400d80210046101433b80530836011492b405ba4ae094a022c287051259cc1cd40238042122c3918023008a077404295290a66405426a8426808b006c129843d0046008433b852d0952014c089800909161c8c31e8287008a492442e880f24aa039c02e865306aa3fbc0a585bb0a0a0392022c2e50525008e01086770a5a006c029848b0c7a207442b805b008a094c64b82d50045016e00d863d092201bc64b404583ba008400d8053091614b431e867700460b549c5802dab4e1a22011c4a902260a1cb2386530445008600d8053008a18f4143853112724e2c17280f680370114245852d0c7a19dc010801b043e121ca94881d1032215c3fd802d125e19cc09e9251200e0d442579295296a24da00dc02100ce014c29686770112006c9289007095e0e24011843100f9006e33b82870a5a014c08980670042022400d800900b60a1c85281f907b2002c011851101c9016e245863d050e3bfc2569673282e207440f8857108600b402d91f68037061c036827f04fa19ac009801b082a01ac236408980ce14b4004922b030e4b52010c067004202240008507245502260338021080a01f6142808903ba01f4213854709aa50dc90b88508113122c391836d01ce059426a86a9096a204440c852e80fb59cc24587230c7a0774a9295290826163c2c6881d1032207c40288571022210c8fb805d0df21bf432d84d5096a12cc3048449286e06cc2ce8881019e5942010c06700a60114245863d050e087c2439529103a215c016892f00fa21d481782d500421a2203ec52d001253ac96a82830a0604ac2644067808a18f404c80851036207c41d884300ce250cba7848680cf01f40338631050e21d404c8085103a201420286770ca6014c089848b0a5a18f41ae84d30a0a112400480e51faa3f6c25c827480cf18f42458099010a207442b8677050e194c02981131dfe05a4144926b0d12019c04440998c7a0d5404c881b103e20ec421974f087902661aa84eb091659ba03ec677050e194c029811309161c8c296863d00da01f416d80ef10ba20840428355010f13ac297408589160774a949693067901f6128848f132a13ac826406da4a2401c035c4af004e0e24146405380a601b41aa806b0c7a122c391843d0a5e206c68d881e80db18f4245806b03ba214440e8857005a01b42478053100a112c20282870cee194c728812700fa401c074925080fb01b40ee806b0c7a12440cd806f85ca00f2036c06b209a18f4245806b03ba214440e88050896101442b802d10321fec143867700a614b44ca806d13a6066c172967c80db401c339813d24a212bca5a84ce80d718f4029848b09d60d5419e952500cf164c4ae4053808a122c31e805309aa0174243821f2a4a164c494405d850a039c21395250b262552029c04509161c8c31e82870cee14bc40e881f100a1d7c226844b080a014a02dc6fd091e2e044a44053867e14b4004805b169e014c80a805d01ca019c09483b5060e067482d40679c92120c0d4836e80a70cfc2968009043e049c7248e4f095e014c70f94d5126d0176b39850f07b23c8405a8e4a80b739447ea8127069e143cae680e480a712a40139440808b0a1c0bd812708f900b616d80ee8007))) (q (q (ReplayFast.packedGroup 6 0x54a440f88430c0e3dac080403386763c4a007c7210c724f949014009801215fc00481e90e724ce47d5800f2136310415e800700be000c014c2910052050c77b823f1d6100a61488d7f0532353a00cc07b045d00267d580091aee003e03d8d430aae04249a6835304b6003c0f081e9065614a4163828d045d003e03d8109045e41142a4911306a64d3401a85571a86003c00c8029032a1392014c25904b6073c1ea8055027a309c94f401987ce02dc05c808d2c59003e0078d4306a6096c12c8019005202441ed8557006a411423280530a96078402b82ea8053006461b8d768033002402085a70ade060200bc3650005003e00b8c41006600641a9825904b6005c0bf909b211a44fc2b9934d250a0a940078011006e00a484d80390e5a1ea48f5857b2b120daa01cd6c9272a084a014c0290a3500de84d907d034e09e438280ba806706bc00b401981661ccc00b816f06a6096c0bf8c3700f606bc846913f269a31049428d4301e254c4b5f8013019a002c1198411029200cc01f82411c3d005e03d803903e6001c0fb854b0046013c1a9825b02fe30dcb5f909b008e0cb40de805d002a33ec163830b002e006401b83b506ca146c07c405d801605fc02f805b00ba047c038817f19fe165c4d492f70a2e376a02ec17f0cfa0ba46bd85392b95016e7a9811d0985011e01c81f3000e008c61b817f2d7e017c0fb854b0a92013c1a982590e0a0cac0238207021603b416740478e5a1ccc19580231a8605fc61b821307aa005c93c83b525ee120402383c90cfa33fa01cc023009e0d4c12c825b1a8630dc0078011002600e402d832906561ccc02e90cd04260d942a892f9031101760bf96bf06a6002c02e836504e61c242628179098230c202ec0670005016e01c80130022003c011835304b2096c0bf8c370016016c104805d03ea152c03482c31fe20ed419384c7039d01a6001835304b65afc1638067a8ee0b9a02ec03900220d940f882c906d5016e866821306ca15442c38b9520820ed2011c0910045013e03d805b045e07847b5909b00ba4d1c9a585490a9612a4800804f07a9017602d81e12136591c88481a680b707841a9825b02120ca415782c5205208140cf4053ac5a119201bc733280a02f2005c00b01c900ce73384291c710086010803701fe00cc0f081971ed601fc1b0819d09520d4c0819305053e440404785dd0e2500de8228035214e152413980370a520c1427984e504260c2c045870d008b097c1a94037a14e4d341b282770212426c13990450a9a152c01a802106ba54c483e870306a648a41158c9b027612a2010c02102d602342794021821208bc01081e12789008608480be803709cc0014001801a000419e80210036121c18f8037008a109c3518161031602cc3be852310de149a022c00b01ca0f8401bc001067a006c243800d015212c200dc03700020cf400580e500361ccca988003008a1a8c2138505034641f2022c001067a0c6c258871f001a077401086d1240e21ba00dc001067a00dc258800d03ba008400580e50a46006c001804503fa09cc2478d4705be00f2022c5230c7200340ee94bb0d461a9421385470a0a568c1ae82a71ec900de005905701c90086000833d09d655bc2584001808212c400084ed09aa121c14284268003002c072800d008212c40ee80150a4615ac428801b103a206c00188570eee008400084868043003402084b103ba02848a0854704e60c3c247863500a600f2005c00d0772002c0528021096200dc19e84e9008a0a3a029c2df01dd011600684b103ba59cc39680150a4615ac39188510036048cb28881d000606d43de8857273a00f4247865f04364e4201bc00d0016008425881dd014a08e427785c106ee206c06280c70fe61514acb85368043003400580a5077201040c1833d0b82008424380b923a5008600580b30a46010419e85c1001a02940dd842709c61a8c31c8a9110d621bc40587d10fee00842489421003e1e349f785368043197423c9670803b1c7427d831f086a211c43791508017003400e83b9001601040c18045004219dc2df803700a6000c020895d0b2618f47fb405387720084022800b008206ec4ed800d2b420d4c4ae83990a42272201bc73920fa001c020865280170d4c005804513c20a144ea80210b7e003405289571ff20e6442389c30ec2038403489ab006e0ffa022c0210b7e0034052800b008a06ec4ab8ff9107e1e8441d8053133a0c5427a91c480a74bdc1128244808b00842df804500a6138c351805b0c722a4443688431ff22542029c04500421c842df800b13aa270470a8955108220fc2c98857107613d431c93dd152201cc360404587721afc0c180210b7e01144aa85931fad01161dc802100160d4c022895708fe0c5418d899d000609cc290404586a6003405280452c5621bc3fb920b070501161a983b90636000cad085208043002c1dc8353004201144ef81bb13b2014c18a831b1342000c139805b0a42271a02dc71d0b7e0f5a029c3b90d7e060c2df8f54808b002c010871d0b7e0034052953100060c6c12487a310da509a010c021016600544f0402193ce01044ef400b801a02941a98021001a077400580530471002e0108045001a14b400585bf241a00244e4967302123c92029c5bf10361fcc005852d0012077427784d11fa60f4422381ac808b) (ReplayFast.packedGroup 6 0x614032802b0005003e00681d3005e02cc02083530496001400984730e42003c11e804315b2028414381170cba04c4ad086a7154640ec951804d08561da48ca87bb100e0c4c07d400f8e42074c2c982e9022e003c09b80f3030a019400182ed0249003e17485930e42074c0db813716f900360178041000a11cc006800100160754390926709a613f400789d312ba276c2c981610036427c016401b8ef21dd440588571022599487c8823132a0b9400d89a2801f0004006831f031e25544e585930cba003a017c0b300820d4c009802f001a00044f3800b08b207540c787cb13b2459c4e3402f81660104009802f04760dd42b8402f816601842398185005b0dd40014017800a004c013837308e6005c02080b300e6426c0168061075e29ac2de8038805b02cc0208353049600b401e892913ee010c50090b90076568431c85bd10a6216c4f68c3d0f76210c92e8e150fdd00b6020802f005a250c14b8038805f0acc01c8154805b010403281d9005a0f1c1de865d02621c6c9e9402d83b2019405980412172164c8ba86f327b2000cad08a22805300040328230802f004c49e8013041a13840028a5913f6009c032917514c6005c0928cfd05e6005408a8002802f004c27089fb05aa005453285bd006500160098473094212740028017005213841068a63012a28244fd89cd2a4e293a014c47306e6004c250849d000a005c01681eb06a600a401e83af086637b41184029805227d4529828102b100a69f1881f0ebe20643fd881d0f72092c22780090ffa00a403083bb252a53549fd829b1e62000c44189ec80534f8c40f875f226e0b8c10840178002005c49e89412a4e14c44949137126d001624e84a1002611cc2a18005001a028401489df12ae000400683532a4e04644e14029801a0284000800900461c9427681910aee0c640638003110600a41a995270096114c16f898c80530d4ca938950800b12742a184a1002611cc002802f00521c8c08b84ed10a2207440f865910ae210c212803107ca0f04278859328c2088434582410dfa0efa018c03d059a064a014c0610052012401881d6805f002444183f9000500a60308725022e13b4680881d0cb20f94017842103c9001624e84a1004e11cc08b802900120c640018883000a018422e97210057001c092400586a6002418c800311060c7c189833b00c600ac09784210ed21dc43dd885d26ce09a4002844304ce0afc11692d50cde0eb2002c65f000a4084573839f155500ae54e828b16c6133403285930042013a014c49d022e00a400980351c1a4d242ab833b1e125afc6c380a1211a04cc015403586520c9c99c8e1e80531274250800905aa48cc03197212705008e2768022802f24ac243800d0a9e24f2009c0292a62001c84d84af0052001c83e87070e06426c01a9531050e0784009800906e600dc0228017034a067c0e784a9211a0a8c9199259266a118c22f807f013618cc96c83b906a601ec004824b01a6350c2ae804700a233f402d8f531b0e16c469f40518676002402886a70d8e337c31c806080a30cec0048cf100a2090401982f680a308542c1404786763bfc02382031e69011e19d80090d4e01440238ddf04823fda028cf591e96047415a8e84808f0c54023821d0d3d011e19d8054802f00a4003907d0e0a54c40098009038a05acb0982d10a9604fc9a592bd002d011601b8029000e41f43838009008900de014803524860d4a014c0350006078419d913f03ea4d1c2a5854d006e44841d490e70052017a008c01106a500d600f835280270d4c0099646804b00249fa402380024524006401f806a002400f80810e1a02e42948011008e008c956807b06760e441f3805300a2116c012934d28c5007e95681090aae00d400490a7269a007c83e80170e0e30e408785688047155c01a846500460f6c02b81f72c5a152c53f405780460f6c232855700120364332405380221274028850b001212ac25e852b294630e2028c0090695012e00680011386271c0ee84670b262542023c1090031004600886770026426c06540138676001c0848c41205207cc0018d771dea004c12b82c104a9007e12b9045011e00846dc801e805705042de8300803f00242a581f103190046023801f00f600440038d43188240a400181f303ea309c2aa80508023545c00480470e660cb40df96771ed600442ab80210a6a00acb038b95002d00ae9a6801180ae15cc029801f00f6011c025833b1a3a02cc1a981f7227e095c008802b0fb210e408684bf00b2057a02bc01f00f6011c025873301664cea02acfdb048232e2029c01f00f6011c19d8d1d0e660cb40e083530e660024332825f2c921cec2fc96cc809f0cec058404b867617aca4c82412b01005e1138016808f011c0838047003e350c81480071882020c001404780c2002403d804a806f008460d401f80f6007c0598037008207bc0198060806f007c020812103de02cc030807b0071007e01b8047037254c4090800306360d4c12581ef0676002403d8d43214e007c03b8f5319fa3a0c7748da4808f00dc00a8075013a04840f7801f00730cec0048007007100de19d800900f600dc0f78121003e001c030803980060c6cb53403780f60cec0048061009604240038c411aee07cc0088132803f01ec0f7803303de01ec00f822f08e60d1c84d8ab9013a)) (q (ReplayFast.packedGroup 4 0x40028177000e1cccb038d390e660cb40de8cfb061255fc6a18c30800f000400a87330042000c29680050026002401386950d1e0cb40df9677000e145424a950f041e0cec0048d4307de115c00582170a7200fa003d2f72b46467c24485b28003000c296800509520054001801308e614c41a98025001a4fe4275871f10361ddc41d800f007a00040038231086600a49994007863e001a007c5bd24e21ff41b391a114550036298800f0e4a4f8c40f875f002e00341898ab1134642741c74017940205544a191ab14a9003e1de817302b613b405083132951003639284ed1a024524011881b071e045c64f4007a83a045c87d8078800711cc00b800d000e0c0401e80a10006000427c831f022e037a003c027001e000c2de80390065000e00d8017001a0d4c013801d014200ac001801f000d00ae1a980270632002400f8cf2800f00240038214803b0d3400a8140801f006c00b800d00c21474007801515cd006e33b8017001a0014254400f8b7a0d4c14a80a1003a063c3e58ac315b6459c566400d800a004c013802f001a003c18f801b0b7a00ac021802d063e30ec8c680d0805b1c6ca3494c1078209cc1c0402b8b7a164c17486390551006e38d81d3007a045c31c82e919fa4a8c0328302801f0034017804108e6003c01e817305d2) (q (ReplayFast.packedGroup 1 0xc29684a900020054001852d000a004c00380090a361454ad1919f08360f4cabf85688013001c0008005002605dc00482f3024e0fec04b8c308013) (ReplayFast.packedGroup 0 0x3002201ec00083348007004400c8001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30753 : (runProg 6 (evenMask 217) (s30753,get4 s30753 0) p30753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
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
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h42 h76 h82 h84 h86 h88 h94 h96 h104 h106 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s30753 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3686,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z938,(R Z5072 u84 84),Z938,Z938⟩,⟨(R Z2028 u104 104),Z5865,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2870,(R Z7096 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4073 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1285 u81 81),(R Z5223 u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2249,(R (R Z6636 u40 40) u104 104),Z2249,Z2249⟩,⟨Z3091,(R (R Z7350 u94 94) u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z437 65),Z4859,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1491,Z5464,Z1491,Z1491⟩,⟨Z2378,(R Z6835 u94 94),Z2378,Z2378⟩,⟨(R u63 Z3247 63),(R Z7633 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z690,(R Z4976 u76 76),Z690,Z690⟩,⟨Z1833,Z5648,Z1833,Z1833⟩,⟨(R u113 Z2632 113),Z6961,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z992 u18 18) u24 24),Z5118,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u42 Z2137 42),(R (R Z6076 u40 40) u104 104),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u113 Z2940 113),(R Z7122 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4746 u76 76),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1318,(R Z5245 u84 84),Z1318,Z1318⟩,⟨Z2276,Z6713,Z2276,Z2276⟩,⟨Z3124,(R (R Z7382 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z502,Z4900,Z502,Z502⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5531,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6856 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z7669 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z719,(R Z5000 u76 76),Z719,Z719⟩,⟨Z1896,Z5706,Z1896,Z1896⟩,⟨(R u49 Z2719 49),(R Z6988 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3528,Z7768,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3828,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1096 22),Z5159,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u42 Z2153 42),Z6320,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z2987,(R (R Z7145 u40 40) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z302 15),(R Z4771 u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1371,(R Z5277 u84 84),Z1371,Z1371⟩,⟨Z2330,Z6738,Z2330,Z2330⟩,⟨Z3184,(R Z7440 u94 94),Z3184,Z3184⟩⟩,⟨⟨Z568,(R Z4919 u76 76),Z568,Z568⟩,⟨(R u42 Z1723 42),Z5565,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2504 u104 104),Z6879,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3324,(R (R Z7694 u94 94) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z744 79),(R Z5031 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1932,Z5784,Z1932,Z1932⟩,⟨(R u22 Z2773 22),Z7011,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3579,(R (R Z7819 u40 40) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z153,Z3866,Z153,Z153⟩,⟨(R u96 (R u88 Z1216 88) 96),Z5187,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2223,(R (R Z6544 u40 40) u104 104),Z2223,Z2223⟩,⟨(R u63 Z3037 63),Z7165,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4818,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1404,(R Z5306 u84 84),Z1404,Z1404⟩,⟨(R u42 Z2355 42),Z6781,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3215,(R (R Z7472 u40 40) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z622 15),(R Z4953 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1799,Z5589,Z1799,Z1799⟩,⟨(R u49 Z2543 49),(R Z6898 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R Z7726 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z5053 u76 76),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1968,Z5812,Z1968,Z1968⟩,⟨(R u63 Z2808 63),Z7036,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3642,(R Z7837 u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z961,Z5098,Z961,Z961⟩,⟨(R u42 Z2086 42),Z5871,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7107 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z4387,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1291,(R Z5229 u84 84),Z1291,Z1291⟩,⟨(R u42 Z2253 42),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3095,(R (R Z7355 u40 40) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z447 65),Z4866,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5480,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2388,Z6839,Z2388,Z2388⟩,⟨(R u127 Z3251 127),(R Z7641 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z694,(R Z4981 u76 76),Z694,Z694⟩,⟨Z1846,Z5667,Z1846,Z1846⟩,⟨(R u113 Z2636 113),Z6972,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,Z7755,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,Z5129,Z1049,Z1049⟩,⟨(R u42 Z2141 42),Z6100,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u113 Z2952 113),(R Z7126 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z275,(R Z4750 u76 76),Z275,Z275⟩,⟨(R u82 Z1328 82),(R Z5250 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6721,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3140 63),Z7391,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4904 u76 76) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5549,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6865 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),Z7674,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z5015 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1901,Z5756,Z1901,Z1901⟩,⟨(R u113 Z2733 113),Z6992,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3540,(R (R Z7781 u40 40) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),Z5163,(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨(R u42 Z2157 42),Z6448,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z3002,(R (R Z7153 u40 40) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z320 15),(R Z4778 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1382,(R Z5284 u84 84),Z1382,Z1382⟩,⟨Z2342,Z6744,Z2342,Z2342⟩,⟨Z3196,Z7445,Z3196,Z3196⟩⟩,⟨⟨Z579,(R (R Z4924 u76 76) u84 84),Z579,Z579⟩,⟨(R Z1760 u106 106),Z5576,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2525 113),Z6883,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R (R Z7702 u94 94) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z750 79),(R Z5035 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1942,Z5788,Z1942,Z1942⟩,⟨Z2787,(R (R (R Z7019 u40 40) u104 104) u116 116),Z2787,Z2787⟩,⟨Z3589,(R (R Z7823 u40 40) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z160,Z3875,Z160,Z160⟩,⟨Z1235,Z5191,Z1235,Z1235⟩,⟨Z2236,Z6568,Z2236,Z2236⟩,⟨(R u127 Z3051 127),Z7169,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4824,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1414,(R Z5310 u84 84),Z1414,Z1414⟩,⟨(R u42 Z2359 42),Z6788,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R Z3226 u94 94),Z7481,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4960 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1812,Z5615,Z1812,Z1812⟩,⟨(R u49 Z2549 49),(R Z6921 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,(R (R Z7731 u94 94) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5058 u84 84),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1972 u104 104),Z5816,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z7061 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3656,Z7845,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z5106,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2102,(R (R Z6003 u40 40) u104 104),Z2102,Z2102⟩,⟨(R u88 Z2900 88),Z7114,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4734 u76 76) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1298,(R Z5233 u84 84),Z1298,Z1298⟩,⟨(R u42 Z2257 42),(R (R Z6651 u40 40) u104 104),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3107,Z7360,Z3107,Z3107⟩⟩,⟨⟨Z455,Z4873,Z455,Z455⟩,⟨Z1506,Z5512,Z1506,Z1506⟩,⟨(R Z2395 u106 106),Z6843,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3257 127),Z7647,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z702,(R Z4988 u76 76),Z702,Z702⟩,⟨(R (R Z1867 u104 104) u116 116),Z5678,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2664,Z6977,Z2664,Z2664⟩,⟨Z3503,Z7759,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5148,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u42 Z2145 42),(R (R Z6144 u40 40) u104 104),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u113 Z2958 113),Z7131,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z288,Z4758,Z288,Z288⟩,⟨(R Z1337 u94 94),(R Z5257 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2295,Z6726,Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R Z7412 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4909 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5554,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2476 u40 40),Z6869,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3296 127),(R Z7685 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5020 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1919,Z5760,Z1919,Z1919⟩,⟨(R u113 Z2744 113),Z6996,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3555,(R Z7795 u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),Z5169,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2210,(R Z6496 u94 94),Z2210,Z2210⟩,⟨(R Z3012 u106 106),(R (R Z7157 u40 40) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4782 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1392 u95 95),(R Z5290 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2347,Z6764,Z2347,Z2347⟩,⟨Z3200,Z7449,Z3200,Z3200⟩⟩,⟨⟨Z586,(R (R Z4929 u76 76) u84 84),Z586,Z586⟩,⟨Z1765,Z5580,Z1765,Z1765⟩,⟨(R u113 Z2530 113),Z6889,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R (R (R Z7714 u40 40) u94 94) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z758,(R Z5045 u76 76),Z758,Z758⟩,⟨(R Z1950 u40 40),Z5795,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2796,Z7027,Z2796,Z2796⟩,⟨Z3613,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z166,Z3879,Z166,Z166⟩,⟨Z1260,(R Z5210 u84 84),Z1260,Z1260⟩,⟨Z2241,Z6600,Z2241,Z2241⟩,⟨(R u127 Z3062 127),(R Z7304 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4834,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u96 Z1427 96),Z5422,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2363,(R (R Z6822 u40 40) u104 104),Z2363,Z2363⟩,⟨(R u63 Z3232 63),Z7577,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4965 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1817,Z5621,Z1817,Z1817⟩,⟨(R u113 Z2575 113),(R Z6929 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3437,Z7739,Z3437,Z3437⟩⟩,⟨⟨(R u82 Z910 82),(R Z5063 u84 84),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1977,Z5835,Z1977,Z1977⟩,⟨(R u127 Z2841 127),(R Z7065 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3670,(R Z7849 u116 116),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z5111,Z979,Z979⟩,⟨(R Z2131 u106 106),Z6028,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2927 49),(R Z7118 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4741 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1307,(R Z5238 u84 84),Z1307,Z1307⟩,⟨Z2261,Z6668,Z2261,Z2261⟩,⟨(R Z3119 u116 116),(R (R Z7370 u40 40) u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u42 Z475 42),Z4893,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u22 Z1517 22),Z5522,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R Z2399 u106 106),(R (R Z6849 u40 40) u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3264,(R (R Z7653 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z710,(R Z4993 u76 76),Z710,Z710⟩,⟨Z1873,Z5701,Z1873,Z1873⟩,⟨Z2670,(R Z6982 u94 94),Z2670,Z2670⟩,⟨Z3512,(R Z7763 u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3813,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1075 u81 81),Z5154,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u42 Z2149 42),Z6272,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u42 Z2977 42),Z7135,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R Z297 u86 86),Z4765,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1364,(R Z5273 u84 84),Z1364,Z1364⟩,⟨Z2326,Z6730,Z2326,Z2326⟩,⟨(R u127 Z3165 127),Z7429,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4915 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5558,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2492,(R Z6875 u116 116),Z2492,Z2492⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7689 u94 94),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z5025 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1924,Z5777,Z1924,Z1924⟩,⟨(R u22 Z2766 22),Z7000,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3566,(R (R Z7801 u40 40) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,⟨(R u88 Z1161 88),Z5179,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2215,(R Z6516 u94 94),Z2215,Z2215⟩,⟨(R Z3017 u106 106),Z7161,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4813,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1397,(R Z5302 u84 84),Z1397,Z1397⟩,⟨Z2351,Z6774,Z2351,Z2351⟩,⟨Z3208,(R (R Z7461 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z590,(R (R Z4934 u76 76) u84 84),Z590,Z590⟩,⟨Z1789,Z5584,Z1789,Z1789⟩,⟨(R u113 Z2537 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,(R Z7722 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z763 15),(R Z5049 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1958,Z5808,Z1958,Z1958⟩,⟨(R Z2803 u86 86),(R Z7031 u116 116),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3635,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3885,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1268,(R Z5219 u84 84),Z1268,Z1268⟩,⟨(R u42 Z2245 42),Z6628,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3080,Z7341,Z3080,Z3080⟩⟩,⟨⟨(R u1 Z415 1),Z4840,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,Z5441,Z1452,Z1452⟩,⟨(R u42 Z2367 42),(R Z6829 u94 94),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3237 63),(R Z7587 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z669,(R Z4970 u76 76),Z669,Z669⟩,⟨Z1822,Z5626,Z1822,Z1822⟩,⟨(R u49 Z2597 49),Z6941,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3454,Z7746,Z3454,Z3454⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5068 u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z2016,Z5857,Z2016,Z2016⟩,⟨(R u127 Z2850 127),(R (R Z7075 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,Z5088,Z940,Z940⟩,⟨Z2029,Z5868,Z2029,Z2029⟩,⟨(R Z2880 u40 40),Z7097,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z194,(R Z4220 u84 84),Z194,Z194⟩,⟨(R Z1286 u81 81),(R Z5225 u84 84),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2250,(R (R Z6639 u40 40) u104 104),Z2250,Z2250⟩,⟨Z3092,(R Z7351 u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z440 65),Z4860,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1493,Z5469,Z1493,Z1493⟩,⟨Z2382,(R (R Z6836 u94 94) u116 116),Z2382,Z2382⟩,⟨(R u127 Z3248 127),(R (R (R Z7636 u40 40) u94 94) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z691,(R Z4977 u76 76),Z691,Z691⟩,⟨Z1834,Z5650,Z1834,Z1834⟩,⟨(R u113 Z2633 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,(R (R Z7752 u40 40) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z996 u18 18) u24 24),Z5121,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u42 Z2138 42),Z6080,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u113 Z2943 113),(R Z7123 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z262,(R Z4747 u76 76),Z262,Z262⟩,⟨(R u82 Z1322 82),(R Z5246 u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2285,Z6715,Z2285,Z2285⟩,⟨(R u63 Z3127 63),Z7387,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4901,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5542,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6861,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),(R (R (R Z7670 u40 40) u104 104) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z5001 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1897,Z5707,Z1897,Z1897⟩,⟨(R u113 Z2727 113),(R (R Z6989 u94 94) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3531,(R (R Z7777 u40 40) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),Z5160,(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨(R u42 Z2154 42),(R Z6408 u94 94),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z2992,(R Z7149 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z305 15),(R Z4772 u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1375,(R Z5281 u84 84),Z1375,Z1375⟩,⟨Z2338,(R (R Z6741 u40 40) u104 104),Z2338,Z2338⟩,⟨Z3190,(R (R Z7441 u94 94) u116 116),Z3190,Z3190⟩⟩,⟨⟨Z569,(R Z4920 u76 76),Z569,Z569⟩,⟨Z1735,Z5573,Z1735,Z1735⟩,⟨(R Z2505 u104 104),Z6880,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3325,(R Z7695 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z746 79),(R Z5032 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1933,Z5785,Z1933,Z1933⟩,⟨Z2774,(R (R Z7016 u40 40) u104 104),Z2774,Z2774⟩,⟨Z3581,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z154,Z3868,Z154,Z154⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5188,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2224,Z6548,Z2224,Z2224⟩,⟨(R u127 Z3045 127),Z7166,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4820,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1408,(R Z5307 u84 84),Z1408,Z1408⟩,⟨Z2356,(R Z6782 u94 94),Z2356,Z2356⟩,⟨Z3217,(R (R Z7473 u40 40) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z630 15),(R Z4954 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1800,Z5594,Z1800,Z1800⟩,⟨(R u49 Z2544 49),Z6899,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,(R Z7728 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z788 79),(R Z5054 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1969,Z5813,Z1969,Z1969⟩,⟨(R u63 Z2811 63),Z7053,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3645,Z7839,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z962,Z5100,Z962,Z962⟩,⟨(R u42 Z2089 42),Z5872,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7108,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z221 65),Z4416,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1292,(R Z5230 u84 84),Z1292,Z1292⟩,⟨(R u42 Z2254 42),(R (R Z6645 u40 40) u104 104),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3096,Z7356,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z449 65),Z4867,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5506,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2389,Z6840,Z2389,Z2389⟩,⟨(R u127 Z3253 127),(R Z7642 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z695,(R Z4982 u76 76),Z695,Z695⟩,⟨Z1853,Z5668,Z1853,Z1853⟩,⟨(R Z2645 u116 116),Z6973,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3467,(R Z7756 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1063,Z5130,Z1063,Z1063⟩,⟨(R u42 Z2142 42),Z6120,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u113 Z2953 113),(R Z7127 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z277,(R Z4751 u84 84),Z277,Z277⟩,⟨(R u82 Z1329 82),(R Z5254 u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6722,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3151 127),(R Z7392 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4906 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u96 (R u88 Z1652 88) 96),Z5550,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),Z7677,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5017 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1905,Z5757,Z1905,Z1905⟩,⟨(R u113 Z2738 113),Z6993,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,(R Z7788 u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3837,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,Z5164,Z1129,Z1129⟩,⟨(R u42 Z2159 42),(R Z6452 u94 94),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3004,(R (R Z7154 u40 40) u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z328 79),(R Z4779 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1388 u95 95),(R Z5287 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2343,(R Z6745 u116 116),Z2343,Z2343⟩,⟨Z3197,(R (R Z7446 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z580,(R (R Z4925 u76 76) u84 84),Z580,Z580⟩,⟨Z1761,Z5577,Z1761,Z1761⟩,⟨(R u113 Z2526 113),Z6885,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3335,(R Z7704 u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z751 79),(R Z5042 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1943,Z5792,Z1943,Z1943⟩,⟨Z2790,(R (R Z7020 u40 40) u104 104),Z2790,Z2790⟩,⟨Z3591,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z161,Z3876,Z161,Z161⟩,⟨Z1236,Z5192,Z1236,Z1236⟩,⟨Z2237,(R (R Z6575 u40 40) u104 104),Z2237,Z2237⟩,⟨(R u127 Z3056 127),(R Z7170 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4825,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1418,(R Z5311 u84 84),Z1418,Z1418⟩,⟨(R u42 Z2360 42),(R Z6790 u116 116),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R Z3227 u94 94),Z7485,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4962 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1813,Z5616,Z1813,Z1813⟩,⟨(R u113 Z2572 113),Z6922,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3433,(R Z7732 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5059 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1973 u104 104),Z5824,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2834 127),Z7062,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3661,(R Z7846 u116 116),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z5107,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2121,(R (R Z6004 u40 40) u104 104),Z2121,Z2121⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7115 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4737 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1300,(R Z5234 u84 84),Z1300,Z1300⟩,⟨(R u42 Z2258 42),(R (R Z6652 u40 40) u104 104),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3109,Z7361,Z3109,Z3109⟩⟩,⟨⟨Z459,Z4874,Z459,Z459⟩,⟨(R u22 Z1508 22),Z5517,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R Z2396 u106 106),Z6844,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3258 127),Z7648,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z704,(R Z4989 u76 76),Z704,Z704⟩,⟨(R (R Z1869 u104 104) u116 116),Z5685,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2665,Z6978,Z2665,Z2665⟩,⟨Z3505,(R Z7760 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5149,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u42 Z2146 42),Z6168,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z2961,Z7132,Z2961,Z2961⟩⟩,⟨⟨Z291,Z4759,Z291,Z291⟩,⟨Z1341,(R Z5268 u84 84),Z1341,Z1341⟩,⟨Z2316,Z6727,Z2316,Z2316⟩,⟨(R u127 Z3162 127),Z7421,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4911 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5555,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2477,Z6870,Z2477,Z2477⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7686 u116 116),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z5021 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1920,Z5766,Z1920,Z1920⟩,⟨(R u113 Z2745 113),Z6997,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3557,(R (R Z7798 u40 40) u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1156 88),Z5170,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2211,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2211,Z2211⟩,⟨(R Z3014 u106 106),Z7158,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4783 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1393 u95 95),(R Z5291 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2348,Z6767,Z2348,Z2348⟩,⟨Z3201,Z7451,Z3201,Z3201⟩⟩,⟨⟨Z587,(R (R Z4931 u76 76) u84 84),Z587,Z587⟩,⟨Z1770,Z5581,Z1770,Z1770⟩,⟨(R u113 Z2531 113),(R Z6890 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3355,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z759 15),(R Z5046 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1955,Z5803,Z1955,Z1955⟩,⟨Z2800,(R Z7028 u116 116),Z2800,Z2800⟩,⟨Z3620,(R (R Z7828 u40 40) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z167,Z3880,Z167,Z167⟩,⟨Z1262,(R Z5212 u84 84),Z1262,Z1262⟩,⟨Z2242,(R (R Z6603 u40 40) u104 104),Z2242,Z2242⟩,⟨(R u127 Z3063 127),(R Z7332 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4835,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u96 Z1433 96),Z5429,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2364,Z6824,Z2364,Z2364⟩,⟨(R u63 Z3233 63),(R Z7578 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4966 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1818,Z5622,Z1818,Z1818⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6931,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3439,Z7740,Z3439,Z3439⟩⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z5064 u84 84),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z2001 u40 40),Z5837,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2846 127),Z7067,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3672,(R Z7850 u116 116),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,Z5112,Z980,Z980⟩,⟨(R Z2133 u106 106),Z6032,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2929 49),(R Z7119 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4742 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1314 u18 18),(R Z5239 u84 84),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2262,Z6672,Z2262,Z2262⟩,⟨(R Z3121 u116 116),(R (R Z7378 u40 40) u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u42 Z478 42),Z4897,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u22 Z1518 22),Z5523,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R Z2400 u106 106),Z6851,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3265 63),Z7658,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z712,(R Z4996 u76 76),Z712,Z712⟩,⟨Z1880,Z5702,Z1880,Z1880⟩,⟨Z2671,(R (R (R Z6985 u40 40) u94 94) u104 104),Z2671,Z2671⟩,⟨Z3515,Z7765,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1084 22),Z5155,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u42 Z2150 42),Z6280,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2978,Z7136,Z2978,Z2978⟩⟩,⟨⟨(R Z298 u86 86),Z4766,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1366,(R Z5274 u84 84),Z1366,Z1366⟩,⟨Z2327,Z6733,Z2327,Z2327⟩,⟨(R u127 Z3166 127),(R Z7434 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4916 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5560,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2493,Z6876,Z2493,Z2493⟩,⟨Z3317,(R (R (R Z7690 u40 40) u94 94) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),(R Z5026 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1929,Z5778,Z1929,Z1929⟩,⟨Z2767,(R (R Z7002 u40 40) u104 104),Z2767,Z2767⟩,⟨Z3572,(R (R Z7802 u40 40) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨(R u88 Z1162 88),Z5180,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2217,(R Z6532 u94 94),Z2217,Z2217⟩,⟨(R u63 Z3019 63),Z7162,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4814,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1398,(R Z5303 u84 84),Z1398,Z1398⟩,⟨Z2352,Z6775,Z2352,Z2352⟩,⟨Z3209,(R (R Z7468 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z591,(R (R Z4935 u76 76) u84 84),Z591,Z591⟩,⟨Z1796,Z5585,Z1796,Z1796⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6895,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3393,(R Z7723 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z765 15),(R Z5050 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1959,Z5809,Z1959,Z1959⟩,⟨(R Z2804 u86 86),Z7032,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3637,(R (R Z7832 u40 40) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3886,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1273,(R Z5220 u84 84),Z1273,Z1273⟩,⟨(R u42 Z2246 42),(R (R Z6631 u40 40) u104 104),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3085,(R Z7343 u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z426 1),Z4841,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1470,Z5444,Z1470,Z1470⟩,⟨Z2368,(R Z6830 u94 94),Z2368,Z2368⟩,⟨(R u63 Z3238 63),(R (R Z7590 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z671,(R Z4971 u76 76),Z671,Z671⟩,⟨Z1826,Z5628,Z1826,Z1826⟩,⟨(R u49 Z2598 49),(R Z6943 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3455,(R (R Z7748 u40 40) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z5069 u84 84),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R Z2024 u104 104),Z5858,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2852 127),Z7077,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,Z5092,Z941,Z941⟩,⟨Z2083,Z5869,Z2083,Z2083⟩,⟨(R Z2881 u24 24),(R (R Z7100 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4245 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1287 u81 81),(R Z5226 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2251,(R (R Z6640 u40 40) u104 104),Z2251,Z2251⟩,⟨Z3093,(R Z7352 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z441 65),Z4864,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5472,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2383,(R Z6837 u94 94),Z2383,Z2383⟩,⟨(R u127 Z3249 127),(R Z7638 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z692,(R Z4978 u76 76),Z692,Z692⟩,⟨Z1838,Z5652,Z1838,Z1838⟩,⟨(R u113 Z2634 113),Z6969,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3463,(R (R Z7753 u40 40) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z5125,Z1023,Z1023⟩,⟨(R u42 Z2139 42),Z6084,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u113 Z2946 113),(R Z7124 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4748 u76 76),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u82 Z1323 82),(R Z5248 u84 84),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R Z2289 u106 106),Z6719,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3128 63),(R Z7389 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4902,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5547,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6863 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3272 63),(R (R Z7671 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z5012 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1899,Z5753,Z1899,Z1899⟩,⟨(R u113 Z2731 113),(R Z6990 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3536,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),Z5161,(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨(R u42 Z2155 42),Z6428,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z2995,Z7150,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z308 15),(R Z4774 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1376,(R Z5282 u84 84),Z1376,Z1376⟩,⟨Z2339,Z6742,Z2339,Z2339⟩,⟨Z3194,(R Z7442 u94 94),Z3194,Z3194⟩⟩,⟨⟨Z575,(R (R Z4922 u76 76) u84 84),Z575,Z575⟩,⟨Z1751,Z5574,Z1751,Z1751⟩,⟨(R u49 Z2514 49),(R Z6881 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,(R Z7696 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z747 79),(R Z5033 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1934,Z5786,Z1934,Z1934⟩,⟨Z2781,(R (R Z7017 u40 40) u104 104),Z2781,Z2781⟩,⟨Z3585,(R (R Z7821 u40 40) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z158,Z3873,Z158,Z158⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5189,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2225,Z6552,Z2225,Z2225⟩,⟨(R u127 Z3049 127),(R Z7167 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4822,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1409,(R Z5308 u84 84),Z1409,Z1409⟩,⟨Z2357,Z6783,Z2357,Z2357⟩,⟨Z3220,Z7478,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z634 15),(R Z4956 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1808,Z5608,Z1808,Z1808⟩,⟨(R u49 Z2546 49),Z6900,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3410,(R Z7729 u94 94),Z3410,Z3410⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5055 u76 76),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1970,Z5814,Z1970,Z1970⟩,⟨(R u63 Z2814 63),Z7055,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3649,(R Z7841 u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z5102,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u42 Z2090 42),Z5960,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7111 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z4436,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1294,(R Z5231 u84 84),Z1294,Z1294⟩,⟨(R u42 Z2255 42),(R (R Z6647 u40 40) u104 104),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3097,Z7357,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z450 65),Z4870,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1499 u95 95),Z5508,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2390,(R (R Z6841 u40 40) u104 104),Z2390,Z2390⟩,⟨(R u127 Z3254 127),(R (R Z7645 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z696,(R Z4983 u76 76),Z696,Z696⟩,⟨Z1859,Z5669,Z1859,Z1859⟩,⟨Z2652,(R (R Z6975 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3498,Z7757,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1064,Z5135,Z1064,Z1064⟩,⟨(R u42 Z2143 42),Z6132,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u113 Z2955 113),Z7129,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z282,Z4754,Z282,Z282⟩,⟨Z1330,(R Z5255 u84 84),Z1330,Z1330⟩,⟨(R Z2293 u76 76),Z6723,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3152 127),(R Z7395 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,(R Z4907 u76 76),Z512,Z512⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5551,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨Z2454,(R (R Z6867 u40 40) u104 104),Z2454,Z2454⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7679 u116 116),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5018 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1906,Z5758,Z1906,Z1906⟩,⟨(R u113 Z2739 113),(R (R Z6994 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3543,Z7790,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1151 u24 24),Z5167,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u42 Z2162 42),Z6472,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3006,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z331 79),(R Z4780 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1389 u95 95),(R Z5288 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2344,Z6746,Z2344,Z2344⟩,⟨Z3198,Z7447,Z3198,Z3198⟩⟩,⟨⟨Z581,(R (R Z4927 u76 76) u84 84),Z581,Z581⟩,⟨(R Z1762 u106 106),Z5578,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2527 113),Z6886,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3341,(R (R (R Z7705 u40 40) u94 94) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z753 79),(R Z5043 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1944,Z5793,Z1944,Z1944⟩,⟨Z2791,(R (R Z7021 u40 40) u104 104),Z2791,Z2791⟩,⟨Z3594,(R (R Z7825 u40 40) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z164,Z3877,Z164,Z164⟩,⟨Z1254,(R Z5208 u84 84),Z1254,Z1254⟩,⟨Z2238,(R (R Z6576 u40 40) u104 104),Z2238,Z2238⟩,⟨(R u127 Z3057 127),(R Z7171 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4828,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u96 Z1421 96),(R Z5312 u84 84),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u42 Z2361 42),Z6813,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R Z3228 u94 94),Z7488,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4963 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1814,Z5617,Z1814,Z1814⟩,⟨(R u113 Z2573 113),(R (R Z6925 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3434,(R (R Z7734 u40 40) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5060 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1975,Z5828,Z1975,Z1975⟩,⟨(R u127 Z2837 127),Z7063,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3665,(R Z7847 u116 116),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u81 81),Z5109,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2125,Z6008,Z2125,Z2125⟩,⟨(R u49 Z2921 49),Z7116,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4738 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1301,(R Z5235 u84 84),Z1301,Z1301⟩,⟨Z2259,Z6656,Z2259,Z2259⟩,⟨Z3113,(R (R Z7363 u40 40) u104 104),Z3113,Z3113⟩⟩,⟨⟨Z471,Z4875,Z471,Z471⟩,⟨(R u22 Z1509 22),Z5518,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R Z2397 u106 106),Z6846,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3260 127),Z7650,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z706,(R Z4990 u76 76),Z706,Z706⟩,⟨(R (R Z1870 u104 104) u116 116),Z5698,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2666,(R Z6979 u116 116),Z2666,Z2666⟩,⟨Z3506,Z7761,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3794,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5152,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u42 Z2147 42),Z6256,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2965,Z7133,Z2965,Z2965⟩⟩,⟨⟨(R Z294 u86 86),Z4760,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1343,(R Z5269 u84 84),Z1343,Z1343⟩,⟨Z2318,(R Z6728 u116 116),Z2318,Z2318⟩,⟨(R u127 Z3163 127),Z7424,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4912 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5556,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2478 u40 40),Z6873,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3298 127),Z7687,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5023 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1922,Z5767,Z1922,Z1922⟩,⟨Z2753,(R Z6998 u116 116),Z2753,Z2753⟩,⟨Z3559,(R (R Z7799 u40 40) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1158 88),Z5171,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2212,(R (R (R Z6508 u40 40) u94 94) u104 104),Z2212,Z2212⟩,⟨(R Z3015 u106 106),Z7159,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4799,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1394,(R Z5300 u84 84),Z1394,Z1394⟩,⟨(R u42 Z2349 42),(R Z6768 u94 94),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3202,Z7452,Z3202,Z3202⟩⟩,⟨⟨Z588,(R (R Z4932 u76 76) u84 84),Z588,Z588⟩,⟨Z1786,Z5582,Z1786,Z1786⟩,⟨(R u113 Z2534 113),Z6891,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,(R (R (R Z7716 u40 40) u94 94) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z760 15),(R Z5047 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1956,Z5805,Z1956,Z1956⟩,⟨(R Z2801 u86 86),Z7029,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3632,(R (R Z7829 u40 40) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z174,Z3881,Z174,Z174⟩,⟨Z1264,(R Z5214 u84 84),Z1264,Z1264⟩,⟨(R u42 Z2243 42),(R (R Z6604 u40 40) u104 104),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3068,(R (R Z7336 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z406,Z4836,Z406,Z406⟩,⟨(R (R Z1444 u76 76) u84 84),Z5430,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u42 Z2365 42),(R Z6826 u116 116),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3234 63),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4967 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1820,Z5623,Z1820,Z1820⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6936,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3451,(R (R Z7741 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z5065 u84 84),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z2002 u40 40),Z5853,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2847 127),Z7070,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3675,Z7851,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3760,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z990,Z5113,Z990,Z990⟩,⟨(R Z2134 u106 106),Z6064,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2932 49),(R Z7120 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z244,(R Z4743 u76 76),Z244,Z244⟩,⟨(R u82 Z1316 82),(R Z5243 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2273,Z6676,Z2273,Z2273⟩,⟨(R Z3122 u116 116),(R (R (R Z7380 u40 40) u104 104) u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z480,Z4898,Z480,Z480⟩,⟨Z1519,Z5527,Z1519,Z1519⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6854,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),(R (R Z7660 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z715,(R Z4998 u76 76),Z715,Z715⟩,⟨Z1893,Z5703,Z1893,Z1893⟩,⟨(R u49 Z2706 49),(R Z6986 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,(R Z7766 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3826,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u22 Z1085 22),Z5156,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u42 Z2151 42),Z6292,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u42 Z2981 42),(R (R Z7138 u40 40) u104 104),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R Z299 u86 86),Z4767,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1369,(R Z5275 u84 84),Z1369,Z1369⟩,⟨Z2328,Z6735,Z2328,Z2328⟩,⟨Z3175,(R (R (R Z7437 u40 40) u94 94) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z557 79),(R Z4917 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5563,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2501 u104 104),Z6877,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3318,(R Z7692 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),(R Z5027 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1930,Z5779,Z1930,Z1930⟩,⟨(R u22 Z2768 22),(R Z7006 u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3575,Z7810,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z146,Z3863,Z146,Z146⟩,⟨Z1171,Z5183,Z1171,Z1171⟩,⟨Z2218,Z6536,Z2218,Z2218⟩,⟨(R u63 Z3024 63),Z7163,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z353,Z4816,Z353,Z353⟩,⟨Z1402,(R Z5304 u84 84),Z1402,Z1402⟩,⟨(R u42 Z2353 42),(R Z6776 u116 116),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3211,(R (R Z7469 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z618,(R (R Z4936 u76 76) u84 84),Z618,Z618⟩,⟨Z1797,Z5586,Z1797,Z1797⟩,⟨Z2541,Z6896,Z2541,Z2541⟩,⟨Z3394,(R (R Z7724 u94 94) u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z767 15),(R Z5051 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1960,Z5810,Z1960,Z1960⟩,⟨(R Z2805 u86 86),(R Z7034 u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3639,Z7833,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3993,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1282 u81 81),(R Z5221 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2247,(R (R Z6632 u40 40) u104 104),Z2247,Z2247⟩,⟨Z3086,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z429,Z4846,Z429,Z429⟩,⟨Z1471,Z5445,Z1471,Z1471⟩,⟨Z2376,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2376,Z2376⟩,⟨(R u63 Z3241 63),(R (R Z7616 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z688,(R Z4973 u76 76),Z688,Z688⟩,⟨Z1828,Z5642,Z1828,Z1828⟩,⟨(R u49 Z2609 49),Z6945,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3456,(R (R Z7749 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z917,(R Z5070 u84 84),Z917,Z917⟩,⟨(R Z2025 u104 104),Z5859,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2855,(R Z7079 u116 116),Z2855,Z2855⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z960,Z5093,Z960,Z960⟩,⟨(R u42 Z2084 42),Z5870,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7104 u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z4336,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1288,(R Z5227 u84 84),Z1288,Z1288⟩,⟨Z2252,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2252,Z2252⟩,⟨Z3094,Z7354,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z446 65),Z4865,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5478,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2384,(R Z6838 u94 94),Z2384,Z2384⟩,⟨(R u127 Z3250 127),(R (R Z7640 u94 94) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z693,(R Z4979 u76 76),Z693,Z693⟩,⟨(R Z1843 u40 40),Z5663,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2635 113),(R Z6971 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3464,Z7754,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1025 22),Z5128,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u42 Z2140 42),Z6096,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u113 Z2947 113),(R (R Z7125 u94 94) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4749 u76 76),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1324,(R Z5249 u84 84),Z1324,Z1324⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6720 u94 94),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3137 63),Z7390,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4903,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5548,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6864 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z7672 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z722 u94 94),(R Z5013 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1900,Z5755,Z1900,Z1900⟩,⟨(R u113 Z2732 113),(R Z6991 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3538,(R (R Z7780 u40 40) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u22 Z1100 22) u24 24),Z5162,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u42 Z2156 42),Z6444,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2998,(R (R Z7152 u40 40) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z309 15),(R Z4775 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1381,(R Z5283 u84 84),Z1381,Z1381⟩,⟨Z2341,Z6743,Z2341,Z2341⟩,⟨Z3195,(R Z7443 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z576,(R (R Z4923 u76 76) u84 84),Z576,Z576⟩,⟨(R Z1759 u106 106),Z5575,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2524 49),(R Z6882 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R (R (R Z7698 u40 40) u94 94) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z748 79),(R Z5034 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1941,Z5787,Z1941,Z1941⟩,⟨Z2782,(R (R Z7018 u40 40) u104 104),Z2782,Z2782⟩,⟨Z3587,(R (R Z7822 u40 40) u104 104),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z159,Z3874,Z159,Z159⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5190,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2229,Z6564,Z2229,Z2229⟩,⟨(R u127 Z3050 127),Z7168,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4823,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1410,(R Z5309 u84 84),Z1410,Z1410⟩,⟨Z2358,(R (R Z6786 u40 40) u104 104),Z2358,Z2358⟩,⟨(R Z3225 u94 94),(R Z7480 u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4957 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1810,Z5614,Z1810,Z1810⟩,⟨(R u49 Z2547 49),Z6920,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3413,(R (R Z7730 u94 94) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z793 79),(R Z5056 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1971 u104 104),Z5815,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2815 63),Z7058,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3654,Z7844,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z5105,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u42 Z2093 42),Z5992,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u88 Z2889 88),Z7112,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4733 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1295,(R Z5232 u84 84),Z1295,Z1295⟩,⟨(R u42 Z2256 42),(R (R Z6648 u40 40) u104 104),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3100,Z7358,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z452 65),Z4872,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u22 Z1505 22),Z5511,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2394,Z6842,Z2394,Z2394⟩,⟨(R u127 Z3255 127),Z7646,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z697,(R Z4987 u76 76),Z697,Z697⟩,⟨(R (R Z1865 u104 104) u116 116),Z5671,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2658,Z6976,Z2658,Z2658⟩,⟨Z3500,Z7758,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3773,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1065,Z5136,Z1065,Z1065⟩,⟨(R u42 Z2144 42),(R (R Z6143 u40 40) u104 104),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u113 Z2956 113),(R (R Z7130 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z284,Z4755,Z284,Z284⟩,⟨(R u82 Z1334 82),(R Z5256 u84 84),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6724 u40 40) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3153 127),(R Z7396 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4908 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5553,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2475 u40 40),(R (R Z6868 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3295 127),Z7680,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5019 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1918,Z5759,Z1918,Z1918⟩,⟨(R u113 Z2743 113),Z6995,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3553,(R Z7794 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),Z5168,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,Z6480,Z2189,Z2189⟩,⟨Z3009,(R (R Z7156 u40 40) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z334 79),(R Z4781 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1390 u95 95),(R Z5289 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2345,Z6747,Z2345,Z2345⟩,⟨Z3199,Z7448,Z3199,Z3199⟩⟩,⟨⟨Z585,(R (R Z4928 u76 76) u84 84),Z585,Z585⟩,⟨(R Z1763 u106 106),Z5579,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2528 113),Z6888,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,(R (R (R Z7713 u40 40) u94 94) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5044 u76 76),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1948 u40 40),Z5794,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2793,Z7026,Z2793,Z2793⟩,⟨Z3595,(R (R Z7826 u40 40) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z165,Z3878,Z165,Z165⟩,⟨Z1259,(R Z5209 u84 84),Z1259,Z1259⟩,⟨Z2240,Z6580,Z2240,Z2240⟩,⟨(R u127 Z3061 127),(R Z7296 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4829,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1424,Z5421,Z1424,Z1424⟩,⟨Z2362,(R Z6818 u94 94),Z2362,Z2362⟩,⟨(R Z3229 u94 94),(R Z7567 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4964 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1815,Z5619,Z1815,Z1815⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6927,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3436,Z7736,Z3436,Z3436⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5061 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1976 u104 104),Z5831,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2840 127),Z7064,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3668,Z7848,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z978,Z5110,Z978,Z978⟩,⟨(R Z2130 u106 106),Z6016,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2926 49),Z7117,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4739 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1304,(R Z5237 u84 84),Z1304,Z1304⟩,⟨Z2260,Z6660,Z2260,Z2260⟩,⟨(R Z3118 u116 116),Z7365,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u42 Z472 42),Z4891,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1510,Z5519,Z1510,Z1510⟩,⟨Z2398,Z6847,Z2398,Z2398⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7651,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z708,(R Z4992 u76 76),Z708,Z708⟩,⟨Z1871,Z5700,Z1871,Z1871⟩,⟨Z2667,Z6981,Z2667,Z2667⟩,⟨Z3508,Z7762,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5153,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u42 Z2148 42),(R (R Z6268 u40 40) u104 104),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u42 Z2971 42),(R Z7134 u116 116),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R Z296 u86 86),Z4764,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1356,(R Z5272 u84 84),Z1356,Z1356⟩,⟨Z2319,Z6729,Z2319,Z2319⟩,⟨(R u127 Z3164 127),(R (R Z7427 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4913 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5557,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2479 u40 40),Z6874,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7688 u94 94),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u15 Z736 15),(R Z5024 u76 76),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1923,Z5775,Z1923,Z1923⟩,⟨(R u22 Z2757 22),Z6999,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3561,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1159 88),Z5178,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2214,(R Z6512 u94 94),Z2214,Z2214⟩,⟨(R Z3016 u106 106),(R Z7160 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z343 79),Z4803,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1396,(R Z5301 u84 84),Z1396,Z1396⟩,⟨Z2350,(R (R Z6772 u40 40) u104 104),Z2350,Z2350⟩,⟨Z3203,(R (R Z7454 u40 40) u104 104),Z3203,Z3203⟩⟩,⟨⟨Z589,(R (R Z4933 u76 76) u84 84),Z589,Z589⟩,⟨Z1788,Z5583,Z1788,Z1788⟩,⟨(R u113 Z2535 113),Z6893,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,(R (R (R Z7717 u40 40) u94 94) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z762 15),(R Z5048 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1957,Z5807,Z1957,Z1957⟩,⟨(R Z2802 u86 86),Z7030,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3633,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z180,Z3882,Z180,Z180⟩,⟨Z1267,(R Z5218 u84 84),Z1267,Z1267⟩,⟨(R u42 Z2244 42),Z6624,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3071,Z7338,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),Z4839,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,Z5433,Z1447,Z1447⟩,⟨(R u42 Z2366 42),Z6827,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3236 63),(R Z7586 u94 94),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4969 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1821,Z5624,Z1821,Z1821⟩,⟨Z2594,(R (R Z6939 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3452,Z7743,Z3452,Z3452⟩⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z5067 u84 84),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z2015,Z5856,Z2015,Z2015⟩,⟨(R u127 Z2849 127),(R Z7071 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3677,(R Z7852 u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨(R (R Z991 u18 18) u24 24),Z5114,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2135,(R (R Z6075 u40 40) u104 104),Z2135,Z2135⟩,⟨Z2935,(R (R (R Z7121 u40 40) u94 94) u104 104),Z2935,Z2935⟩⟩,⟨⟨Z247,(R Z4745 u76 76),Z247,Z247⟩,⟨Z1317,(R Z5244 u84 84),Z1317,Z1317⟩,⟨Z2274,Z6688,Z2274,Z2274⟩,⟨(R Z3123 u116 116),(R (R Z7381 u40 40) u104 104),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z491,Z4899,Z491,Z491⟩,⟨(R u22 Z1520 22),Z5530,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6855,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),(R (R Z7668 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4999 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1894,Z5705,Z1894,Z1894⟩,⟨(R u49 Z2707 49),(R Z6987 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3525,(R Z7767 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3827,Z88,Z88⟩,⟨(R u22 Z1086 22),Z5157,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u42 Z2152 42),Z6300,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u42 Z2984 42),(R Z7142 u116 116),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z300,(R Z4770 u84 84),Z300,Z300⟩,⟨Z1370,(R Z5276 u84 84),Z1370,Z1370⟩,⟨Z2329,(R Z6737 u94 94),Z2329,Z2329⟩,⟨Z3177,(R Z7439 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R Z562 u76 76),(R Z4918 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1712,Z5564,Z1712,Z1712⟩,⟨Z2503,(R Z6878 u116 116),Z2503,Z2503⟩,⟨Z3320,(R Z7693 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),(R Z5028 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1931,Z5783,Z1931,Z1931⟩,⟨(R u22 Z2769 22),(R (R Z7009 u40 40) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3578,(R (R Z7818 u40 40) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z152,Z3864,Z152,Z152⟩,⟨(R Z1181 u95 95),Z5186,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2219,(R (R Z6543 u40 40) u104 104),Z2219,Z2219⟩,⟨(R u63 Z3025 63),(R Z7164 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4817,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1403,(R Z5305 u84 84),Z1403,Z1403⟩,⟨(R u42 Z2354 42),Z6777,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3214,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z621 15),(R Z4952 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1798,Z5588,Z1798,Z1798⟩,⟨(R u49 Z2542 49),Z6897,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R Z7725 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z786 79),(R Z5052 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1967,Z5811,Z1967,Z1967⟩,⟨Z2806,(R Z7035 u116 116),Z2806,Z2806⟩,⟨Z3641,Z7836,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3995,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1283 u81 81),(R Z5222 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2248,(R (R Z6635 u40 40) u104 104),Z2248,Z2248⟩,⟨Z3087,(R Z7348 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z434 65),Z4848,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1490,Z5452,Z1490,Z1490⟩,⟨Z2377,(R Z6834 u94 94),Z2377,Z2377⟩,⟨(R u63 Z3245 63),(R (R Z7617 u40 40) u104 104),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z689,(R Z4975 u76 76),Z689,Z689⟩,⟨Z1832,Z5647,Z1832,Z1832⟩,⟨(R u49 Z2610 49),(R Z6960 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R (R Z7750 u40 40) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z922,(R Z5071 u84 84),Z922,Z922⟩,⟨(R Z2027 u104 104),Z5862,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2859,Z7095,Z2859,Z2859⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30753 ok30753)
