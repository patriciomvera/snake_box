import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s23084 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080953531236483100) (lf 57349) (lf 57349)) (node (lf 8929061901273685835922) (lf 117660227125306) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 14093639762) (lf 138003542139091) (lf 138003542139091)) (lf 8255135803)) (node (node (lf 5033271307) (lf 1135014320695902262) (lf 5033271307) (lf 5033271307)) (node (lf 33539064487979) (lf 7527109350565335220276) (lf 33539064487979) (lf 33539064487979)) (node (lf 17248821469) (lf 491532) (lf 17248821469) (lf 17248821469)) (lf 17248952513)) (node (node (lf 1515657) (lf 7084252365015470014480) (lf 1515657) (lf 1515657)) (node (lf 56630687948871) (lf 8265123241897275113548) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052579048063176) (lf 1044932977064558628) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3350935)) (node (node (lf 1581217) (lf 7896071240443822080028) (lf 1581217) (lf 1581217)) (node (lf 12322920488879339945998) (lf 134153237332004) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315731) (lf 127555697705016) (lf 16846315731) (lf 16846315731)) (lf 3277173))) (node (node (node (lf 1335435) (lf 13423370312) (lf 1335435) (lf 1335435)) (node (lf 64325524299813) (lf 113263120072776) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398294605) (lf 74770817318920) (lf 51133398294605) (lf 51133398294605)) (lf 114852675792889672658288700)) (node (node (lf 11745239183) (lf 1135012670153392192) (lf 11745239183) (lf 11745239183)) (node (lf 68723570860061) (lf 918833285667848244) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 1098999263142838284) (lf 1925351) (lf 1925351)) (lf 3293453)) (node (node (lf 8043618171440365453450) (lf 6715425569931664982032) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 122608834625599) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974507) (lf 14093533220) (lf 1974507) (lf 1974507)) (lf 3424585)) (node (node (lf 56628540137479) (lf 963856087936303132) (lf 56628540137479) (lf 56628540137479)) (node (lf 102157552558725185994768402) (lf 891817741525762098) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104664576181) (lf 1044950569250865212) (lf 139104664576181) (lf 139104664576181)) (lf 3359103))) (node (node (node (lf 13154451589) (lf 16644333688) (lf 13154451589) (lf 13154451589)) (node (lf 65424633258023) (lf 13825114190) (lf 65424633258023) (lf 65424633258023)) (node (lf 105180088500219139439820828) (lf 9127297032) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 115457138689183988937637950)) (node (node (lf 1204243) (lf 1135019269370642508) (lf 1204243) (lf 1204243)) (node (lf 70922862567481) (lf 900822185693216826) (lf 70922862567481) (lf 70922862567481)) (node (lf 6778560549) (lf 101159096746004) (lf 6778560549) (lf 6778560549)) (lf 3440927)) (node (node (lf 270351) (lf 95667980976156) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 105015306240012) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 9002956955159259398182) (lf 7449731119) (lf 7449731119)) (lf 3359063)) (node (node (lf 1433647) (lf 113261375242286) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 108864469516348) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 9003002007648207601732) (lf 16712130775) (lf 16712130775)) (lf 878304191582781456))) (node (node (node (lf 1122313) (lf 107214463991860) (lf 1122313) (lf 1122313)) (node (lf 66524816023607) (lf 123159932829786) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135030266232406172) (lf 4026695692) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 8658067553)) (node (node (lf 83418980840616371454885892) (lf 1080981571400237142) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1728707) (lf 9298167925027583557696) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 13288128532) (lf 15638257831) (lf 15638257831)) (lf 3326251)) (node (node (lf 1564823) (lf 7379508363183486566428) (lf 1564823) (lf 1564823)) (node (lf 8634058124478159274122) (lf 1826836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194345) (lf 115460666966066) (lf 16175194345) (lf 16175194345)) (lf 3440993)) (node (node (lf 131954281660560) (lf 131953475846196) (lf 131954281660560) (lf 131954281660560)) (node (lf 16711950551) (lf 945863686705791044) (lf 16711950551) (lf 16711950551)) (node (lf 136905775554745) (lf 127557442535506) (lf 136905775554745) (lf 136905775554745)) (lf 810737553593761820)))) (node (node (node (node (lf 155659) (lf 11678277678) (lf 155659) (lf 155659)) (node (lf 64325255864371) (lf 138550948364346) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410684874907) (lf 15570821224) (lf 120410684874907) (lf 120410684874907)) (lf 16980598971)) (node (node (lf 111061010333835) (lf 927848738104918074) (lf 111061010333835) (lf 111061010333835)) (node (lf 94905178124558541550665754) (lf 7379562419573154644020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 13153894412) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 6107144219) (lf 98965710602256) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821732469624815622) (lf 8265123242996786741326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664621465800) (lf 491556) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3473729)) (node (node (lf 303139) (lf 9298023790048298139676) (lf 303139) (lf 303139)) (node (lf 113813078204559) (lf 1004411579695415334) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306159701) (lf 945863679390810172) (lf 66528306159701) (lf 66528306159701)) (lf 3375481))) (node (node (node (lf 7158066364012550996100) (lf 13826023502) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12349513906) (lf 123158724870216) (lf 12349513906) (lf 12349513906)) (node (lf 51133398229021) (lf 74769206771720) (lf 51133398229021) (lf 51133398229021)) (lf 139105067245789)) (node (node (lf 11745222791) (lf 1008916280780783688) (lf 11745222791) (lf 11745222791)) (node (lf 68723570810909) (lf 9298077846437966217268) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990891) (lf 294932) (lf 1990891) (lf 1990891)) (lf 3440913)) (node (node (lf 51129237020685) (lf 7527082309176361648144) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259986953) (lf 860288693024784392) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974501) (lf 990907372917112868) (lf 1974501) (lf 1974501)) (lf 3490125)) (node (node (lf 100617059360903) (lf 1134992876326518812) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605361344659) (lf 945860937054306354) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863588) (lf 1099005860212703292) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3473791))) (node (node (node (lf 2617319431) (lf 878300895061114926) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669491) (lf 136353267253326) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766861) (lf 7305793433487435923464) (lf 139103053766861) (lf 139103053766861)) (lf 2105535)) (node (node (lf 5570453523) (lf 1008919579315667022) (lf 5570453523) (lf 5570453523)) (node (lf 11806492703664705568800) (lf 9298167921729048674362) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 2007269) (lf 990893079265738772) (lf 2007269) (lf 2007269)) (lf 3178789)) (node (node (lf 778263) (lf 105563585773596) (lf 778263) (lf 778263)) (node (lf 58829979639883) (lf 1826828) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943823) (lf 13153894442) (lf 16040943823) (lf 16040943823)) (lf 3539287)) (node (node (lf 11142328850567594819598) (lf 131953073193006) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544308438262509879364) (lf 1826876) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577781975) (lf 120959567364166) (lf 16577781975) (lf 16577781975)) (lf 107212048072720))) (node (node (node (lf 9740205138888510980100) (lf 1008913530995081268) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1405189058732695604) (lf 136354475212896) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 778327) (lf 4026826764) (lf 778327) (lf 778327)) (lf 8658034753)) (node (node (lf 5838921751) (lf 1080983770423492698) (lf 5838921751) (lf 5838921751)) (node (lf 97926090784102505085681668) (lf 7896125307828606435400) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781927) (lf 15570108436) (lf 16577781927) (lf 16577781927)) (lf 3227955)) (node (node (lf 1318945) (lf 9297969746852769595420) (lf 1318945) (lf 1318945)) (node (lf 51132458688525) (lf 105015306240036) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 12348522552) (lf 1990771) (lf 1990771)) (lf 3539297)) (node (node (lf 92487031319406406334308386) (lf 105565330604086) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16711950537) (lf 13288333382) (lf 16711950537) (lf 16711950537)) (node (lf 17249018101) (lf 134155988795496) (lf 17249018101) (lf 17249018101)) (lf 878304192388087836)))) (node (node (node (node (lf 1204357) (lf 12080144436) (lf 1204357) (lf 1204357)) (node (lf 29140480991253) (lf 12885590080) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675162) (lf 16375513183) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16846250171)) (node (node (lf 9887797105876965343236) (lf 1008913531397734458) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 137451705688242) (lf 7527172400960118521908) (lf 137451705688242) (lf 137451705688242)) (node (lf 942183) (lf 13556596748) (lf 942183) (lf 942183)) (lf 3350935)) (node (node (lf 10537361547) (lf 112159850332176) (lf 10537361547) (lf 10537361547)) (node (lf 127008023060679) (lf 1135030259721961556) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255266859) (lf 909834881834975268) (lf 8255266859) (lf 8255266859)) (lf 3178821)) (node (node (lf 1368227) (lf 8265042150715703230492) (lf 1368227) (lf 1368227)) (node (lf 999912930287337614) (lf 1099000915765919782) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528306045013) (lf 13288128572) (lf 66528306045013) (lf 66528306045013)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 14362894422) (lf 4630585349) (lf 4630585349)) (node (lf 16376045746) (lf 113263388508236) (lf 16376045746) (lf 16376045746)) (node (lf 53332555767837) (lf 945830694041583624) (lf 53332555767837) (lf 53332555767837)) (lf 17249050845)) (node (node (lf 1187857) (lf 112163272949836) (lf 1187857) (lf 1187857)) (node (lf 516155) (lf 9298167918430513791028) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 882796790993436692) (lf 1990819) (lf 1990819)) (lf 3178773)) (node (node (lf 85837127663781805736280084) (lf 7084387473004291375120) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1477237857281687560) (lf 909832137216704520) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 2072805) (lf 882796790993616934) (lf 2072805) (lf 2072805)) (lf 3457359)) (node (node (lf 1035927981531652258) (lf 9150593952646429409308) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1089990970752647314) (lf 1098983324385181746) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135041812513980596) (lf 115461874925636) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 734172510832263184))) (node (node (node (lf 9597689991) (lf 107214061338670) (lf 9597689991) (lf 9597689991)) (node (lf 7010591510958326464662) (lf 15033172052) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890863261) (lf 108860778528776) (lf 123709890863261) (lf 123709890863261)) (lf 2023663)) (node (node (lf 14161240211) (lf 119859854393428) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 900825484228100160) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 120952453562388) (lf 7986815079) (lf 7986815079)) (lf 3309861)) (node (node (lf 1319055) (lf 10469670940) (lf 1319055) (lf 1319055)) (node (lf 120410416455883) (lf 122606686879764) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040714415) (lf 1098999263142838314) (lf 16040714415) (lf 16040714415)) (lf 3490139)) (node (node (lf 1071961176664227982) (lf 105565196386356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672278) (lf 134153237332028) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 115462277578826) (lf 2039929) (lf 2039929)) (lf 1008895936393117712))) (node (node (node (lf 1188989885118226436) (lf 1135014320561684532) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 136902151184567) (lf 138555109113976) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827031) (lf 11140382732) (lf 1827031) (lf 1827031)) (lf 17249050873)) (node (node (lf 1761431) (lf 1117015865977405536) (lf 1761431) (lf 1761431)) (node (lf 112713432342661) (lf 1117002666804412488) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500755017) (lf 1098993765584617492) (lf 66527500755017) (lf 66527500755017)) (lf 3359031)) (node (node (lf 4362346513) (lf 837755298235498524) (lf 4362346513) (lf 4362346513)) (node (lf 1495245658989821964) (lf 108864469516324) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 7986896947) (lf 7748515317645549535288) (lf 7986896947) (lf 7986896947)) (lf 3309929)) (node (node (lf 133602945179827) (lf 123157516910646) (lf 133602945179827) (lf 133602945179827)) (node (lf 136354475983048) (lf 990900782491205702) (lf 136354475983048) (lf 136354475983048)) (lf 17249018089) (lf 927848736091652124)))) (node (node (node (node (lf 1204359) (lf 13087752250) (lf 1204359) (lf 1204359)) (node (lf 31339638464533) (lf 131954281152576) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555817045) (lf 1099000918718709842) (lf 53332555817045) (lf 53332555817045)) (lf 68727731888189)) (node (node (lf 5301739535) (lf 1135014320964337722) (lf 5301739535) (lf 5301739535)) (node (lf 35738222026781) (lf 8043681235024925491252) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 15570108428) (lf 1925349) (lf 1925349)) (lf 3293449)) (node (node (lf 14698111123) (lf 123154966773776) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489772093634) (lf 9150666047623862812768) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925323) (lf 1098986069003108388) (lf 1925323) (lf 1925323)) (lf 3293509)) (node (node (lf 1315106069256880132) (lf 8265060165114212745244) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1728595) (lf 127556167467050) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 14093533244) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 15033172035) (lf 2483200005) (lf 2483200005)) (node (lf 31339772796951) (lf 123158993305676) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718556749) (lf 9127100424) (lf 68725718556749) (lf 68725718556749)) (lf 1056879)) (node (node (lf 1224996691971784712) (lf 1008918477656555596) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1564859) (lf 864793388674187322) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 882803388063301652) (lf 7047258181) (lf 7047258181)) (lf 3391773)) (node (node (lf 120957017759898) (lf 9150449830861283524624) (lf 120957017759898) (lf 120957017759898)) (node (lf 15638012101) (lf 1044940126038065160) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 7748515307749944885286) (lf 1957999) (lf 1957999)) (lf 3277139)) (node (node (lf 58827831894059) (lf 98967723868206) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132995624981) (lf 12348809272) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 8117513256112264724548) (lf 8121147447) (lf 8121147447)) (lf 878300893047848976))) (node (node (node (lf 13355835527) (lf 1080971124630487086) (lf 13355835527) (lf 13355835527)) (node (lf 9076653868811560468630) (lf 119861129461846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008927827197264028) (lf 134149546344456) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 1958079)) (node (node (lf 10182836931262867980292) (lf 136352529055828) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 680003) (lf 1008911876090396736) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 945863679390810132) (lf 6912794663) (lf 6912794663)) (lf 3326247)) (node (node (lf 1269903) (lf 136349911810076) (lf 1269903) (lf 1269903)) (node (lf 8634058124478226456770) (lf 108864469516308) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 202317723713640) (lf 1044932977064640562) (lf 202317723713640) (lf 202317723713640)) (lf 3277149)) (node (node (lf 1581201) (lf 12080283700) (lf 1581201) (lf 1581201)) (node (lf 14430036119) (lf 13153894463) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515496) (lf 8117513259410799607882) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1135014318145765392))) (node (node (node (lf 13490004101) (lf 107214598209590) (lf 13490004101) (lf 13490004101)) (node (lf 16711622837) (lf 7379517383576880857140) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401457348640) (lf 12348489740) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 17249018097)) (node (node (lf 1237129) (lf 1135043458626453624) (lf 1237129) (lf 1237129)) (node (lf 1026930679425286276) (lf 981896874993287244) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282160193960349040712) (lf 91263491948580) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359035)) (node (node (lf 10805813393) (lf 9297996768450533867548) (lf 10805813393) (lf 10805813393)) (node (lf 14832738501) (lf 1826852) (lf 14832738501) (lf 14832738501)) (node (lf 16443662547) (lf 111063023042616) (lf 16443662547) (lf 16443662547)) (lf 3457393)) (node (node (lf 6863008549520194945170) (lf 105565599039546) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 67626072694859) (lf 13556768842) (lf 67626072694859) (lf 67626072694859)) (lf 9445854497302812360888) (lf 963877533110681628))))) (node (node (node (node (node (lf 90117) (lf 1080971123422527516) (lf 90117) (lf 90117)) (node (lf 1482805) (lf 123157785346106) (lf 1482805) (lf 1482805)) (node (lf 121510733439131) (lf 14966997074) (lf 121510733439131) (lf 121510733439131)) (lf 16980599027)) (node (node (lf 5033517067) (lf 864793393975787578) (lf 5033517067) (lf 5033517067)) (node (lf 67624059232299) (lf 837768492375031860) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101304993) (lf 115454224334860) (lf 15101304993) (lf 15101304993)) (lf 17248821441)) (node (node (lf 101165808402568) (lf 702640712344371216) (lf 101165808402568) (lf 101165808402568)) (node (lf 98531217821735768226848834) (lf 9298140910026889052236) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117024664621465828) (lf 1098976173398310948) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375425)) (node (node (lf 1843361) (lf 8265006121918684200988) (lf 1843361) (lf 1843361)) (node (lf 12322920488879339913230) (lf 1004400584578973734) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315699) (lf 134152767569976) (lf 16846315699) (lf 16846315699)) (lf 3309941))) (node (node (node (lf 1597579) (lf 13691543628) (lf 1597579) (lf 1597579)) (node (lf 64325524299797) (lf 13422461000) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718605909) (lf 882780298318807048) (lf 68725718605909) (lf 68725718605909)) (lf 14020102025499227422780)) (node (node (lf 13892722831) (lf 109964249694280) (lf 13892722831) (lf 13892722831)) (node (lf 35738221977629) (lf 7896125296833490157620) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990887) (lf 97859890610196) (lf 1990887) (lf 1990887)) (lf 3326221)) (node (node (lf 1286173) (lf 6862999522521609830416) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 105012487421960) (lf 1646665) (lf 1646665)) (node (lf 2072811) (lf 14764703780) (lf 2072811) (lf 2072811)) (lf 3162443)) (node (node (lf 10847144907794593103878) (lf 981870486714220572) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102158438002440724053245970) (lf 1004411580500721714) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028069) (lf 1098993765584617532) (lf 139104933028069) (lf 139104933028069)) (lf 3383707))) (node (node (node (lf 1105927) (lf 16644595832) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407855638) (lf 117661569302606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977997) (lf 990866690986704904) (lf 123709890977997) (lf 123709890977997)) (lf 2105595)) (node (node (lf 1543675923) (lf 113262784577614) (lf 1543675923) (lf 1543675923)) (node (lf 11806492703664705601592) (lf 9298059835337991585850) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908965) (lf 882806686598234132) (lf 1908965) (lf 1908965)) (lf 3473695)) (node (node (lf 221207) (lf 98966515908636) (lf 221207) (lf 221207)) (node (lf 50033081294923) (lf 6375833612) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194347) (lf 12348489770) (lf 16175194347) (lf 16175194347)) (lf 3408215)) (node (node (lf 25841409253391) (lf 11677630510) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995510293) (lf 122608834625596) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 9003056050843736145988) (lf 16712130743) (lf 16712130743)) (lf 864780748316999696))) (node (node (node (lf 40133315338247) (lf 963877534721294388) (lf 40133315338247) (lf 40133315338247)) (node (lf 66524816023605) (lf 131956025983066) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826911) (lf 107756703088652) (lf 1826911) (lf 1826911)) (lf 8658067521)) (node (node (lf 10182981059645553156100) (lf 1135024766928781398) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1613893) (lf 9298239982621621616704) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 13556596756) (lf 16040911047) (lf 16040911047)) (lf 3359023)) (node (node (lf 1826967) (lf 7527082315773431414812) (lf 1826967) (lf 1826967)) (node (lf 1679437) (lf 122609640030228) (lf 1679437) (lf 1679437)) (node (lf 1974511) (lf 120958225186866) (lf 1974511) (lf 1974511)) (lf 3473761)) (node (node (lf 1466419) (lf 136351522422836) (lf 1466419) (lf 1466419)) (node (lf 1843415) (lf 990899682979577924) (lf 1843415) (lf 1843415)) (node (lf 16712130793) (lf 134154512400466) (lf 16712130793) (lf 16712130793)) (lf 819744752848519196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087653934) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538661834789) (lf 109964048269376) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003407790235) (lf 15570108511) (lf 138003407790235) (lf 138003407790235)) (lf 16846315739)) (node (node (lf 15944059559947) (lf 963877535123947578) (lf 15944059559947) (lf 15944059559947)) (node (lf 94905178124558541550600218) (lf 7527136372163099492404) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 990899676335603724) (lf 876645) (lf 876645)) (lf 3219847)) (node (node (lf 6107127819) (lf 100065222246416) (lf 6107127819) (lf 6107127819)) (node (lf 118211393167559) (lf 1008926169741606996) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621449416) (lf 120952453562404) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3506497)) (node (node (lf 319523) (lf 7600959364060951412764) (lf 319523) (lf 319523)) (node (lf 131405532717199) (lf 12819152934) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867109) (lf 990899676335603772) (lf 68727597867109) (lf 68727597867109)) (lf 3424633))) (node (node (node (lf 872488965) (lf 1335380) (lf 872488965) (lf 872488965)) (node (lf 134152768102578) (lf 131954818023496) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725718605853) (lf 74770817384456) (lf 68725718605853) (lf 68725718605853)) (lf 16980599005)) (node (node (lf 13892706439) (lf 1080973874818842696) (lf 13892706439) (lf 13892706439)) (node (lf 11658900734477227950108) (lf 927840484922605620) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1925315) (lf 115454224138260) (lf 1925315) (lf 1925315)) (lf 3457297)) (node (node (lf 51131384569877) (lf 810727103401459728) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259970569) (lf 882810539452432392) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980517069) (lf 1098993765584617508) (lf 16980517069) (lf 16980517069)) (lf 3359055)) (node (node (lf 127005875364007) (lf 8265105201110486532124) (lf 127005875364007) (lf 127005875364007)) (node (lf 1089990970954113218) (lf 1004418177570586674) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298276040563618513076) (lf 108864805060676) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3506559))) (node (node (node (lf 4764803079) (lf 878301994572759086) (lf 4764803079) (lf 4764803079)) (node (lf 101717107859607) (lf 138552290541646) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733389981) (lf 107761266884616) (lf 121510733389981) (lf 121510733389981)) (lf 2056439)) (node (node (lf 12013723795) (lf 1080977173353726030) (lf 12013723795) (lf 12013723795)) (node (lf 12953526433) (lf 9298239979323086733370) (lf 12953526433) (lf 12953526433)) (node (lf 1876165) (lf 1098979471933243412) (lf 1876165) (lf 1876165)) (lf 3195173)) (node (node (lf 86441664369572614215221262) (lf 109961632350236) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99739700883462732043010058) (lf 115461539381260) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943791) (lf 13556596778) (lf 16040943791) (lf 16040943791)) (lf 3359067)) (node (node (lf 11745419407) (lf 136351119769646) (lf 11745419407) (lf 11745419407)) (node (lf 12544308438262509879316) (lf 115461539381308) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781943) (lf 127556637229126) (lf 16577781943) (lf 16577781943)) (lf 963859940119330832))) (node (node (node (lf 9740205138888510980100) (lf 1080962877555081268) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 106115288719541) (lf 138553498501216) (lf 106115288719541) (lf 106115288719541)) (node (lf 778319) (lf 111055640756236) (lf 778319) (lf 778319)) (lf 8657969249)) (node (node (lf 1237139) (lf 1135026965952036954) (lf 1237139) (lf 1237139)) (node (lf 97926681079912863791333380) (lf 9150503904843137646664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 16375513108) (lf 15503777959) (lf 15503777959)) (lf 3277107)) (node (node (lf 2214830097) (lf 7084369465202851627036) (lf 2214830097) (lf 2214830097)) (node (lf 51132458639373) (lf 105015708942372) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986913395) (lf 990893079265771576) (lf 7986913395) (lf 7986913395)) (lf 3162467)) (node (node (lf 92487031301390908245950482) (lf 109963377180726) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1843401) (lf 14966898758) (lf 1843401) (lf 1843401)) (node (lf 16712114409) (lf 9003002015344788996178) (lf 16712114409) (lf 16712114409)) (lf 864780749122306076)))) (node (node (node (node (lf 1335429) (lf 13087703092) (lf 1335429) (lf 1335429)) (node (lf 64324987412517) (lf 117660629778496) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029609626) (lf 16376389748) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 16846119099)) (node (node (lf 9887797112474035109892) (lf 1080966176089964602) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1126004372998078618) (lf 7600959377255090946100) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 942187) (lf 1098989367538040844) (lf 942187) (lf 942187)) (lf 3482023)) (node (node (lf 12550643867) (lf 113259361976336) (lf 12550643867) (lf 12550643867)) (node (lf 118210990497927) (lf 1135043453861691476) (lf 118210990497927) (lf 118210990497927)) (node (lf 7181262891) (lf 13153894436) (lf 7181262891) (lf 7181262891)) (lf 3195205)) (node (node (lf 1466531) (lf 9298059818845317169180) (lf 1466531) (lf 1466531)) (node (lf 1071978770998050958) (lf 107764957872170) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528305913909) (lf 1098987168514752572) (lf 66528305913909) (lf 66528305913909)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 14631067738) (lf 1409392645) (lf 1409392645)) (node (lf 16376070325) (lf 13690896460) (lf 16376070325) (lf 16376070325)) (node (lf 68725987057741) (lf 990866690986377224) (lf 68725987057741) (lf 68725987057741)) (lf 16980549853)) (node (node (lf 10035172900632860393480) (lf 963882481382768716) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 516151) (lf 9298023804341949300790) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 945847186716147732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277077)) (node (node (lf 85837127663781805736280076) (lf 837748701165731856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490512069) (lf 12818907144) (lf 13490512069) (lf 13490512069)) (node (lf 1876173) (lf 891803990382575654) (lf 1876173) (lf 1876173)) (lf 3490127)) (node (node (lf 1035923583015338118) (lf 9298167905236374257692) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8929206034056095482002) (lf 891817741928415288) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982748852) (lf 120959433146436) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 10939924496))) (node (node (node (lf 11208302727) (lf 963877534318641198) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651925158) (lf 16107044948) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218653) (lf 115457848393736) (lf 139103322218653) (lf 139103322218653)) (lf 2023647)) (node (node (lf 14161436819) (lf 123156241842260) (lf 14161436819) (lf 14161436819)) (node (lf 565315) (lf 9298059838636526469184) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 127550328635412) (lf 7047274567) (lf 7047274567)) (lf 3326245)) (node (node (lf 1564833) (lf 119857237147676) (lf 1564833) (lf 1564833)) (node (lf 129206509478091) (lf 105015306240020) (lf 129206509478091) (lf 129206509478091)) (node (lf 8855513644349823500462) (lf 101167015591986) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539291)) (node (node (lf 1581231) (lf 109963242962996) (lf 1581231) (lf 1581231)) (node (lf 12618104422856248573974) (lf 891820491177246788) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528440393785) (lf 120959835799626) (lf 66528440393785) (lf 66528440393785)) (lf 1008913528579162128))) (node (node (node (lf 9731907719) (lf 918834390481076278) (lf 9731907719) (lf 9731907719)) (node (lf 16711622839) (lf 7379508373079091216430) (lf 16711622839) (lf 16711622839)) (node (lf 1827023) (lf 97860561813516) (lf 1827023) (lf 1827023)) (lf 17249050865)) (node (node (lf 12282159251) (lf 1135030264486920288) (lf 12282159251) (lf 12282159251)) (node (lf 1026932878649893058) (lf 1135017065582329928) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66527500738633) (lf 1044956066809085972) (lf 66527500738633) (lf 66527500738633)) (lf 3522871)) (node (node (lf 6509830161) (lf 8264979100320919928860) (lf 6509830161) (lf 6509830161)) (node (lf 121509793849541) (lf 122608834625572) (lf 121509793849541) (lf 121509793849541)) (node (lf 7718199347) (lf 8117450199120411656248) (lf 7718199347) (lf 7718199347)) (lf 3285391)) (node (node (lf 102816485367955) (lf 131953610063926) (lf 102816485367955) (lf 102816485367955)) (node (lf 1794139) (lf 1044943978019749958) (lf 1794139) (lf 1794139)) (lf 141303956185273) (lf 89620667334684)))) (node (node (node (node (lf 1335431) (lf 12886237248) (lf 1335431) (lf 1335431)) (node (lf 64325255864357) (lf 136352327729216) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555817037) (lf 1099005865245966440) (lf 53332555817037) (lf 53332555817037)) (lf 68727329235005)) (node (node (lf 5301985295) (lf 918839888039215168) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311931) (lf 8265042163909842763828) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 16375513100) (lf 1990885) (lf 1990885)) (lf 3326217)) (node (node (lf 12550627467) (lf 131951059927056) (lf 12550627467) (lf 12550627467)) (node (lf 7896134315035445444742) (lf 9298240000213807661152) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943819) (lf 13288128548) (lf 16040943819) (lf 16040943819)) (lf 3342661)) (node (node (lf 10773348927598900822020) (lf 7896134290838605381660) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 50033618231379) (lf 860288695843356722) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187076642734132) (lf 14764703804) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3441021))) (node (node (node (lf 4630683653) (lf 15033983072) (lf 4630683653) (lf 4630683653)) (node (lf 65424767508531) (lf 131955086458956) (lf 65424767508531) (lf 65424767508531)) (node (lf 51132995575837) (lf 9127149576) (lf 51132995575837) (lf 51132995575837)) (lf 1007735)) (node (node (lf 1224996691971768328) (lf 1008918479804039244) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1564855) (lf 8265006138411358617658) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 11945787412) (lf 7047258149) (lf 7047258149)) (lf 3490077)) (node (node (lf 14765236378) (lf 9298023783451228373008) (lf 14765236378) (lf 14765236378)) (node (lf 13490495625) (lf 1098983321566609416) (lf 13490495625) (lf 13490495625)) (node (lf 7584211051) (lf 9002893904764476096550) (lf 7584211051) (lf 7584211051)) (lf 3293523)) (node (node (lf 10994520702000933650442) (lf 105564793733166) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 64327135158341) (lf 14966784056) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 8560235113882099269700) (lf 7986667575) (lf 7986667575)) (lf 819744752043212816))) (node (node (node (lf 11208417415) (lf 837768497676632116) (lf 11208417415) (lf 11208417415)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520860) (lf 9002956938666584981512) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9445859000902036996286)) (node (node (lf 10182981046450943836164) (lf 138551552344148) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1614019) (lf 1135012667535818816) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 990899676335603732) (lf 16040927463) (lf 16040927463)) (lf 3162411)) (node (node (lf 1564827) (lf 138548935098396) (lf 1564827) (lf 1564827)) (node (lf 8043708269824413548682) (lf 122608834625556) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202318730371182) (lf 1098976173398392882) (lf 202318730371182) (lf 202318730371182)) (lf 3318163)) (node (node (lf 1974465) (lf 117659824472116) (lf 1974465) (lf 1974465)) (node (lf 16577650839) (lf 13154902084) (lf 16577650839) (lf 16577650839)) (node (lf 13872528070710259515448) (lf 9002956974950468698186) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 10940022812))) (node (node (node (lf 13490069641) (lf 981891933365026870) (lf 13490069641) (lf 13490069641)) (node (lf 16711688377) (lf 7527091336166825705524) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976450695200) (lf 990893079265738764) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17249018081)) (node (node (lf 1515671) (lf 85771570872336) (lf 1515671) (lf 1515671)) (node (lf 1026932878448541828) (lf 1008918473160163404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282196222757368004680) (lf 344100) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3391803)) (node (node (lf 12953329821) (lf 7379562406379015110684) (lf 12953329821) (lf 12953329821)) (node (lf 120960038027460) (lf 115461539381284) (lf 120960038027460) (lf 120960038027460)) (node (lf 16443662515) (lf 8117477220718175928376) (lf 16443662515) (lf 16443662515)) (lf 3482023)) (node (node (lf 8929061901273753084066) (lf 109963645616186) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357961242) (lf 14966931530) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056315) (lf 981891931620196380))))) (node (node (node (node (node (lf 155653) (lf 1134996726765027356) (lf 155653) (lf 155653)) (node (lf 33538930286643) (lf 131953878499386) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733373595) (lf 14764728412) (lf 121510733373595) (lf 121510733373595)) (lf 16980599019)) (node (node (lf 13624270987) (lf 900827140340645946) (lf 13624270987) (lf 13624270987)) (node (lf 32439015923739) (lf 8264979113515059462196) (lf 32439015923739) (lf 32439015923739)) (node (lf 17248821409) (lf 134148203708428) (lf 17248821409) (lf 17248821409)) (lf 9482761497348356702400)) (node (node (lf 1269787) (lf 9297861653864642740240) (lf 1269787) (lf 1269787)) (node (lf 98530627489893313900199942) (lf 9298276018015710412876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080992019110461640) (lf 12348489764) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408193)) (node (node (lf 15100813457) (lf 8855301932278463594524) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644899552838074382) (lf 1004403883113906214) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16309182643) (lf 9002956965054864048184) (lf 16309182643) (lf 16309182643)) (lf 3342709))) (node (node (node (lf 1335443) (lf 13691805772) (lf 1335443) (lf 1335443)) (node (lf 64324987297813) (lf 117661166649416) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398294557) (lf 9126903816) (lf 51133398294557) (lf 51133398294557)) (lf 14020102025498824769596)) (node (node (lf 11745222795) (lf 963880284506996808) (lf 11745222795) (lf 11745222795)) (node (lf 68723839311925) (lf 8265060178308352278580) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892547) (lf 4026826772) (lf 1892547) (lf 1892547)) (lf 3375377)) (node (node (lf 33537051025421) (lf 7084360451406527102992) (lf 33537051025421) (lf 33537051025421)) (node (lf 57729259987013) (lf 105012487553032) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925325) (lf 15570108452) (lf 1925325) (lf 1925325)) (lf 3244363)) (node (node (lf 10847144912192639614982) (lf 1008892084881096732) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 102158438020455122562727954) (lf 11946156082) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028021) (lf 1044956066809086012) (lf 139104933028021) (lf 139104933028021)) (lf 3408255))) (node (node (node (lf 1006706695) (lf 16912769148) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123407757334) (lf 123159127523406) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 1044909887320457224) (lf 139103322218715) (lf 139103322218715)) (lf 2105591)) (node (node (lf 3422724115) (lf 963883583041880142) (lf 3422724115) (lf 3422724115)) (node (lf 96718788228421268288241696) (lf 9298077849736501100602) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443580645) (lf 12348489748) (lf 16443580645) (lf 16443580645)) (lf 3490079)) (node (node (lf 221199) (lf 100066027552796) (lf 221199) (lf 221199)) (node (lf 58829174317131) (lf 107764957872140) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194343) (lf 108856349261866) (lf 16175194343) (lf 16175194343)) (lf 3424599)) (node (node (lf 61026049810471) (lf 117659421818926) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672045589) (lf 1564732) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 7748542346939895201862) (lf 16577880279) (lf 16577880279)) (lf 918823943845543952))) (node (node (node (lf 40133315338245) (lf 981891933230809140) (lf 40133315338245) (lf 40133315338245)) (node (lf 11511308769138242404404) (lf 136354072559706) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 794719) (lf 163852) (lf 794719) (lf 794719)) (lf 8658034801)) (node (node (lf 3691175955) (lf 1008926174237950042) (lf 3691175955) (lf 3691175955)) (node (lf 46734412161093) (lf 9298276011418640646208) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 14093533204) (lf 16040911015) (lf 16040911015)) (lf 3522863)) (node (node (lf 1564815) (lf 810733700471226396) (lf 1564815) (lf 1564815)) (node (lf 51132458688581) (lf 127556167467028) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974505) (lf 134152364916786) (lf 1974505) (lf 1974505)) (lf 3490145)) (node (node (lf 32439284441139) (lf 138550545711156) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761481) (lf 1044942878508122180) (lf 1761481) (lf 1761481)) (node (lf 136905775456441) (lf 127558113624156) (lf 136905775456441) (lf 136905775456441)) (lf 878301993364799516)))) (node (node (node (node (lf 1106053) (lf 12080021539) (lf 1106053) (lf 1106053)) (node (lf 33538661834773) (lf 112163071557696) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675210) (lf 15571083368) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16846315707)) (node (node (lf 42333143965709) (lf 981891933633462330) (lf 42333143965709) (lf 42333143965709)) (node (lf 138001260109979) (lf 864790090139303988) (lf 138001260109979) (lf 138001260109979)) (node (lf 942181) (lf 1098986069003108364) (lf 942181) (lf 942181)) (lf 3285391)) (node (node (lf 6107389979) (lf 105562780467216) (lf 6107389979) (lf 6107389979)) (node (lf 127007486189767) (lf 1135026961187029076) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925227) (lf 127550328635428) (lf 1925227) (lf 1925227)) (lf 3522881)) (node (node (lf 352291) (lf 900805693018800156) (lf 352291) (lf 352291)) (node (lf 131405532684431) (lf 14966636582) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867093) (lf 1044942872669356092) (lf 68727597867093) (lf 68727597867093)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 1597524) (lf 1409359877) (lf 1409359877)) (node (lf 134152768102578) (lf 136352864600136) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332555767885) (lf 882780298318872584) (lf 53332555767885) (lf 53332555767885)) (lf 17249050869)) (node (node (lf 13892968591) (lf 1135017070347386952) (lf 13892968591) (lf 13892968591)) (node (lf 11658900736126696718364) (lf 1008905279020630068) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1925283) (lf 120952453365780) (lf 1925283) (lf 1925283)) (lf 3490065)) (node (node (lf 51131384569869) (lf 7084369458605781860368) (lf 51131384569869) (lf 51131384569869)) (node (lf 1477237857281687620) (lf 891817738707189768) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 2072817) (lf 1099005860212703268) (lf 2072817) (lf 2072817)) (lf 3408207)) (node (node (lf 127005338427527) (lf 8265123215508996046876) (lf 127005338427527) (lf 127005338427527)) (node (lf 981902380672499858) (lf 990896933328093234) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863540) (lf 111063828348996) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3539327))) (node (node (node (lf 4764917767) (lf 918841538044854318) (lf 4764917767) (lf 4764917767)) (node (lf 135802102669463) (lf 14362001492) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053766813) (lf 7748515291257270468616) (lf 139103053766813) (lf 139103053766813)) (lf 2056431)) (node (node (lf 14161207443) (lf 1135020368882270286) (lf 14161207443) (lf 14161207443)) (node (lf 17248559289) (lf 9298276008120105762874) (lf 17248559289) (lf 17248559289)) (node (lf 16443547845) (lf 107756703416340) (lf 16443547845) (lf 16443547845)) (lf 3227941)) (node (node (lf 1319067) (lf 112160655638556) (lf 1319067) (lf 1319067)) (node (lf 99740291233316286277107722) (lf 120959097602060) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 14764703786) (lf 16040911055) (lf 16040911055)) (lf 3391835)) (node (node (lf 16040452263) (lf 100067638165556) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262509764628) (lf 120959097602108) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577650871) (lf 134153707094086) (lf 16577650871) (lf 16577650871)) (lf 963877532305375248))) (node (node (node (lf 1188989884648439812) (lf 1080971125033140276) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12416639157) (lf 136355548954736) (lf 12416639157) (lf 12416639157)) (node (lf 1843423) (lf 294924) (lf 1843423) (lf 1843423)) (lf 8657969217)) (node (node (lf 1237127) (lf 1080987066810892384) (lf 1237127) (lf 1237127)) (node (lf 97926681115941660810297348) (lf 981894675970031688) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 990907372917112852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309875)) (node (node (lf 4362346525) (lf 7084387479601361141788) (lf 4362346525) (lf 4362346525)) (node (lf 1495245658989871172) (lf 12818284580) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 7852679251) (lf 7453367412465659838520) (lf 7852679251) (lf 7852679251)) (lf 3342691)) (node (node (lf 92487031319405306755432466) (lf 112162400469046) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2040033) (lf 945864786217418822) (lf 2040033) (lf 2040033)) (node (lf 136905641238713) (lf 9003056058540317540434) (lf 136905641238713) (lf 136905641238713)) (lf 918823944650850332)))) (node (node (node (node (lf 1597573) (lf 12215148598) (lf 1597573) (lf 1597573)) (node (lf 64324987412501) (lf 119859653066816) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956382669815962) (lf 1044950575089516626) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9298289549712696230074)) (node (node (lf 1171471) (lf 1080971125435793466) (lf 1171471) (lf 1171471)) (node (lf 137451705688218) (lf 900818887158333492) (lf 137451705688218) (lf 137451705688218)) (node (lf 106994141370981130044981282) (lf 14093533196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178761)) (node (node (lf 14698127515) (lf 9664364560) (lf 14698127515) (lf 14698127515)) (node (lf 127008023109831) (lf 8265123247394833252438) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958123) (lf 945863679390810148) (lf 1958123) (lf 1958123)) (lf 3227973)) (node (node (lf 1315079680977813508) (lf 918820091528314908) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1071978770998018190) (lf 108864469516330) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727329169461) (lf 13556596796) (lf 68727329169461) (lf 68727329169461)) (lf 3375485))) (node (node (node (lf 2483134469) (lf 14631329882) (lf 2483134469) (lf 2483134469)) (node (lf 1499191) (lf 117661435084876) (lf 1499191) (lf 1499191)) (node (lf 53332555702301) (lf 1098953083653881864) (lf 53332555702301) (lf 53332555702301)) (lf 1153060609606975708)) (node (node (lf 1224988445433233416) (lf 963882483530252364) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516143) (lf 7379562422871689527354) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1098969576328445972) (lf 1876069) (lf 1876069)) (lf 3293461)) (node (node (lf 10738704538) (lf 9297996761853464100880) (lf 10738704538) (lf 10738704538)) (node (lf 15638012103) (lf 9127583752) (lf 15638012103) (lf 15638012103)) (node (lf 2072781) (lf 11140562982) (lf 2072781) (lf 2072781)) (lf 3162451)) (node (node (lf 1035927981061849222) (lf 9298239962830412316700) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132995625029) (lf 1004411580903374904) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 127556503011396) (lf 2023543) (lf 2023543)) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 981891932828155950) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651925142) (lf 16643981396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053652125) (lf 120955406614536) (lf 139103053652125) (lf 139103053652125)) (lf 2023615)) (node (node (lf 945853788618670227) (lf 123158389325908) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 581699) (lf 9298077853035035983936) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 134148203708436) (lf 7047274535) (lf 7047274535)) (lf 3162407)) (node (node (lf 1826977) (lf 123155772080156) (lf 1826977) (lf 1826977)) (node (lf 113813212455051) (lf 12818284564) (lf 113813212455051) (lf 113813212455051)) (node (lf 1974385) (lf 882803388063383602) (lf 1974385) (lf 1974385)) (lf 3178845)) (node (node (lf 1433745) (lf 112162266251316) (lf 1433745) (lf 1433745)) (node (lf 14430134471) (lf 1004411581708681284) (lf 14430134471) (lf 14430134471)) (node (lf 70926621122617) (lf 127556905664586) (lf 70926621122617) (lf 70926621122617)) (lf 1080971122617221136))) (node (node (node (lf 13490004103) (lf 918841538581725238) (lf 13490004103) (lf 13490004103)) (node (lf 12953526453) (lf 9298023799943902789678) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 11945787404) (lf 1843297) (lf 1843297)) (lf 17249050849)) (node (node (lf 14429642899) (lf 1117024662070427760) (lf 14429642899) (lf 14429642899)) (node (lf 918844288368394372) (lf 8265123239698251857992) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642313) (lf 1098999263142838292) (lf 66528037642313) (lf 66528037642313)) (lf 3211577)) (node (node (lf 6510092321) (lf 8855274910680699322396) (lf 6510092321) (lf 6510092321)) (node (lf 13758980293) (lf 1564708) (lf 13758980293) (lf 13758980293)) (node (lf 16577896691) (lf 9002893914660080746552) (lf 16577896691) (lf 16577896691)) (lf 3375473)) (node (node (lf 133603213615283) (lf 136351656640566) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398278219) (lf 1098987173548294214) (lf 51133398278219) (lf 51133398278219)) (lf 17249018041) (lf 107212853379100)))) (node (node (node (node (lf 1597575) (lf 13087801408) (lf 1597575) (lf 1597575)) (node (lf 64325255864341) (lf 138551351017536) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057755) (lf 74768132964360) (lf 68725987057755) (lf 68725987057755)) (lf 14020102025499227619420)) (node (node (lf 9731956875) (lf 918841539252813888) (lf 9731956875) (lf 9731956875)) (node (lf 33539064504349) (lf 8855337974269622157364) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876163) (lf 990907372917112844) (lf 1876163) (lf 1876163)) (lf 3244301)) (node (node (lf 14698111115) (lf 136349106503696) (lf 14698111115) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 9298276029010826690656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250187) (lf 13556596772) (lf 16846250187) (lf 16846250187)) (lf 3162439)) (node (node (lf 10773348927598900822020) (lf 8265069172313467502620) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 63228026200147) (lf 105015306321970) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104933028083) (lf 15570108476) (lf 139104933028083) (lf 139104933028083)) (lf 3506557))) (node (node (node (lf 4630814725) (lf 16107462768) (lf 4630814725) (lf 4630814725)) (node (lf 65424767508519) (lf 136353133035596) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725718556701) (lf 101164197019656) (lf 68725718556701) (lf 68725718556701)) (lf 1007727)) (node (node (lf 9731956873) (lf 1080976073842098252) (lf 9731956873) (lf 9731956873)) (node (lf 1564847) (lf 8855301948771138011194) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 1044932977064558612) (lf 7852564549) (lf 7852564549)) (lf 3522845)) (node (node (lf 14765260957) (lf 7527172381168909221904) (lf 14765260957) (lf 14765260957)) (node (lf 15638012041) (lf 12817956876) (lf 15638012041) (lf 15638012041)) (node (lf 7584211023) (lf 120957419880486) (lf 7584211023) (lf 7584211023)) (lf 3391829)) (node (node (lf 10994736874783047434250) (lf 109962840309806) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 46734814781461) (lf 1044940129259290680) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 9002956971651933814852) (lf 16712130803) (lf 16712130803)) (lf 878301992559493136))) (node (node (node (lf 13355901063) (lf 918833290969448500) (lf 13355901063) (lf 13355901063)) (node (lf 35737953558581) (lf 131955757547606) (lf 35737953558581) (lf 35737953558581)) (node (lf 9298167940976811278492) (lf 2416082956) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8658067577)) (node (node (lf 10182981059645553156114) (lf 981902379597906006) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1630403) (lf 9298122889031309770816) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 1044942872669356052) (lf 16577798375) (lf 16577798375)) (lf 3195179)) (node (node (lf 1826971) (lf 6862999529118679597084) (lf 1826971) (lf 1826971)) (node (lf 8634004080183119200394) (lf 1564692) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657395039200723048) (lf 107764085456946) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3375457)) (node (node (lf 1974417) (lf 119858847760436) (lf 1974417) (lf 1974417)) (node (lf 9076798001593970114710) (lf 13154115652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417144) (lf 9003002010946742485066) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 13087506460))) (node (node (node (lf 900799099506311300) (lf 1008913531129298998) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1116998273120780468) (lf 7084387492795500675124) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12987084341976450695200) (lf 107756703416332) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17249018049)) (node (node (lf 1319049) (lf 6641530507245635469328) (lf 1319049) (lf 1319049)) (node (lf 1630279) (lf 1117004865827668044) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 97860561813540) (lf 136905372803303) (lf 136905372803303)) (lf 3522875)) (node (node (lf 15100813469) (lf 7600923335263932383260) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 120959097602084) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 115461069619256) (lf 16577880275) (lf 16577880275)) (lf 3506545)) (node (node (lf 8929043885775664726162) (lf 112162668904506) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608357357895706) (lf 1044946177043005514) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8389615707) (lf 1008895937198424092))))) (node (node (node (node (node (lf 155655) (lf 1135014318951071772) (lf 155655) (lf 155655)) (node (lf 31339638579237) (lf 136351925076026) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139035) (lf 14967079004) (lf 138003542139035) (lf 138003542139035)) (lf 16980599003)) (node (node (lf 13624369291) (lf 918836589504331834) (lf 13624369291) (lf 13624369291)) (node (lf 67623924949035) (lf 9297996781644673400884) (lf 67623924949035) (lf 67623924949035)) (node (lf 1153045214564941984) (lf 909834881834975244) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162371)) (node (node (lf 3959660571) (lf 95667175669776) (lf 3959660571) (lf 3959660571)) (node (lf 98531217785703672605851654) (lf 8265105228598277226574) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425608) (lf 107756703416356) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3440961)) (node (node (lf 15101075617) (lf 9150449837458353291292) (lf 15101075617) (lf 15101075617)) (node (lf 131405532717255) (lf 1004410480183771174) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 13153894460) (lf 2007157) (lf 2007157)) (lf 3252619))) (node (node (node (lf 1597587) (lf 13825761358) (lf 1597587) (lf 1597587)) (node (lf 134702591025331) (lf 119860189937736) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725718605901) (lf 990866690986311688) (lf 68725718605901) (lf 68725718605901)) (lf 16980599029)) (node (node (lf 13892706443) (lf 981894683016511560) (lf 13892706443) (lf 13892706443)) (node (lf 68723839311901) (lf 8855355988668131672116) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892515) (lf 107756703219732) (lf 1892515) (lf 1892515)) (lf 3408145)) (node (node (lf 33537050976269) (lf 7379508356586416799760) (lf 33537050976269) (lf 33537050976269)) (node (lf 40136939708425) (lf 1004393985495842824) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980517093) (lf 16375513124) (lf 16980517093) (lf 16980517093)) (lf 3391821)) (node (node (lf 88859811120685952352403462) (lf 1116978477548601372) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 133605092909203) (lf 14966734898) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641205941) (lf 1098999263142838332) (lf 136905641205941) (lf 136905641205941)) (lf 3441023))) (node (node (node (lf 1543577607) (lf 16913031292) (lf 1543577607) (lf 1543577607)) (node (lf 101717107957927) (lf 131955220676686) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977949) (lf 1098953083654209544) (lf 123709890977949) (lf 123709890977949)) (lf 2105583)) (node (node (lf 5570207763) (lf 981897981551394894) (lf 5570207763) (lf 5570207763)) (node (lf 11806492703664705601568) (lf 1135009369000935482) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 945857082320945172) (lf 15638241477) (lf 15638241477)) (lf 3522847)) (node (node (lf 188431) (lf 102265050841116) (lf 188431) (lf 188431)) (node (lf 58829979623499) (lf 778252) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194319) (lf 491562) (lf 16175194319) (lf 16175194319)) (lf 3490135)) (node (node (lf 11142328850567594852366) (lf 123156980039726) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135043605) (lf 778300) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 115462009143366) (lf 16577880247) (lf 16577880247)) (lf 918841536031588368))) (node (node (node (lf 1188959098322862084) (lf 1008905283517022260) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1405189058262908980) (lf 131956428636256) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 778331) (lf 134148203380748) (lf 778331) (lf 778331)) (lf 8658034785)) (node (node (lf 5838659603) (lf 1008926176385433690) (lf 5838659603) (lf 5838659603)) (node (lf 55531042086981) (lf 918844280784126024) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781959) (lf 14764703764) (lf 16577781959) (lf 16577781959)) (lf 3162419)) (node (node (lf 8191210140627507527822) (lf 8264952078723155656732) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 42336231399437) (lf 122606686879780) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105585) (lf 9003001997752602951730) (lf 2105585) (lf 2105585)) (lf 3514795)) (node (node (lf 92484965266054652776169490) (lf 102266795671606) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 2040023) (lf 1098986074036666436) (lf 2040023) (lf 2040023)) (node (lf 16712130745) (lf 134155183489116) (lf 16712130745) (lf 16712130745)) (lf 837759151358033948)))) (node (node (node (node (lf 1138821) (lf 12080930868) (lf 1138821) (lf 1138821)) (node (lf 64325524299827) (lf 113262583201856) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191345281055680184474) (lf 16376127604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16846250203)) (node (node (lf 9887580933094851559428) (lf 1008908582051905594) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 104466155454618) (lf 8265006135112823734324) (lf 104466155454618) (lf 104466155454618)) (node (lf 876647) (lf 13288128524) (lf 876647) (lf 876647)) (lf 3293443)) (node (node (lf 10537361555) (lf 109960827043856) (lf 10537361555) (lf 10537361555)) (node (lf 113812943986823) (lf 1117015860944044116) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449960491) (lf 134148203708452) (lf 7449960491) (lf 7449960491)) (lf 3547567)) (node (node (lf 417827) (lf 8043681221830785957916) (lf 417827) (lf 417827)) (node (lf 1071978770998051014) (lf 1004418176765280294) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867061) (lf 1098986069003108412) (lf 68727597867061) (lf 68727597867061)) (lf 3539321))) (node (node (node (lf 2483101701) (lf 14362632278) (lf 2483101701) (lf 2483101701)) (node (lf 134152768102578) (lf 138551887888456) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725987057749) (lf 9126969352) (lf 68725987057749) (lf 68725987057749)) (lf 141304224719069)) (node (node (lf 7600842263877932630150) (lf 927853686511222860) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 532543) (lf 1135006070466052148) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 134148203511828) (lf 1990851) (lf 1990851)) (lf 3522833)) (node (node (lf 85837127537679366701088780) (lf 9150404794865009737744) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1477220814650114056) (lf 1004411577682149384) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1974477) (lf 101166210285606) (lf 1974477) (lf 1974477)) (lf 3440975)) (node (node (lf 819750800901554310) (lf 9298140883638609985564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1089988771729391762) (lf 1044940128856637490) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1117027414004498612) (lf 8117477227315245695044) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 1335363))) (node (node (node (lf 4765048839) (lf 927848737299611694) (lf 4765048839) (lf 4765048839)) (node (lf 135801968418983) (lf 14630469716) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218701) (lf 9002893888271801679880) (lf 139103322218701) (lf 139103322218701)) (lf 2056383)) (node (node (lf 12013756563) (lf 117660831105108) (lf 12013756563) (lf 12013756563)) (node (lf 1153027620231119008) (lf 7527172407557188288576) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892455) (lf 491540) (lf 1892455) (lf 1892455)) (lf 3260709)) (node (node (lf 1319063) (lf 113260167282716) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 12818087956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 15570108458) (lf 16040911023) (lf 16040911023)) (lf 3473755)) (node (node (lf 16040452239) (lf 102266661453876) (lf 16040452239) (lf 16040452239)) (node (lf 1761367) (lf 127556167467068) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 9002956972751445442630) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 981891930814890000))) (node (node (node (lf 1188989885118226438) (lf 1135006073083625524) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12953526455) (lf 138554572243056) (lf 12953526455) (lf 12953526455)) (node (lf 1827035) (lf 91263491948556) (lf 1827035) (lf 1827035)) (lf 8657838145)) (node (node (lf 1499287) (lf 1080987068958376032) (lf 1499287) (lf 1499287)) (node (lf 97926681115943859833552900) (lf 1008916274136907848) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 1044950569250865172) (lf 1908841) (lf 1908841)) (lf 3326259)) (node (node (lf 6509830173) (lf 7379535384781250838556) (lf 6509830173) (lf 6509830173)) (node (lf 1495245658989871116) (lf 107764957872164) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 7852679219) (lf 107764488110136) (lf 7852679219) (lf 7852679219)) (lf 3211625)) (node (node (lf 102816619602099) (lf 12214501430) (lf 102816619602099) (lf 102816619602099)) (node (lf 2040009) (lf 1004418178912763974) (lf 2040009) (lf 2040009)) (node (lf 16712114361) (lf 9003056064037875679324) (lf 16712114361) (lf 16712114361)) (lf 918841536836894748)))) (node (node (node (node (lf 1138823) (lf 12483584058) (lf 1138823) (lf 1138823)) (node (lf 33538930286629) (lf 123158187999296) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810525) (lf 1098993770618060882) (lf 1810525) (lf 1810525)) (lf 2072701)) (node (node (lf 3154255887) (lf 1135009371618508858) (lf 3154255887) (lf 3154255887)) (node (lf 35738222026805) (lf 7896107282434980642868) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892581) (lf 14764703756) (lf 1892581) (lf 1892581)) (lf 3211529)) (node (node (lf 12550627475) (lf 117657408552976) (lf 12550627475) (lf 12550627475)) (node (lf 118211393151111) (lf 9298167939321234718810) (lf 118211393151111) (lf 118211393151111)) (node (lf 2056427) (lf 990899676335603748) (lf 2056427) (lf 2056427)) (lf 3260741)) (node (node (lf 1315106070263537698) (lf 8043699236229295472668) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 8781650092016033906830) (lf 778282) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389300) (lf 990902974870536252) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3391869))) (node (node (node (lf 4630618117) (lf 15033720928) (lf 4630618117) (lf 4630618117)) (node (lf 31339772796967) (lf 119860458373196) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 74770817515528) (lf 68725987057693) (lf 68725987057693)) (lf 1056891)) (node (node (lf 1224996691971784716) (lf 981896882039767116) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1581247) (lf 7527136375461634375738) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 97860561813524) (lf 7852597349) (lf 7852597349)) (lf 3326229)) (node (node (lf 120957017759898) (lf 864770298930003984) (lf 120957017759898) (lf 120957017759898)) (node (lf 13490512009) (lf 14966390792) (lf 13490512009) (lf 13490512009)) (node (lf 1135039063198040268) (lf 107763280150566) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 3227987)) (node (node (lf 8486322024707295297670) (lf 9298275991627431346204) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327672045651) (lf 12819300408) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 134153572876356) (lf 8121147479) (lf 8121147479)) (lf 810737552788455440))) (node (node (node (lf 11208351879) (lf 1008913530592428078) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651826838) (lf 16912449620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520908) (lf 127552476479496) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 1958111)) (node (node (lf 46732801187861) (lf 131954482479188) (lf 46732801187861) (lf 46732801187861)) (node (lf 614467) (lf 9298086860234290741312) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 13153894420) (lf 7986798631) (lf 7986798631)) (lf 3211559)) (node (node (lf 1269911) (lf 131951865233436) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 107764957872148) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723048) (lf 11945869362) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3244381)) (node (node (lf 1974447) (lf 113261777895476) (lf 1974447) (lf 1974447)) (node (lf 16577650887) (lf 909834889686761540) (lf 16577650887) (lf 16577650887)) (node (lf 66528306077753) (lf 134153975529546) (lf 66528306077753) (lf 66528306077753)) (lf 1134996725959720976))) (node (node (node (lf 9731907717) (lf 927848737836482614) (lf 9731907717) (lf 9731907717)) (node (lf 136902151184565) (lf 6863008549512073887796) (lf 136902151184565) (lf 136902151184565)) (node (lf 1585337444088922204) (lf 101159096745996) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 17249050817)) (node (node (lf 14429905047) (lf 1135039060579942512) (lf 14429905047) (lf 14429905047)) (node (lf 8412634141899923931268) (lf 9298276015816687157320) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196226605860044900) (lf 1099005860212703252) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3277113)) (node (node (lf 1319069) (lf 9150422815860589019164) (lf 1319069) (lf 1319069)) (node (lf 14832738507) (lf 778276) (lf 14832738507) (lf 14832738507)) (node (lf 16846332147) (lf 108863999754296) (lf 16846332147) (lf 16846332147)) (lf 3441009)) (node (node (lf 133603213631667) (lf 138550679928886) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278171) (lf 1099000917913403462) (lf 51133398278171) (lf 51133398278171)) (lf 16712016057) (lf 963859940924637212)))) (node (node (node (node (lf 1204363) (lf 13423108168) (lf 1204363) (lf 1204363)) (node (lf 33538661720085) (lf 112163608428616) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555816989) (lf 74769206706184) (lf 53332555816989) (lf 53332555816989)) (lf 14020102025499227619388)) (node (node (lf 9731956871) (lf 1008911880586788928) (lf 9731956871) (lf 9731956871)) (node (lf 68723570860085) (lf 9298059832039456702516) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876131) (lf 1098993765584617484) (lf 1876131) (lf 1876131)) (lf 3260685)) (node (node (lf 14698373275) (lf 138548129792016) (lf 14698373275) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 122606687084582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980517099) (lf 990902974870536228) (lf 16980517099) (lf 16980517099)) (lf 3342663)) (node (node (lf 1368103) (lf 9298086840443081441308) (lf 1368103) (lf 1368103)) (node (lf 102158438020456222141603906) (lf 882810542271004722) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641320629) (lf 16375513148) (lf 136905641320629) (lf 136905641320629)) (lf 3539325))) (node (node (node (lf 13221568645) (lf 16107724912) (lf 13221568645) (lf 13221568645)) (node (lf 30239992635415) (lf 138552156323916) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718491165) (lf 882780298319200264) (lf 68725718491165) (lf 68725718491165)) (lf 974959)) (node (node (lf 87970662170760) (lf 1135019267223158860) (lf 87970662170760) (lf 87970662170760)) (node (lf 1581121) (lf 9150449853951027707962) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 1098976173398310932) (lf 7852564517) (lf 7852564517)) (lf 3359007)) (node (node (lf 270359) (lf 1134986279256752144) (lf 270359) (lf 270359)) (node (lf 1044945627757707400) (lf 12818137100) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 127554489745446) (lf 7584210991) (lf 7584210991)) (lf 3424597)) (node (node (lf 10994736881380117200906) (lf 112161863598126) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327135158293) (lf 107764957872188) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 8560280149878373056580) (lf 16712130791) (lf 16712130791)) (lf 837759150552727568))) (node (node (node (lf 13356032135) (lf 918841538447507508) (lf 13356032135) (lf 13356032135)) (node (lf 66524279136309) (lf 136353804124246) (lf 66524279136309) (lf 66524279136309)) (node (lf 1135028616763637916) (lf 101158828015628) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 8658067569)) (node (node (lf 10182981059645083369476) (lf 1008923977362178134) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1663171) (lf 8855446067257749012544) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 1098986069003108372) (lf 15638257863) (lf 15638257863)) (lf 3244331)) (node (node (lf 1237135) (lf 7084360458003596869660) (lf 1237135) (lf 1237135)) (node (lf 8634058123378647646346) (lf 778260) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 202318730371176) (lf 8117477217419641045042) (lf 202318730371176) (lf 202318730371176)) (lf 3408225)) (node (node (lf 16174817425) (lf 123157382692916) (lf 16174817425) (lf 16174817425)) (node (lf 15101255881) (lf 14966882372) (lf 15101255881) (lf 15101255881)) (node (lf 16712130805) (lf 120960372670546) (lf 16712130805) (lf 16712130805)) (lf 878297595318222876))) (node (node (node (lf 2885787659) (lf 1080971125167358006) (lf 2885787659) (lf 2885787659)) (node (lf 1531963) (lf 7379535397975390371892) (lf 1531963) (lf 1531963)) (node (lf 1585337444088922144) (lf 108856349261836) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 17248952545)) (node (node (lf 1515681) (lf 6862891436130552741904) (lf 1515681) (lf 1515681)) (node (lf 47834058006599) (lf 1135019264605585484) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803273) (lf 11945787428) (lf 136905372803273) (lf 136905372803273)) (lf 3277117)) (node (node (lf 1319057) (lf 864776895999770652) (lf 1319057) (lf 1319057)) (node (lf 61028197556295) (lf 127556167467044) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 120958627840056) (lf 16577880243) (lf 16577880243)) (lf 3539313)) (node (node (lf 8929061900174174208146) (lf 12482936890) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510733439179) (lf 14094426194) (lf 121510733439179) (lf 121510733439179)) (lf 8389615675) (lf 1008913529384468508))))))
set_option maxRecDepth 524288 in
private def p23084 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39ce0c88e729a530ae46944eb584ea1ce2718c4eb1c6139660b9847c9c3b19bc70e41ad8a263962054c0a9035938d62c28e349c0b064c702430985aa0c22308c2b90c2137de2268df683a30af40e8439788e60e5a17bc2db05ed1036237840c85e70b6c179436185be0d821adc2df06b50d6616f8358872311cc1c8438f88e60e3a1cac4730729094e15d825284af0aec12b4259857609621d5c2e107550a4615c8290851f0ae414741b5832206d20d8c191036106de0c881b683f3064c0fc41fd832607f21d9c2e107650eb617083ac835f06440d7431f85ba0c7a1eec47107b9094615d825084ab0aec12a4201832608020fdc19303f507fe0c981fe86430b74190431d85ba0c7218cc2dd06310c6e16e831a86bb0b7c1ae435f85be0d7a1d8c2e1076110562378414882311bc208440f88de103a209c46f082537d616f8df4890f11b42434ea385ba3a8a74ec2731d3939c61708e709c33064c70c4e0b8576382a0d9c4eb03653ace01d82ec9ca7394c1764eb1818e35023a3c7670e8d3abe08981349d5b16643c1c2ed0e321e0a65ac0c51a8132c66588cb49d5704d408a84569d531ad43c146eb89961baa753c51f0a4e12ca752c11d1bf93a8e02f84eb06413a860c986090c060802052c0a9014a00a2176c2d305d93a7e252801d1c4d3a7615d85c301de095269cc4650cde11ea659c2991d350ebe17083ae996332c465983c71a7132c61df83bb19613a6e2188e8a9d3305b414c8e97820e04c274ac3bf1b7136ee1e383bf1b753a4e08e809d02cd3a4633384691d120e6c3a5874d0f461e643ae874308f604fc1e84e8f8986141a746c667086230840b7876902621af638786bc9d1705d473d4e89821a18041cd83fa9d0f05fc0814d178c120a42656ccad1a2a329c1dc8d1688ff119423f42f9807e0be2742c47108da0fc2741c4e10a0d3a062a28543096539fe15d80ef04a139f60b784311bd71194333847b1b471764621c7610f171e343c54c2188ca05bc218847a90331f7440e883b18422062613c16d13fe2944610c2991cf530766108c27025604b460e4c279866049c6134c2b89c2140a610cc2b184204a46214d8f99ea37041de8dea9a830b4c01d80df1ca60bb21d7c585075d34ee0888134996b32d46a083bd1a75320e66a8da3077a363a1d7c0d3075d31866418c61077a31f273dc4650cde11ec70f82c685270ae41494e79829a055c08146e18e021b8273bc15502c6040a73ac11b052939ce02981b49ce311bc23883aa9cdf13a4272865a83d7063c0f54e6d82ee040a694c609052532b66948cab076a32b2694c3c3077a34a2167c677059d39ae17083ae8ee3134c02584fb00da1dc434cc75b0d3139a607782569ccf064427081b08e730adc0c082ce8dc71ce43714571812e072226bc4d70ae2090424a81a50d221db214ac2b90529399615c86090529398e32e858f0c41069e0c58049034d398625c84fa8377063403f81ba8a97153c2a584b285d30b4c1744e5f831a01fc0df4e5d865612e41764e5b857215dc2bd82909cb3063404181be8e331d6c38c4e57818e00e411283bf1c0639566ff80de8d6b1d6c35a4e538e361ade38086b69ca3128425186149ae713ac6b94e4f81ae04c20d6c64f0c9a06b40e84e4d856e1a0c0c382ce9c971a0c2434e498cd614fc2d94e478a7e0ad404b81c69c8b198c162447d88ca19ac23e4e438db61b22720c6e70d6117ce16e847308e20c822f2c5e50be6196a71fc1d1010a02b41ae4e3d810606f2373c7910dcd38ee0bf8e39814602fa71bc4b30b3a14da71ac0d30765090e15982429c3b0abc70e4e3385ba016405683208367064402f81cd036538c61238d729c5f1e8c3714e2d82a6059405f412f88ca11f40978e2b8ebe1ae63cc86b89c531ce439546058c0a180c2594e27832206ca6b9c1911ae5389615b82ce9c4713142f685029c43051405b439388e602b41c94e1f8e161d963b387649c3b05d41644e1b88de0ae4309865a9c33161406981fc827b15d425985bf0b5d04ee09d814d0279066e25d819a8613136402783089c2f066470ac06b1c271b2c34bc7930d2d3846025806c9c1f182432d41978312065a0cec189006a0672706c18904420672705c5cd01ee0952704c18903391c8e39187910e21381e00b800f00f938162c1861303fd380e25f8225033938060b7814b08f61afc3d1875c9bff1b3c359c7730d6537f630384108be3178c2f8865a8c23184414843938aa20e4a6fdc4730aa20e5a17ac2db05e937e6077826d02051b6623983928d231a4436c476f8c8215743d087398f461dd238ec7910e450bee16d82fa8d131a2438e46db8f221b6a346c68d0e711bae1bc82fa8d171a2c3b746e98d1a1baa36ec2db05f11b5e36b87930db91b563c886d48dbf1ba43c386de8d571d8c076c77b0d5503ae07680eb005137de3038115082135ee04b80b89ae7017c0da42c7855e0b1a349c53f0cd6119c0b9847d0b671d8c34987790ab516b62d9849b0b5927d66b9826304ba27d26b9ca1b04be27a26b6cd6d1ae60d9c6bd4d6d86d20dac6b64df5822204541af419983120662614cc291bea081410b8cfe9beb355c1038d08990b31cc6348213190937ce45b839b116930a66a98d05041635a260fcc1f185200ac0178c5c9853307c61480351839307e01680330072307a6f8c1750589) (ReplayFast.packedGroup 6 0x1dea7d1c2b10bfe1b1a7d0c15102b204d27cfcf9f15120a6c53f4f9f853e0a9455a4f9d853603a42dd81e504ba090c3bd86f10e053e6e7888198874f0e9c1ee4f2b8b063caa7ccc5ff0c453e5e6628d83044a34127cac03903293e4e35880de9ecf05cc04c8f6708fd3e4601784bf04363e3e0368e131c113e3608f861308213d8e3308f629f17027404f80289f1301dc03980289f0f041c2ff82888f0f061c3c34f858b9609627c1c41b0686374a7c0c66f1efd3d060b98f409eff05cc23f42458b7603a41224f7d886e295a7bdc4f514cd3de607b83dc9eef16dc2ed40cd81a203340b34f7584ea040a76bc551015a0e5237dc0a71dad0a2e14586fb0e091c4e38982ea9d9b05d47664f738c023bca7b8c1131a5124be12e892e9edf0234706450b8d8e3cca284c509092e142a710c16b0d5a1aec7104d7b811a05ac6bd8f6d8d5602da361c6c3016d3dae02481a49ed305bc6bd4e058c96381412a4f6787023d9639887629ec73adc72586209ec31bcc3d24f5f85c20b7c2074f5b86a23d6a78ac59501ae33d2397cf150e5d3d7608c81669eb7190c323841302b21b627acc10907f53d5e0ac84128d471a8c38d471389f61a2c3894f2182fa3c827aace4b1d6d3d4e01f82f49ea3045422381389e9f096c0814f4d8e8a1d827a5c1151e8d3d263a6875e9e8f05dc09c4f4584de39327a1c2c702661aec3854edb8cea3b6a7a0c099016d3cfe78882ec9d7f19d475f4f3d86820e4a79dc08d19013ce6030833e821f043c09a4f3781e20f72088c10f022200a279ac11502711b0e07686c28e5b1d343964f338eea156a798c1131cc93cbe2e2865a9e5b0d0c2a083809e5715fc32d41c78a82071a794c4fb1e4f1a2c3654f258e161d9423f4e0d812e14fc7064eed854e3bb272bc16b1af60a8472b4f23812e02da783c2a71e0d3c8633f84869e3f0b946d64f1d899a1b7278dc6631e330b1c78bc6230f021c1278ac74507a53b06760855a9def19b477b4ecf8cea113c7614145828a3b3a789ce091e231b4c38d4f0f8d5611fa786c15f02053c2e300834307f93c2604d83829e0f05b421b8e7a9e0b184c20a4f038a5212ca780c5bb01d20f4a72bc5ff086e198472b4eff81de095277ec09907060ca42ae4efb812e3b3e1638ecf016d3be629f8ef79da63bd6762855a9dbb197c21f81090bfa0d0c3118edd07f93bce08683fc9de3014c7134e219c4204ca777c4cb05e53bb633182c69dd704542094ee98a7a0e02773c3bf1b613b96275831e9dc7056405f4ee1821210ac76fc5fd07f93b76380879c9db7113c76cc183090d3b5e1aa80889dab05f422884868c73047c30984128abf0c2c1c845598abe18e42ac4ed382da3b4633682c69d9f1ab43854ebf88a63afa766c66f058d3b2e26285069d931de42ae4ec7826638ac75b4ec58e1a1dfa761c185090d3b0675c847e9d7f05f42434ebd821217f41cd83fa9d773adc75cc7650ef93ab635780b89d2715040e44e9189c239ca744c5fd07f539a61b38d129cbb1d843a283d09caf188c725c7810ebd391672c86ab017138fe38587651d6d1b8637086c49c7b1b1c3ae4e378986140a70bc14b0ed9383605b855b0d5f1abc3bf4e03897a3ab2700c4c3185537c604c80b89af7198421b8eb68f5b034c2c281fe8f57132471b47a988ca3802349c41b0d251e9e2db8e908f470aec73444d78316135a3b8c3290ee104be0b7812e8f330b7c71f4797805e385a23dc66708f51e4e2378e928f23119c744478d806239722b8c2b50ae11e1e2368e4a8ef70abc72247678312395a3adc5131c791d4601c8e028e1f12fc706419b8312066a0f3c18f03cd06560c4819485930abc16441c7856a071a0dfc18d037d06f60c681bc869f0b5c1a7430382e235ea16ac2d5060509161598244834b062c0d241a38316068a0e4c2b5039107b60c781ec83d3063c0f443a3855e37c2162c2af05890b0e15782c285d70b4c17542ef85a60bba16cc2d907450c1616a8304860f0b54183439f85b20e7a1d0c2d907410ff623383fc870311ac1c046c18e1e1b02386c70f0e191bf638786fc8de71c3c37946e58e1e1b92357c70f0d5d052e3b3814a8d771d9c35d47298ece1ca2399c7670e651c063b387508d5b1d9c35646d38e021b4a351c7010d451a6e380869a8ddf1c04377400b8eb6002a350c75b0d411cee3ad873a8ef31dec3bc47318ef61cc239fc78d0e7d1d163c687448e431e3439047818f321e5a3a6c7990e991cf63cc873c8e4f1e6439346fb8f321bea363c7a30d8d1a3e3d1868e8e971e8c3a547418f461d02395c7a30e551be63d186f88de31e8c37847738ee61e023acc7730eb11bfe3b986fe8def1dcc37b47578f0e1d5a392c7870e491a763c3869c8deb1e4c37a44958f221252343c7910d0d1cd63c887348c831ea432047a58f5a19023d0c7a50c811db63d586408ed71e9c32046c78f42190224ac76b09291b163b6849482971b140a546c38d86052a360c6c702951afe360814a8d1f1afc0a5400b8d1e002a343c68700150a26158828885170ac414543fb88ce0fea1e8c46907a10f4e23483d2870b11ac1c2438388d60e0a1a5c2d706950d3616b834c874b0b641d24eb788ca11ea23bc46508ed11e623284788dd70b6c3754ea588de3a9269cc1751a71345e15c8d1685f30b6c17c4dfd88de37f2167c2b7059d)) (q (ReplayFast.packedGroup 6 0xc1c7ca86d10d6a037c1dc8b5317c52d2e251849b0a0d2ce65ae8b3916962d12183c0c1060d2d2e01e82191c121b4435a8fc31696031c1de80de96732d1401e8fc316ba2edc5a78b3917fd2d3e5a78c0e96a718cc2f585a89673089459c4b4f85720aec2bd822703f52ce67048b2d877e031c72a434d87ea0d32035c06b17163ea471682bd056e2cae29781e0964b0af4591c2b714ef38b40f046e19c263e521bec5791cd501ae5c58e6700d50c1e06382b905763f0c100857b182d08ee10d8e088473144c37081ac80d73f6403581b7836e12ec25c8b6e836f2f942608b7e80d73f645c58b53047601ac7d48fd717e62f9459c8327009600f415d82bd035e06c47fe80170942133c5d78b991c122f3c36482810db61a240d6830717fa0df41ae406b97163f6411d823916a601ac0db4345894214da035cb8b1fb229dc2e88fd705760af47d481b1099e0d1415e8b8b057606c424b8fa91fb23f5c5e98be716561694194806a94ef17447eb82bb057a3ea40d88ffd099e29dc5e98b2b173e0ca47948fe094ef3f5c1a2c03d1c122cc43658b2d0d160cac73041b797163f6411d8b53036e0d14169803d1c121b4434c871914ee0cac3c683c71c222ecc5c54a7796a608ec7d4803d1c121b4438c8fd7165a0c9459182ec868b2e2c7ec8345164a38221a2cb8b1fae3f645e984d30d961a2c1a28ff309f10d16365868b17163f5c7ec8bd309a60d147f984fa868b1b4434c8b8b1fae2f4c27a8fa9165600bc70841b797163f647eb8ff114ed01ae5c58fd71fb22f4c269818905760af40cb86c90da21b2c36d86990d1613ec27c85550cca14dc2508519036e2f5c5c9804300a61d6c595853f005e0d140354a7797163f6411d8a7716b22cac0178b4e96b33ea45c54b4f97163f6411d8b53032e1b4434c8fd71c222f4a59dc4c90b5212a429b4b25805e3fba53bcb8b1fb208ec5a98fd7007a3824368871905da2c945fa8b5909920ef41e18bed17e215e453b4b2597163f645a9823b007a382436886991c223ea459943459f4e1b8c2b8423b96de2d4c5bf8fd716e20c945a7823b16fa0f0c1a2423b96de08ec15d82bd16762e042648b2496772d3c5b78b5316fe3f5c5b88325078e0d1615d82bd0362128c1a24b258c663fec2d44a79899229de31985a8868b0ae415d8d41018203141008b68847717447eb8b7116fe3ea459280310ee108e65a98fd705760adc7fc834516de2dfc5b88b69064a29dc59d8b7b16d60fbc1f683e7151229e454a8a97153608e411d8e5d169d2dee2f78b3b96a613247eb8b7116de2dfc1928ff916d22d3c0628d41077a16bc2bc8b7a94ef3fe45b48b811fae2dc45bf832516522d3a1a2cb531fae0d1453b8bf317a62fd47eb8ff917423ea45968b5906562ca253bcbb114ee3fe45d78fa916720c9c60d8b6516530f1c65a4a7794ee2ca42e88b31807a40047044b2985760adc13e4b23878e2c8a53bc325007a192432a85f913c63ea45d68b3b0bae2ca21a2cb531fae2efc59880390b0e2d4c7eb82d317520d145f98fb50656382436887190f1a0f0c5ca8bf11fda29da7dacfd71fd50d161a28325064e3ed21a2cff5068a3ed27fac04b17813fb62f7895e978300e47c74b3196a63fd45988bb3064e012c01e8f8e97673f5c5ac4a779fae2ecc5e082b905760adc1408a7d14ee29fc13083ef13c53ed67d48b3896633ea45914345864a3fb401e82d309920624327815b05760af470486c90da21b2c34487190d160bac7da85d10b5a16bc31984a30ad212a42bc81b7092a1044021801700a60c1c1af834516613fd67eb8bbf97a62ec65f28fef005e0ca45d6c04b1f1d2d4e1018ff916a62dbc5cf820b177d2d4e5a982031ff22da45a7820d16d92d4e1018b531752082c1088b5497533fe47eb8bb11fea2ebc01e8199064a132436886cb0e321a2c1768fb50ba216bc2d685790c662ea41da8bac96a7080c7fc8213044a2d4a801cf2709ed4006365868b1f693ffe79f8e089ffb0ae415d82bd035e00641008ffb894606c27fcc2b905760af40fd81f9094600640db4ff785720aec5f38fbb173d3fd615c82bb17423eec5fa4ff19fe22f4c7f9c3291fdd3fc67eb832506563faa048c07f01213fbe7d48b2a9fdb3f5c15d82bd099e134c0db805316593fae7d48b2c9fd33e6c1754fe7805e06641948fe580963f8e368869900d93f665c582bb057a3f6424b81b09fc300bc109819a9fbf004417d4fd99fb22e2a7eec4bb1e52066a7edce130331052e235809b029537fe06282111bfd3f6615d82bd05f600340d7400b80161b427ebc2bb057a13ac02f81b69ccf0aec15e8e669e273c4c1774fd58da21a8404942d589a60b527e9c3d51fa3015418f4fcf85320a9c5634fcd867214227e5c6cf0ee6165a7e4c33905e53f1e2bc85a89f8b0ce426382f29f870ae415d8fc181a616141004fbf8a3214da7dec03f05ed000e0018005037e1b7c0f64ea981be3aa42cc4fbb8af607ea543c299150d1b3603f80928d3b1a74366495f8c6616b24aec95f12ba0a6c4b44dff81be37fc0cd4fb989960de41794fb7899a0be27d5c0391f553ed619284d31cc13ece1ea833509be0c7a7d8c4cd1f5f0cec17c4fad83d61bb435a80de9f57037c35986cf1c111e162cc87850da6382272ec3c3077a397469c4fa985760af402981ae9f4f14fc2ad4fa5854a) (q (ReplayFast.packedGroup 6 0x1afe26086be9c1f00dc70744d1897213425d9c2b91765306e01b8c1a82970ad40a54eb583023dd2759c09b1e5939ee0868f0a9cef05c47914e7382e639ea65ac4251d7911ee232847a9603130465a45c588762c020f3c03d03cd0e9e2e283a69c870a847c34df782da3bb23c6c17d1ea10b4e169878c8eb706343ad43a38cde0e8a6e5c6771d6935962378df6996b00f41754897996a359444b82991009359614d82a70fcd32d644188a105421faa628c3ff06bd312626285eb067a3a0a5abc4db09ba196a113c57b044e16ba103c20716ad2fde2dc824297e7111c7904bef894a12742804beb80ba0c6a5e1c515098612ca5dac4e306392e8e02c816697230f041e38cf2971f2e3c5c88b85065236d25c8cb8318952e3e5c78b8318912e3e5c28daa97130c9468d4b879b9a0c946f44b7196e208441128d6496e32dc46754b8586560c9c6e54b8398ae0c94628400380d62ef45cc8baf050208dc0014b6f9fb6019a5b3cf2b03fd2d4623980a302cd2cbe0c882dd09d61812593c41f1d6d2c8614b829912cd2c7e29e80990e161c2435687330ef23bf405c47938a9212ca3c7c44306a23d6c243814d02a2104c32686d88ea3025c7b68e588e77026429e83828e3715ec2d44711810e10141af46bf807a3c4a35bc17f0f263e242378f5c8d6705ec712469b8f223d2423c413182de04c22f9c56f03d513461928eb287eb0fd41b4899688c715ec2d543a59f360bb21a6c3f50e760d3216cc37917e5036e0c487511c861d6a023c02f1ca90116123827c80631e3c704402d899e13542698031164e17cc5b084d509a600c4593802d099e2e245b38211043201145b78b8480632d8426984d500621acc5c8404588e211cc5c7403189a613545a88b21170e0cac0188b1f09a21224248846317ea2cbc1de80c705da1c4438d87350d6e1a6c16c83a501b60424038806d02d6011c02286bf07a52c8626984d5099e2ed45908b85005a134c5b3821717852c865b084cf176a00b410184d309aa1acc5c885ef099a16bc2bd8ba304222d9a359c02d044a2d9a016c4d309aa1acc0808b2716c2134c26a8b831722133c5908b87176a2e243598489092211c4237802d16ce382436486d10dce1ad45f780df165e2fdc1d640df818e0efc06f4bb588e211cc19983189707134c5908b870d6617bc5da8e849643134c26a8b6116420f1c1de8beb17212c865b084d309aa1224238847316e62c847518cb517062fc47588b2e96432d8401d84890d66134c26a8b2117222dcc17687110dce12442678b8917de32d45d1857b044e07f45fbc01903692fbe11a8247174603140f54b2196c200ec5f78b66963f11c42398b211d462c7a5f7c4891ffe122424884f10f092dbe0298b6e97d72fd45974b8f97463a8c5c14b2f88e211cc5c78ea317dd1ace73b8b2f17e2134c5fb8bef16a239cc5f580c70912037c35986cf1c122d9a739c4d309aa0ef41df8b871f622e425f5c03916cd2cbe0b1865304aa134c26a84cf1cee2fdc7398b888087010c0364b2788e211cc5978ea3164d2ed61998bea970b11c42398bb51d462e1278cc02f1fc53c3e7ed806c8d2b1b5434a4b6788e211cc5b34b9f876a0d945cf4ee580923e3a771c24703f53b2609680929ccf10ac21b8b0a8b3315b42cc479780921e5a351c2ef0d46024a730c12308b5395625d81989c8316e43634b7386560c945f58bf7166d2d9e26a84d316ce3a8c5b94c1786463a1259fc57b167d2d6e0ba866f0592387c69c4b5188e211cc26a84d316a23a8c5ad4bf788e211cc60b4bd5813205cc78780b8970f11c423984d509a62e1c7518bd4972311c42398b911d462fda580c46d08de10942188b00833b12ec0ce4e358bb21e2c3b54bf388da05540ae846f17e5384662185dc8d7f1d1435f45f380aa17ca707c36705dd308e236846f13522c3420f8b1097e311c42378bf098370dac17741c78136071a60bc33717c9303e0b78eb717ff3ae42ae4bfd9d921c225fac5791ce12fce09a845897e30b8471a4bed88de11cc5f3c51906b12f9602a831a8c4b19843124145887e02340b5865f054e05147a149a3883a268a5f1c613023e0a525f0c6630bfa3c625ebc05f1dc92f4e232842f0b1a11ec5dfcc430bb52ece3398e0e976339040f64bad819a39aa5d4c14d1dc50d36040836906991cee24983a48d3f1acc34f46ed8e761bb25d0c60708192e7e1fa8af8972b14641ae4b9383121d425c5c0ff01f6059a5c0c457022a11825bec11508292dee003806c96e3084c65d4b6f848e06d25a6c4d51ed51ba6269832909f512362e68f7883cf00d40178c228013032410581ed169a3822001c003091a065c36486db0dce0022001c1e900061ba43678194801307a40f38493001206fa5aec4c1007a38225acc669058a1bbc2ed4b4d8dce1b225a2c16d1e852d06064857307490c1e1838bc4967f18cc59ec4c90b610c1e5ba8307168a2d0459e803d0982082c0628e090d921b3c37386ff16b208a41188b3f03da15a42f784c914f216a45a6861702560aaa5accb59167f0a0459f4b598572273a5abc23704cd1e3e36886b501b11bbe386878e8d8b07b437786c496a719a42ed878f0e1a0b225a7c0c500763eb2348c6910e352ce61508ab8860f0c1c5ba44b58daa068a183cfc303c62ce425a81b7098212fc5f08ff717ce080c2bd8b570072) (ReplayFast.packedGroup 6 0x193461a902506663b1431982fb001e004481983e5082639ac6138ed11e22346461783b918a53c4665483b91a413b466e48de518aa384c6914ec58c9a191c31a82310dd6004413682009d6341ec50c4ea59d1628a270ac0bf1c722e3c04f8bb49c2712ec194804b1c2927b651e8a0d04c227b26c2c3d501a92eb65d48bac9aeb34b47684d71942e27c41308a689a8305d40b789489a5b3b1475c4d2b9d4a2e524a9c41912a5309e6138a4f14a2106c5194d19805e41c4709819496bb2d74260803d1e7d332e25e8eb0998712f46964c5b9986332c1dd8cc6989f031c1de8d4096032d747888b009033206441d8175103931361198247046113962728e26986b14548128553207e2e148104c3198620f1c1de8d84986335d41df8d70985b31346168c31077630d2626cc4d078e0ef462d4c4d989e0efc6264d15877a34aa613c951184e2842653cd15194e0efc68c5083823e34a2840ca0b14563bdc4a5507f89b641f62618504a0f7281414c89568f2f12ec3cb4b6f80922dba83ccf3707e1419e14c9066a0ef282c5118a29129632cc4fd4f2d9e5a29b283aca1712aa0a645014ff9905620dc40d87db1966205a61ecd6f187a0cac6c04ec1945a282c5158a290cd205d47604c3b9ff230ea839cc411b3a0cac6c34e15805e38547044939832624e2701c03b078e380a069c58501a541c60178070a0df12ec5e0506d84c22d6a5fec66d17fa3b4a835c41f15f141a60bf90530205419e0838b44a0cb040c07883f0a0c703341d64bff9fb613d45ff506189ea1572676cced0776336a82fc66d05911aae26086aa9d7319b42ad45599fb23ae42ac4f259e4a387282ec66b1d81416e0ba90598cde11fc70f8ecca0af191c32890558b4a17e22abc66d0aae3b147685053829e057c05f4ac995920a6c153897295932b2414c89b2a08b08041184ec78a9e16848224acd8e4e1d7a4bbcacd05360a9c4bb4acd936e0a645664bf786ce35e249dc4331d6d03ae47f893a8113055c0af808901d5050e5fb8143051124060b98900956f16342178f6292630a7c55b4901811a10d4763404f809e069247fc8ff12020a8449850518b4208c2827c29d053e2622826c421202d23fe14d82a711fd412e271838d06313e962c7865d02e2098c7d286ef8dde3dda824c21f19d5411e28a8536a08b1454821c531096538fe3c0861c9273195c014492f8cde38fa059c0b31d6d034e06983b0925b36dc6e6832718b12486490892d12712486497826304c22482497c92f13c540b60f7902d05252ad614e8ab49eab10dc7aa50418b4207c411546578cb2195c0658f8ea07f129c2568552a0470b74811503d93062aec1508ae0a0770a6c4b750398daa2d3281bc57b03f9408e16f9023206b028c1c84adf8cce19a456f4bc389c60c62571c49717852af6571898505422af24bcc29705460a944bc50138986404a5e1c4990aa52b6656c8ae1151e2f0c4c15023894a408a819c51b06b93ed62db82ff1f6a0f4a818c435146540be0f78d29205b055c12a502b8e8e1c2a784c2ff1e1211fa7b2c4db0a093c267b28f08a053006c18e500d84da40327ffc42f1ffd3e1e1318f86a04f05b4153877b0dde4042812c4a30952154a80bc46b1cf6180480b4e638cba05bc73150238956154a727c107053a393a810c4e3067d407e089901d83de0a4a731c2a9086e163c7318eb6a0373e8c2ff82a120331e5431050178e9a1e8280ac4db0a05404e26d85008f2715343c950118cba16342ed4c678b26035c0468c66a01f07c412a500d83e23bfa1fdc601021a0fea804c6612011402e14d85ff0b1a18825dfc6670b2610b45df4e3f82ea0a8c71f5009886611da803c5930b1e295a731c7610ebe1e2c3c085db0c76398a802ce6b08292bde57b8af30b262a7a582cb050b262aa2396ce7b0e5a3aca1c1c09b01d20e0a800c59513c53d567aa8f989fdf1e2c3c0858f1fdd0e0e17f85bb07053ffe1528ef89aef36046bb83251add2efe5df847686e30b941b84eeb889a3baa7fec66708fd3fee0f78e0a9ff3353c1958d489fef03dc12c4ff59eaa18927f9c0e907a13fc63338a6c96e32dc46938ca9042a33fa7f7c61f0c76176a7b0cc990bae326a397cc2519320cac6444245856616ec7b0824487071cbc1c14b89971234927f6c437054e3be27f5c3431ba13fa6172843b19152e1e5c38db697132e246894fe383de34a27f0c413081a04647354e3f886a38fc1d14fdb8cd611fa7ecc66b08ed3ed60a383829f5b30e4689832b1a493e6e2698fdc85df00f41774f8f819e059a7c3c2a31df13de608f811707613dd601780470652012c70a4f6d81ee095a25ac4b50d911aae01e8fe881671aac0594f6b82da0a9c3bd4f5d8e9a1c127adc03501221a740cc4f518bee1422746c0d71d193d0e1e386be925b24b412f89249e5b286413089f29e47016c0da4e118cce384278ac05f1c4d2f4e2dc8bd29e2701741ec831e9e1733745c88cf68daf19742c785da83471b5c0d14efd87c60c6277dc5b90bb53be669c8e1f07453846708847e975b05e409a4b6f805e2dba004c57300110b5e5fa8bac84730b5c11c469b88321a6a764c07f1d912f4e32e8bd29bff00e46ff4b3189722cc25e0c21917813bb63368ef89d7b05c477d4bc3887a3c523ccc2bd0f312e1626d8bc297072e145c14b2782de2c9a3a8c1730ea1)))) (q (q (ReplayFast.packedGroup 6 0x3c8a729ce5300093fde2e68ff6a09f0ffc0694f6f809201b26adc57907fe0ec265bc2130442089465b4cbf997e084410f8d5a997f33541058cbe9e5f080c83a4ea99b4e0f1c6c5463f8b8618fa53ec1ef1d3925b60b58f6e92bb0a64769474f8cfa42422d8c499095216c239ec32305e51cc64ae8979209e25b20d0c2a114f9062e373818b0ade031424a8687034217ca384c4711e5d1c1e79582008bbb126c29b4141868618040868e7b21961d3c0a08731070102ee2b680c71d5102d605a8141017501c633287070e121e2c3bc80710bb90f3675b83cd0e7a1d7a866c41b0686432e75b8f4907f90a2e14c8ed3020e0a2a864c497094616c2863c29f0285316e7148eb2827304542268138986310041d54b059862316a57ecafd191a2c12862c0d30919430e19d8f52913b227444d80289feb0d8c3bd41eb819207aa7f7c4bb032d39a67348d1c9923194464882569f1f14641af4bf798f22fdc6b74f27a15a08aa661c4b919851a7651e84f51475023e01a8e090d3a023a765c4ad093e14da3bdc4ab093a14da079c2bb01e63e3c2e182548223044409a46f18066049c04946e98bd63b2a1c1c54107051b5e33182630ef61c1c7f78704891719847fa448989963efa0d1c6d7091612240d181bc8daf06640f286c9091e1b6c0de44b58976011c79386e883cb12d40cc414384be07942dc85ff02861e2436b41438de21be40a14f63886e05bc7b14e1f8aba387c82f50c188461e427acc4251eb11d0e3a687428a9f0af42a7865aa17f05e409c50a78cea3b6208ec11d214d1c5638a8440a17b0ccc85550bb899214da85cc4451db142de1309026a16b047c78283af2167184c14950b18e1a0b1a857ce2503c142b624f84b10b5142ae26682f2a15313142d4472385be132439150a7823200a2852c5471ec9428e0ac838908293c5e78b82c4804300842594b45811a2d12850c38f072219440af83dca13f181c20a4f57871e0e443268f569e0b047c782460f8c16183c259509d8a8e1b6284dc0a307294006328838707b93f4e1ea83ff18a212a41d547238a3212ca175c03706961c8c175470f866e3f4a1a7c0350e1d020e23584670106144c1a74fc988d6119c2348465162a0c2c5844af588ce1194225845115e90d2e235846706950e7e23384690ada0e7a7a6c0191cd50b56235846905a90d2e040834a9e0704a422043a188ce11a406383a08eab0d2c38e875483d715cc0f543d39fb63d341e94ca1888a1e1a64fc5211e052bde02f8af6992717042fc4af789d60c72578cf2b03f523e657b8c8d152a163c5784785897e1e1246cc3791f9121c646c88db11f2164c43848d9991a23642c78860991b1634800457d8b0215f432d4afd95fe2a842c78afc973f324c6508c8d173e327a84cc5770aea196a377c1710cd21bbc164509785260354309860d07553a4e04d8e92a12b19b479250938b7e16f425950438a46410a848c18104f63892847c6791d4e16f42ce85f8a11b14f42ad463f84e61e8a2ecc41716b515763358f7e875319947bf87610ec61e2c3bc85d900e318fc2ae402180420d7a037c3a908290006038800100dd422e26386dca01f403c511508986322f0c843c4e70cb542165ab8500a0eb401c83a503d9f3e40f2840c4cb0db941fe0b88f9ca0f732ac6dd8f0aa0eb278c52a859514e141c627a89e0a0c306440e84fa59f4a28ba02cc0590635415e29f8fb495730a7c1528ab8a07f05c416346cd8d3a1b3281ecad3052e2b0a819c1710cda2c7c16346e38a7e07243718fb4a053114409d4fb58cca41823bbc53d0cca13d42ae87770efa1d147da4f3f9e7e33a2018c03900613ed63998fb4a047128c2804cab9956370a810c4a720513e967d289d2a02701f4028805507293e965128a2d121e3e94505500f94aa13d4529500d84ea1aca5ffc66517fd3db60c082ce9e4b05d47924ef581de0962071c66d1dea0b0a06ec4c1077a031c7d5400581c6001406e41898986128428b85e50a05002e0c4804900160652607c66b181d251e14d89469e7f335c1928ce09e2b27ec4a5829914153c464a48a1d054227e277bc29b13692b26564903c9dd72984535842b12a9254e21889529d8b0f1c5ae47a788321e9a56fc66515bd3b062b090129a2b171c807419b805e066a67bc5c720191b163038eea8caf17347b643a789d63c5207ac0f5074d063e0c786c489b7136c039807702fe33dc68a8e7520ae191c3288ec1046608a42d081931d8a3b1c64887a3017a195a762c2e105ba41e2760c9391d8539d62b0907e927318cc11946578c9a195c49c8e7504013aee4a689fd053228326f6c8e111d20e6c46b4d1580f6136a67bc10109b5324602984e48e2b1d5c38a436586ca3242585c429086a2c2a655cded077a33da3c1c7831a2a32ba3c1c3bb078e32aa2cdc4bd00760f1c3c1859a89b7077426d455384c227ba26dc4db030a0fac2a94185830a38e22a9c51509b607542a984e31d9e14c4179907f03b2193429c8ba9175a2e3c14a894b141627ec14c90808b6719ac2d98fd89c2b19ac75d855a89b7136c8344d19941628b413089ea986b30d450b4c539a5a417a613c1ef1a2d136e13c84db20fe14d429881d90a7205fc1798e151d81136e61384db04f238da61ac95514ce41d477b4c2783aa408c29a853103b202c43268ba9175a0a5471d83230406) (q (ReplayFast.packedGroup 6 0x113c20b802304fe009c0a08ebf024220d44218187103a05b414c824d220a0f8c1ed872d11890f6e334879121621d4a126c81d053219a408682dd05be093481a872d1195093640e8b450fa9061e41f8e4d030e0adc23684af003a008c252910503be158c05790e302ce09341ed85ce8ef3113c20b8535106a235c45891051186075c3968850889f105c29a883510860b7416f8665089e1d343bc85390a7a0e3c461474d90860b74170874c8ef322c4300846705621b1c80b877511860e5c7d38850889f210c3328417028214d475f88350c02119c15882dd05be0b8422787ef0fca13643b690170e021fc43c890a10ff1136616e82df0a7214f41c787f0889f050441a8843095e0b6c1708779103a113c53c81d909b20a74720808d10af322474f8c9489b33cec3da444f8a6a180423382b1089e199416e82e109b21db42db85b921f622d2227c701089e3d623bcc299082e20d430084af05b60b8453c8ed30e161aec3808e991eb20efc64141c78a7a405a0a0c8350282071c80c88af10ae34e43ae874b209a39ec8828778a09b215c42182dd05c222c43d388b5091a41b443a48578832106c45847799086230c3d38778828340640e388bb209a210c3349105119205042a081d710ad413645d88d5084243cc42b91050e5a232280cc52b038d39066e587b891e30f9445541c78a6a071a43bc53f21ed212e65991208f8f05d482e47bd87363fca3bcd06d10ed1d362db85b920311a4e22a813a8c8314f429f8877072e212a0e3c8f10562210c16e82e1038e190445888bb117a136445b87c70f4e119420c86011cb2390445a464190860b7416f82e1209a449c32088d711de23a43d390a111c119068269127072e23c415888432252119c300869321fa235473f86410f4210843bc874d1f6a1e4445483e511bd1a4e3008467072e23c4158884305ba0b7c20d84770eca1a4c88a876c8d2716dc2dc884b0d261ef2894c8d111ce21543e7842d221f14fc884504d91e2443c879904d0a7a050446888e70f9e10b4884510f91e244a40a088d111ce23a421681751c29413647788e9221e21620e3d10d224e41340ea81c71fb314f42a08858838f11ac47882b11086050446888e711d221542168fd90eba1d9471791170eda076440e8e8b0506071a88bc2dd05c216dc2dc9116a09b11ac47882b110860b7417088b1117622f426c88b70f4e106430088b51fb23906246875d1c8221d20a0d04d08360502826c2b1108643f482688d4a25318f429e88ef11d205d408690cca24f23c415888431186232446588c708ca1e9c20c860110ee11dc2dc87650eda14fc427906d21e5449608984571e8d448e16f82e1082a2e0420651219b96207288ed11d223f0b6c1708db1078e378a88ec2e119c93c2617f8dc69d3f0eec64d485385ba0b842db88529c6b1504784422d895e009c879881d1d3e060413a8e25045a19143d18200855f43f41578e7f09ea38d2340c81d0d021aca87ec2dd05c216dc2dc90fc91bb11a423388dca237076c29b511983b63fd274bc2a11d2d21de16e82e110ee123446247bd85ba0b843de511383b22072429c5b92225212e16e82e11096123442947e585ba0b842db85b90fc9445e46e848d10f538fe71f875e9aeb182431a45738a7a35d2064c5730191445629c838e855f0abc15a90f310ad39fe29e853f11920e5c42b4df382ee3aba543c2751c991b7e04687508b8714fc465451384de0afc8798e9f1cfd06fe0408513037d094e0ae865a83db170c12940c981920a040f686df035925e6089828e889f440c1f1844f1be522be0ed881c909b2a1c4bc44d98a7e14f44268397115d013e26c804ea227220424688e2a22301f45c7510f88361cb2224c4491741443616e82df2069427e16f82e1213d442e0b980b6a21305cc70a510788a20dea7a4c43702de198465a8f491d6d441616e82df21c1440e2228ba0a203060413782cea1ff1194234846b1192229e1f188c4910b0b7c17088851e0a229a87ec87d091a237a87dc48d10e91ef63de848d0f9943e60a68e2491eb199c23b48f1a1f223c433588f4a1f3199433388eea1ef05cc82e50f582f60b3a879c1d310391f963f2848d0ff12e8616f82e1174143c629e905ca1df43bc21e843711a943be3fa842f0ffd43b62968456a1d7111c8744ee981320d9c7748e2921193e661508f98872f154416e82df015a0e5a874c1151ebd439e21c842111d5439609d87f4a1c3151c1c74eeb85ba0b7c04b80991dd537ee0568dfaa03321e424688ce9dd7230c6fd88509a0717f465a865d0b1a1d2c80c4cafa1c228e2543c2a70e6125e63988979150d328e14d8ab6841f083c1108cbe841f340c657820f1945340e10682231a05254e4a98eeaa1c718c4315865aa1c325347f68a3ea1bf139c2e68fd0a1bb09bc73f50db9b6e436667583bd1bc5435e14d8f989a2310e4643c2e51b6531ae6438c6b006e3442643c035007a321a2e0c4e70b823f4286ac433085a295a197c2e5065d434e28a85170cb543467f688fa874b13041d24ef78a6614942594acb9436281c14d8a70957b366c6c3836b190125d655e8ef712ea0a9c5654ef785323bda867c5790761168e2ce85a309650e9601e83a4a12305cc7ce4d01841a340238dc71b04510276051809d06b9242e4868261121541d61bb8fbe9ffb05cc7fe4f2381de) (ReplayFast.packedGroup 6 0x62e16d82df05c237646dc836719390026416842100460b6c16f839b1116062c6af8daf1b2e347c63582e70011062e16e82df05c20d0c8508888830f2194473814984c62efa061c64b0c6902ce216842111cd008e0618149030e02cc011874d108619743fa90eb11a2109c23385ff0562062c779874b0e021e543b690d721e62074428853f03b6235a0c5c7f521d6234423385ff05620d0c4618397220a214446b853f0a15008e011814910861974061818711aa10cc1b188d50392062c40e41c9a1ae392c69c41c7886638fc804418b893a12ac88d41879086008c0a48187095e163424e85a903160b6c1708c83053e204a0c5c27f004e12bc82241878186052421c88430b1a12bc24e80230b520b6c1708d8f0392061c16e82e1091a030c0a48439108619742ff80b30562071c87587f908d2062c363853905ba0b7c1c784d90fe2200c2a081d70fbd071e0c380c30292210c1b18023004e118489181c7103a093441d41c9830e0b840a488430166009c16f87e521d62df487e824d103a071e32182ae830f0b8406181490872210c2c68363095e127401185a905b60b7c0c38ddd1b820d9c5cf418785ba0b8424681491086163406183630cba12bc24e80230b520b6c22f84571906120414d829f103a1acc1358863030e21920c5c58d0cba1e243ca8f772016096c726881c830f10e42ff81c88187210c0a4865d0bfe0b7417080c3038e43ac0c588b1116e16342118187091a22d40e4d0c10e960e8a0c3c18b1162052406181c7108643ac45b88750b7208b40c3418b8186062c0e340c38186071e05987dc8187052406190e9038e2354473842303bd071e06180b321ca43a44218149095e127401185a904fe009c2c6842f039208046b38d510502369a061c2df05c2008c061845716fa190c4218149116222ec126881d004e071c157c0ef201a09bc70241c785be0b8401180c308ae2df43218843029222c445d824d103a21d4863900d10bd030e20b8843029219742ff82b1089607240e3874d11aa21e423280c2838f105c22581c71086052416e82e103be0abc2da8f36855f105c15784650b1a19742ff82b10d8e0e8e3ca861c855f093487982dd05be0b8415790a11fb2170c42742af915e09362ff81751945077e0a488430b1a071c2ff84af093a008c2d482dd21fa239c233810d03be3b7c12688ef220a2324157837f1b990abe32e85ff05621dac363878b0f2a4044805825b0d0109362c6865d055e0f9445441dfa1fa19742ff82b10e961c043ca876d201639fc40e81db11dd071e0e481491086077c0e388df21fa239c43e822d8f7a1d0c86041c78392071c0efc8dd1086052432e85ff05621d3446a88790187077c461822d0e161db42a0885121e60a6c06141c99086052432e85ff05620b74170848d11ba07243a688d503be230c116876d0a822144879829b1d1508b63b2847683bf0e5c886910510a21f2446b855d0a7e38f20e4c2dd05c2123446e8843029219742ff84af093a008c2d482b105be16340e488df21fa239c860839b0e02376c6e7876d06fe39fc464910511dd072616e82e1091a071e0e381490bfe12bc24e80230b52210c0e48ab702e605d488987cc839309fc14d829f045a218a0e3c8dd029212bc24e80230b5209fc42187a7038e0a6c14f822d10c9071e3d385b70b1a19742ff8ab70c4205cc0ba87950f9e43cc7d1910d10aa1504463418b85b60b7c88341498046211a0a1c41721d2439a099c2b10cca071a061c261074502ce011884702460b7c17080b3082e43bc215843d11a23d7c206814d0c86121a059c2a1108619742ff802304fe12bc013824d0e9a02cc43881ff10c218840a1879b10f21e2c2ed82630a262072059c24d1086080c05988c3018605bc0b6816b11aa20743e483e307d6077c46788a30eee235a061c0b321fe0934461874d0542210c32e80c310a243cc85888430cba1e7c7cc40c38bfe0ac42a087a10f023e62059c24d0e9a0a84421865d0bfe02cc08382b105a20e5c886910510a21f2446b816b012e14fc22481490f4a406c35e86e50dfa162c0998e971c8e0724721807f0066030c0dc818b1f25112616e82df05c21ea446a878f21420e3c46e85391c2d0936257849d004616a442182a10b1a0b6c1708c828167008c05985ff049a2302059c02307b602ca126c02307b602cc31b8ff5115e093483343db87b610fc21d88da87b7230421e88b08167209442180231fea22bc33490670166093604681dd0fb102ce01182a1223220740b68f1a804702cc0118ba1082e0b846b2910304fe076440c4141877e447a059c02305c235943ee802308922e8420b9103108602cc0a088bb0cce05bc610875f0d72393c425885e8283050440e829901661ed416d82e1011a31820a0c0b300462e8420b909f020a440c42184af093a372c2d781410fa61ee414e8e8c82830afc8798dcb011a319c43488490ea2076c43640b380462e8420b909f02b2055c08284492206210c46a88b10f923bac333816f120202340598299053a018440e8eb510c1008e0a086751db2050475f8535106a210c20b844f0ef2008c45e87ef115e05b414c83db030f0f8c45a4023889e050441a82df05c2008c1cb818711960f8c1a18ded1ba1061e0eb8023889e008c29688588047113c20b81411d7e20d40118803220a1cb43f840238ef2))) (q (ReplayFast.packedGroup 6 0xd5c1f683e705ba196c2df85bd0bc214a429684b317c6225c16d82e705c10bfe012801310ba22744598887117e3e7443942e790461ecc6bd884485c3064c43388b90fa2023464242df886e188a16ec00907120fb42a380ad04e602ac0d7827b0c96184c2b284ed0a523fe430742db8f621ff43f587e70fc220143f190910fed0b464a88a5113b228444978a32859f1054207860708c10ac615882a5054626a2158caaf054e2592157ca5112a228447f68a56848727545198a3f14723ffc506422d898614da0efcb1f20bd061e13d90f4829307fc5b8401d885a2d6a00ac66f1e4900260c381df057e00540f0910d0012005624e81df094a05241918505003a0b6c00a82dd03aa44420f1c5bb0f79077e88281d70013061c00481df0cde05d41f38149101620c471a882883bf00241f6883a839305dc09a41c78a7e316c75c418f8862393a0c3c1490646207400e8015030e076403e4187893a22bc25281490646141416d82dd171d052641083ef0011050e338905482831bd4365412f8ada0eec3c240e7854e3a2a059c59304c61bba013c53d1d71008e0bc8eae80130024412853501ce0b8416f802311323c14475882d025e238c1cd802711e6050416e8f09016504be073802707c623ca073c82d10861634257849d0b5204ba013c2e1105a009c257849d0b520b6c86d40279086199c0a0846b105a008c16d82dd05be0b842c685930b221624438889910a63c14475841911ea1d843b28745004e0d2407388810566050c1dd83f91b560dfc3b64143905a12bc24e85a92239039e17082df11323c1447582d105ba12340f788e30736371c1e88d610602039c0c74141905a12bc24e85a905b60b8486d8141105a008c42182dd05be0b842c68899119a23cc782910d220a0e3c47587d911ee14e420c91088283050c191882d095e12742d482db05ba05248828bef170e050479f4149905a12bc24e85a90046210c16f82e1119a22242c68f051bc6231c1cd88a682870f8c059c82d095e12742d4802310860b841f588ad039222941cd88848013002441682db05be0b846d68dd1077a338a013c2db05be0b846d683bb1ba100264168023108612bc24e82db05be0b84013800907e63c1488185a9113216346db82e507d62212004c009220a20b442184af093a05242d480b30b1a04be16d82e121b502ce47583431199009e416812f082e02cc5d08026825f008c16f82e1025e3c1444881c70286222417082df1e0a008c6b287e91086199c23b876301da00240ee8187011a1f020c3c1dd030d071e421802305c20b7c0978f051122199c4168363224622642fd858d038d061e7a087c0825f0024882812e82874414004412f825e050c0c388c6831716e413085da830f210c333882d029223342c685fd038d0526296800882870d0c0a1887b1086002483688ae8287008c1a1888d001220b41b18843030e062c0a184590292115a0a1c8430cce11dc3b180ed0f9e008c44681430ff602347a0418b85ba0b842468023111a00244168363108612bc24e818b029216a422b88eb0b1a379a0c5c843222e20b41b182db05ba11643fd83f100f60cfc6d984ef077639f20a4c609222e407c457814910c9061e004836321da062a097c8e706862322004c82d00460b7c1708009112a3c14474812f1bda0b6c16e82df05c242844658343030e36b2097c00905c20b7c01188951e0a23a416e812f11c242847f588ca830f0b94478412f85c20b6c6d88843105a0024011889505c20b7c78288e9084204bc0c388ef03c616dc08984af093a077c2d785a91a523f8c113887f21ea03a440e8e5d04c2331a0f1c5b705c20b7c78288e90b1a164c47b886d0c123dc480f81e310fe03a43de87490e821bcc3ae82431a7211ec12d881d02d305a416741df85c2378a0c3c12f05c20b7c0118009112a3c144168843095e12740c38ded1d7e16a447b81c98b1a378a0c3c0090392061c46541c980120b8416f8023112a3c14474882d068607246f6834305b60b7c1ef8f1f1155072617082df1ba104be00482e105be008c44a8f0511d20b7409788ef0392232c1a183e31bda23846e282ff07d622aa0e4c00905c20b7c01188951e0a443440182e10faa02340c38ded1929061e16e82df05c24282097c00905c20b7c01188951e0a23a44018109105a10841b1884305b611d43338c2108b21d74395818710b23acc465910d0faa062c0468c8b077a04ba0c3c2e105be3c1447483971f06232a004c009095e29e441682db05be061c73481c91bae0d9c6db41c9806a20b4011884305be0b842c985911c121b2436d81c907760d9c6e841c985b60b7c6d681ad1a91061e16d82e110ad00261b180090ef5050e0898f46804f0d8c1ed84390286201a004c82d0012009c21081c90315009e24e86091a2e39940a681df103a3cc45d0882d1086445c3fd843b045a18d43228675004e061a116c82d1e622e843fd843b093a182468b8e65029a077c40e8843095e0b6c16f85af044e309c43d82611ada31ea0e4c49d0012182468b8e65029a077c40e8f31105a210c210839b039219d424341df8cee0b3c113863483930b7417081c91cfe237c3ff848d02da21f41308c5283932d6c2d982610c81009e4738b5b04b60984817887a80132e84011888d105a108401184af004e0b74170818b07360024445848d0401) (q (ReplayFast.packedGroup 6 0x203c1cb8c5302ea3afc41b41b9809a14b40a5417984b6064c114880e8297026c41e8027009a05e40bd813902960a7c40a414b82961d3c420414b8372052c233883283731804419414b8b721994009853f056a1b1c3ba8fa682631d3c4f140278fb604c43d981dd03b2009c0c9804d1a2e205c40d883d12ba1c2c38086751d86105c222882b10661e441f1882e8263013409881b90a6a076c04d810702d620f4411808d02962d0c332823f108207b440a41b9816209c2098c0b1026209c20bcc013038207820a5c96d002504c6142809b053a203a013c193009a345c01381790262223c0dc87fc8263052c0bc8131004e064c0268d171126200414e81c2829719ac009853f051605e415f8027009a14d470a81c502961fb40968e0c838b0a2c009853f1c2a10d43ed4131804e064c0268d1705be1f6c14c8816804f04c440a8193009a345c01388168387372c435414b913607643e24027832234d41208013106e07140e1814b051611940ed883d0cd6009a16fc1db10350a2e0ba817302de1fac0ec87b08263004c14f828b113e1ff409887d103ba3bb4476413185160a7c44f87fd026222e40c9804d1a2e223c12080130322023463781c50a5a23b4696895c85170a7c0a5c04d103614d40a54271809a004c0e0852d03c108fe0098097056a064c0c88c6f18e608fc361424182f2076c0bc8013106e20f40ec853f0cd61ecc7238e2f1e6506e614e8dcb10cd05e640d809b02f20a643ed4179906e04c40a5c7db06fe208a098c5350099026e0c9804d1a2e205a005c02f0015013617082410026013440d8845102e05e40ee85ff107a3bb44228241103606e441b814b02ea3c6a026c04d0482004c0e08b2a809b090440d849f095a14dc02682e103ba211440b817910461ecc33184150e0a1e0486b8369190101361708241009a026c40d8179108a205c09881b9893e12b40ee87db205214da098c241002607040f087db0bfe198c2978bf310661ecc411903f084e1c2c3808ef281370b8404d813102f3211414d88168137026c098c2411035026e422804d02621c143c0809b02f21ff421787f282f304c4382878108ee026a0a5c01303821f6c41b843304e2208c0bc8b2a82633b3441b409b8cc60b8431185ff1d16223a026c2e1009a041c40b404d84820b840918897108a013404d870b0f3a37dc441889f0bfe198416f409b8eca09041708123112e2114026809b1ed2227a04dc6bb032637dc38287810136223c21b81310c4a161c118885b196e0e8c67e409b86ae10dc21e88d2809b211412082e10246225c1c080130f5e206c40b883d0cc605b46fb85ff020e14fc14583570e161c0c38281b9087e10ac3998e2f0df21e0441188331c861e3c413846b0136052c1c28e930aae187c7d1804d096e135a1c0c8170482206c33f8357082e3b621abcdf70e0a1e0433190d685c321140c9828f02260904170881b054e1f6a170c24103260a3c08982910bf60b8440d88330fb605b42158f1a83db064c0c881ec8687053c712428782f63cd2138c417083a3cd441942418962127c3a782410b562114420880f0b1e0a1c1ab41ed84e207b214fc19303224372143c193053e0aa440b89790fb50a163a78241832609d46e58f268027202400981d50f65009e15981930322355c6a382411a69004e009880903a6206a009c01302e64164404828701320a1440483f905320a6c29e88450fb60d0c1c0872b0eea009a1a1c3410d8a20cc1a1853510450fe60eb883c850b0a14404428787f2209a142c45d102d004e009883684830a14143823f0482385a23bc4170275004e40481d50025077e0b8866d03bd11ce0b8905e88bb064c147829102b21934830401b884a1e42009c80907d6075c24f84a70a0a0fe4810849f00261b7400d8b8f103d006e00d801307d601f2227c25904f911260b88572882b0a6c81f43f9815a154483043f38e861e42099c5b702650f6e2218ed8874708541ab43978326096c114437f886a3a2a1abc193197e343a170c11f05c10d2613d82750b590c06325864521f20a4a17fc3d517ad0b9e2ef85e90cb50b765eb90df0f450b6e2df84ec804b3e841f3852d0a5e0092168c425087a10c458b402587da00942a380ab014e059423982d10bca13fc27e831f071e14741af42d180120fb401281590a521484168864b21260a5416e42d18012151c053867904f6028c290835f071e14a41f6845d0aaa09cc055827904b605940ac85d108e6196c16d860d051e064c0fe8e1909660044267830d20260bdc2f782d120f630b465684bb2006011a16dc65b1ca20fbc18f40258a5e0092121cc811b3604a4667402585b6009417382ff0c1609e413d861304b6028c0ac809507de17bc23082cf1cd6004417a82d106920c043988abd04850d262308ac915b22af4657430188622d6c1218a1d1af6243217fc5470cf2059423985e70cb50b9e00485470cf205940ac84730c0e105432d857d0b7e3a9a012c2db02b2009425883e705c20b74303900485c3064c85942dd84f609e413980a305ba1ec43f587e70fc220143f1907f0fed0b76051827b05c202ac05380950a5e0b72170c16d02d61f0a16ec27b04f209cc12d82dd05fe0b841f6883685c335ec437892f11410b763dd87c30f6e1f5c3df8f9d0f950b6e00485470cf209cc13d82790146059404a847306a2) (ReplayFast.packedGroup 6 0x1b0c0b1472b87c60c6a383c02706351c161368efe8dfb059c0da46f582de05ac48c46f387860ed2372c3b5078e363a2e4c7090b92091236fc00908ed1b1e5878b13086e269a362c9b7085e26c2361c5cb0b8e09121c2c385023a104a28ec51d02c51af60ac815f014a361471946b78d6e320235dcd871b3a0c946c8469f98821a7c6ce46b79b363654667834d1b311ace1bf85f88d3f0ca46c846819ec231e2127c19f00d60854127865b8b360912329c64b0c8617e2320c21d1951183e3078d9e8c6f364462083271b0d1896316847087b30f6418d462381f203f40ae46219376283c71a8a128c3f0e14206421d84320874693461d9faa0652307c225199d181610a81fc88171e8c31f84dd0a0d01362b6804c86c3102c28e8360800b0204094803301261a7c00241218c0e04821a6c0c7025200cc1a686b101c117ee2b285088237046c08b80288be3021c1af45e5898641d214fc29f017d17860a88f0c8bb30aec077815c8b9f2f8c06940a182fe02840ae45c5a136404a135c1ef04d50bbe26082ee80b702940e8405780b6015c0ae45c386562d721dbc657075d0ed62e183b519e20f0466c43b5876a0edc66f45c399da33d22dec5ff05423d8a2d5c17b1d5d169e1128ec48b47408c2d4405d93ea27344f1826113a1009e013805c87f3009c1fc42e7804e0b9a2cfc02715e1166e01390d28b23009c871458f804e17c22c5c0271715162601387068a9f009c2a740f3804e03ca2bec02720c5155e0138b668a83009c84244ff804e15f2238c027213111be01390888313009c0c4446d804e2d5a16cc027176508560138f2a819b009c0664167804e39ba0b1c0270cb50576013816682ab009c02e831c805b137c3874027805a009c0aa82d8805b0b645b0802d020213fc60983c7097a00ec5dd8027064615040b186531d0a174405d8c0317e22e9c12a815d169e3a4411b8b8c804f0b64013802d067a0852013c46d08e20fc416c82e30b12009c1cc8b61077a155a013c5890ba211c42378027075615a45b082d90a82380c609402785b215040138c0708da11bc60c8b63097a166c01d83c70c2e3984729458985b217ac10acc0d09720852047c127011d15ce251849b0a0905565b98c0c805b05540b18f4f16f22eec59b82d9005a305c2b9402d805e15042e885f7181a00b41958fdc85b32f7c01382d9180d15ce260821596c215046278c0317ea2fc46098215174d140e24d85028abb00bc7724215897a08522abc54116c2304c6018ccb17bd152e25185ae8a832de45e4821f16c1144e0178f6e85db00dc1764215842a2ca21a6c71d0e6a0d32211c4e10a090d0e27a8958826f0d0c4c94027804e14d409b84230a26308a211c46d08de0b442a08419084626ca2a0c46f08da0b444d7842f1359144e09b846d08de144c4d189a48a2711b42378e6689ff058c0aa85eb1d0a0cf4081415d8ad215b42b78e71175504de20b8136804f105c013813782aa057409b44e389c610bc20c8b0289c72bfc20e8af8804f138c237802709fe10c483544ff932e10644ca44e397da2fec1b48b48804f11b42378027134a266421089ac804f11b423785c5004e2bea26cc595087a188223ec41b08f9135e2228ec2868740ec4bd43018b763fca135c26b060240b412a8643068512c62d3859f048910ae5f18200808f3c64023410988560422256c4350dbd017602e8ba2895702347104293823e184c7c683af052511562558a13082e114c226845514b6296451a8175095a297423e875d0e9613644e28f3109ae12c450044d98956284c2298a5b02ea105c2568a5d1c9211f226bc4ab1426114c52d8175082e12b452e847d0eba1d2c2268a591e62280479e8f72895b12b40ee8916895b105c2558a1308a6296c33781751d6e1d8c07684ad04b6075c4e2830386060184259c1771cf204d2256c4ab095a284a258ce7b148512b622985d914b512ae2588a590a6a28d425684aa896305ec09c44ad896205cc25644b18962199c3a78a5e8963106c75b81db14ba39240e989c4895f02ac01444ad83b2245a255cebf14b512960b98ab6821304247448f5d1ed512761d3839315ed12260b98e4488ef194432385f888bb085c0cb441588663852200cead1f690fe6271908687e70fcc0f140098012168a1d9c0091ded0e8e0049042872f002476343858012183a08ec00902390446004811087030024847437f8012424a1abc009193d0226004808885d700243c942e180121ada16fc00917090b5e0048f88853f00247c5428b8012152a142c0091d0109c600487aa827b002409e425380121812014c0090051091600484b28483160420083b2847f056c129414b82de052a0c7c16f031d08e615f884c83db0d9c17541c582ea387a0e1c4bb047506e62c08c30831b1304661411986ea1222037c11900dd05e626588d8814b00240e080130149052e3308f5481c711a4122409b8af20b5a026c18d0471009e21d8b0a8043013429681c50296026c013804d00260ad40c9819101c60084362881b107a2054419853f0cda3fdc0bc84670c0220bc0e1884082f3064431f40e3838a06e4009881b107a14fc071825d02f107160ec814a838716dc28540a381461b62010c009009a009c29a84b1093e12b42538df50042113485f41b9804e06e402681dd03b2064c68b8013107a205c40d853f052e))))) (q (q (q (ReplayFast.packedGroup 6 0x9a40a08e089107243c5058a21089228aa440ca2f1dba289a43acaf710e907f606581fc83571b0c0d587a284bb27bc508825d13b121fe485891c90fb137c3a1487b88da091243cc6c304ad21d632b831917d6139c12b40ad8aa202b40e8487382b2074239dd08d1c521cea28dc53f20b9102626f85048717146c1ae840907160572438c7a108c10bae175838e8f433aac09d4137826e282a164d05f05922b7c58c42d185a210bc3d0484b92622b523f9c297054a2b12150c84b157e0a8457242b185621fcc546486b90d62b4c154897a90df02046a5486d839a0962405cf7b14d11fee3fd880b16722b6a435c2a50546264a423c847063d21a651782a7129521964328aee90cf19043de486596b62b42011c02317c6116a431c3770e2121865ad8a03053629aa42fcf9f207a2a7a0e3ca9915222a245398a9d038e2a4a084ca99153e2a2454b89610736042242ecad115e60a9c4c6485b899214b42b185670f5521666ab8211199d21566568b011b1633341dc8d8890a7283400a8a3890670884824460f8c1e34223fdcfcf10151e0e3c18ca686cb1fec1b2883290a30e8c14584ec909f04741ad484d9bbe35346e980c91ac51d363a68134909725dc4c34849825a049c66d41f183e24142423ce5107f11fc631686270e590d961b5836481b7348c6738dd31a9a036c6f3414f82ae053a2a4c3912136152438846f39422005452840cb81961fc21dac54509d908e611c83b5078a1bca33dc67b0cea16b2324c6550c9217e241bc9cf106e277a422c4bb1e520662421c9d1002a277a420ca9b002a2a2241fc9e320e2274a34ec69d143d038e32f853d01c51abe6f886af2119209e33885f8900f3c2c4138806907b002422d451da04a11c228dc51b0a3920ee5568b5b15190ffe1ff83ac906f27940a58942906b375c1b38c9a906732241b48dac906336dc3558d26905f1eec6808d0c903b36d440e8dd4905b2f947e8854d014516c62d890ba90572f845764345892e0d12414c5310d65205601e8814901312641164731901228622ffc5ff0e61209e7858b91078637ba412c6710d65208e33886348e5b0aec39648219b36325c0938ce6903f07bc841481d86ce326240dc4db0b212066332896c902f0ae43f145bd945e27ec51485bd1295126625084990a0900ee01b803a902b00d401c8c628a07128c281481393fe284414d8a56901f284452b82a712a1202e4b889a9053625fa1a1c34312ad202627a8a1a900f370c1e28dbe900b2c043c148039a2a0eca2eec4a90bb91eee3dd821f041632f23ddcd590422334a1abc247042a0d5a0a7c14f0269023e10f808e89b30aa426c411180420442306c4350f75062e334818a885715ec215439780420e5a0fac60d03e91f4e28c87d28ed719943b547cb8cee35d226bc67509ad182e2c187ca80df182c03748018a4e147c010824482cf067c0b340bb877e02ea08bc117212d14562128d02831314540c443578a5200841ab828509d91fde13687a2843b08747cb47f59b3e361c1e38cce8ddb35bc66283c71b0509563fa87f7054a0a9c4b341eb96821bb40f5425184aa064412847ff86da2b3475b47fb9ba6325c1b38db28ff32754506826314791bce1dc86f31b791fde54782a913051fd64d98ae105462ac23f9cadb055225fa2a9ca550aa628423f8c0cf02b91fbe1898a291df2282a0fac1f505211fb65268a4113de0e0c4e147eb929628bc1538a0a8fd319e42fc47e593aa0a9451f47e38fca1f8a3f3c9f913ce0984503429d8fce1fa4547829d15751fa659082a315091f9e4c18b2112e51f9678882a7053228223f1c95b128e25223ddc43b087e2c42398c16d0cc63c5a372c7ab046104de09b82a705322b0a11ccd8f0dca3a541da420f92c22a241538a9e8343167c3988239041e06843dd47e184723c423efc6611c7e3ada3eecc551b660cac6f245c98b92058a0a5c2a102951b5e15286d6814333fc6908d1d19f6032468440579e4605fc02b80a11c4d0d6e043835a8fb7015c713474d822a1d323ecd02b05911f5e0e48ba902fe01cc03b81108fab2f948618d768e9b056c11f81130e990b0e33482c28fa70dd404e40cd819a0ec22ecc5d9010e0b5a08dc2b902351f461c085bf0285150e2a18545096211da0b3c06b02cd1f3e1fc8742870b0ca461c4313945e28a421b894a8237046c311431186220c4c1c2434d87720d323e6cf7d12a11f2e14680cf0401181614a81170c0a0a423e4c4c90b511f1626487aa8f8704742f847c1803e2e523dfc20104511ef61188eaf04011eee5698ad715662b741c18a748e0b07bc38247b9886210bc4ad47b79a8227a450e8bd314351ebe3d887af14711ed63d88a3914a21ece21d89548f631ec44a6842d12a11ec621890308f5f298421489548f5711c42d4403b807631723d4ccaf14191e964ac894504c225223d0c419135d1e7e24b84a30b5100060d286950001101e203845a8f3b012c0248d328f37282c82d8a288f2b282c00a8a288f27276c4e689b90706275a3c8ca3920b628321ecc02707b205723c4c9f7143a0984538464188e20854118421d8c82087410d8cea84ab1b0c12a47858d863bfa3bdcdb71dce335a3bcc6671b463dfa3b6c46d1c451dae333865d16351d466b785d71b6d1d362cd86148e9313fc7354743804e0c7a3a0c057035d1cce2dc90b68e5b) (q (ReplayFast.packedGroup 6 0x3d4412984170202096c00b81b10462079413681770b7a043c3de8eaf0a86177434b90290e62218483941e584623d4413685bd0e6630b442b854306860cac839812719ad06c600b8043020206c41188c4d1c6216f40bb810f0f7a17742bf902920f106c67a88231189a38c45c78732802f010c7a882530202008429885230c6206c40208c1f0462005c229844d07e2034c136817701f6072432a8c2d0f0632c42a183dd021e1ef4088815b0092063426a83170fca07040f24017808606c411882530a6a3d440808017171e3eb40c68607088a034c305cc2d0a860cac3bd460787e20f5461688571962150c5b7869d011a0d0a0d8c2530c6218ac010819f02ce01ac1d18c4d0c8207340d841b39ae606cc39640438dae181c19182030202307c118826d02ee0fac0e485bd021e1ef4342815b0c1630b442b850300851b5e12981010c5618c436b8e3709ba11b42a78a768daf094c318862b0c0e0c8c101810104da05dc1f28135183e08c41d7815b185a010c42b4697840608c42de8c2d0f0632c40c6855c8c0f0c8c10182530202005c1f583e5046211841d783630a6630b43c188050c0e30ac6588cd70dc2144a303c783185a0c8c19f818d1c621574658432189aa07920cec2bb068a0c8471980ad0726092c28c871102b9005e1018253020214c4291862b0c62005c0f082bd04da307c11885bd185a215c021806988da38da021c7830a8606340ce855d0da232c434c80430df9005e10180210162075426d872d01fe307c11880170b7a30b4658804900d21a5c36581950f05180e4d389a91342186c377418d831a12fc25d8dc284a704ec129458388de394418c42538b0622942c18787115a181c2c18101115e094c1f68a1114ae254452a89d902da1b5a129c0210a6219d431a864b0c9a193c30182530c12155c77184ed003222cc1f5872a9167061405681e0915f22b430385830202010445783eb1db2190c32388b10ff621740f98295171e2ea4718805b03c122c68398a22915f429c2c148ad8c0e08c45b889d88c0f160c3c38606900f201c21e843b147d201e4ad84391299181e303888f0f5a08e2303c6070b060404118823916e20a4440388a587d63d42403c807114a0fa412e88a720e622ae54f843d12c122961f5883e8c0f160c33a86350c9a193c30383e309fe08e2306c60d03c110de55c8adb052e2b1a21acaad12ca10d421b8aa10a6a2aba3e6c7cd14a10a465f180d30521160e452813b0472223c3d68b710b0622a6454842d086210bc4b1853512d122a64b3843d08762ac429a8aa48b07229411c888f0f5a0a445b8813b0b060974453429185220a3c2c08f78911f09b44478230914f3aa466848a58b06096c37948a39466294486a88168b0709d42c1488f8b7a08e22c1c1d303b220cc3a782cd04de223c2c18b708f5b1eb4069488f84b604ec5b885bd0472254452a8a511cc6295a436c3a71c020cfa3d6cbe30f5920ce4f089df121221dc4dc47f1811a02d20fec1fd03f640942cf41fd852a18140ac902503f90bb60c682ec8fcb409432047cb9a9235746d680c91b6108463e582108fa327844ef8909137212b44a1421184221f423e5c21f0f95084610886ab1aa91f4665286ab19991f2e10586ab1971195632586510caa17222f8c5190be11e4676b8d730159173e010825b03c21e4429885350a461b0c2e781ef044e21b43f8479191f216b40f78a9d1536249c41f83a913c5183e2d681ee8c1b02b46b98dfa8b9f2a545488a9b003a2a222dec5cf1f81160e31a87cb0b0607ea27cc3f904890c4e6858ca5025231a2111c3631f1e11641b241ef8c1e20cc6938223195104860f787050c960a4200bc1b102ce18240cf806b036206bc3a08167002e0064090414b8a5a052a102c205042e2da212ec9cf12860a644e8414b8ac615940ed814b111e13e433c863f004214bc29085290d660fbc1f68b3d08e22f6c189825d05ca1f943c84543995636ec67783bb19b9052e2a18021096615940ed84f90cf21f443f1852f0a4214a435983ef07da161c230814b0b7a228c1728d8b087218344ad454389f200842b2852107da12cc29785430cf214a41bf8e1b0f5e1f4423083ef03b6226c1899073190e203a451c1dd12a224545288a571cae27fa189c4b30625223e2b2888e89f312cc27c48a182b205943e7489f8b920fc244ec949011a24323f7c7eb0fdd13e62b281dd004214bc27c8c3d03b61484294889713da1e9443f8895811a1cba27cc52f0ac615940ee802103b6148429481d7112e13e468c83eb1129226e5068a39147e253451982a71d3522665178515144d218e28c8862912f1b0c3d1489590fe27b43d28d71011a10d41b74733941628b44f58a2f12961ccc511431394161fac1898ea481672b3c573893d15d62ba40598a90912717840e84889999e34246c380dd1b3102a6054831a86df05cc23c875f0ec61c9c076836f1112442c1a080950db122465b5820b173521ae486891921a2247a107c86b041d223e61e84f88fcb1f9450644f98aaa360468284bb09f2079c0cc414b947228fc4a6814b13f913e6365868b09f21354697488d810a0572400c6250c4e0fe4400481794222d6c52847ab902e1eaa445c1d7074d22268858f41012e2702084c109152913fe27f83aa910f282c4e982631459221622c8749059d0a864bb82a084d3) (ReplayFast.packedGroup 6 0x6763f19072814f029c25741958a7e26ea09ec29712dd03560cc83a50d9236346989039187d030e065858880af015c4aa40a198d20e9463e40579232299c4e3881914d1010632280c2800300042f7800100ae16b413a80a10002015c59d85250202132411385ad1f8e1e7c59d83631c6e16a472d81a10aee080c0108b2508e2065476a8041171e06cc4598efc80830104010813d090603540f081cd1e2a06720cacc1f04b61e54444872f1f5a30ec3f1807f032a048c7ea41a180420104342848501aa1204323820303c204f45c786bd03a209b46b9413d82761f8c42a88b081ab414c5d480d5053d028600080570b5a09d400084c900ae16a459d82271f8e0d8c2d68e5b027a41d419182030342028458087ca8343361c3558d08827b3f1c1b185ad04060c8c12d83eb0de604ec3f1885480af000431686270c66148c29a84c9044e04040108b250eda069c0d485af027a128c2bc862500ae073c0e981a10f0e0fc407d900106ca20cc519869d0f7632b20e7c1e1039a071a02bc1d91752015c0e341a98c5a189c3198523099200840d48ed907e209d42e4839703c106a676184db113d069e19180010c5a189c31985230a6a1324113810100420cfc0d981a703520e8c2d085750af2071c15b81d3034218941c383650f0e28cc41982111959071e77a827c8353139c1fc854f1645069e0108627099218b429181b303b2414c71683f9074616842ba844e83430adc0e9851c823b34ac5f3406f875639ac3e08fe0804714fc29e89c0802f059c1d140018002005c12d802303a609f41f6804383de210a011c0ff00863d4400b82530202008c24083e300de2e3c0f7811d056e062430589d8831306e445087cf080615f208ec02307da000400b827c82130c5c230402380863d4400b810100de008c3a783f1171e0f5407bc1ef013f20fc2a189d8804701bc04f80ff00863d44000801704a6040413e81e10bea0f9c0118e3b017e2c8c8398b8f1f42412c0d0409f80863d44000801704a604040378b8f013e0764054c1ef1065027e318862b01fe09f40f083e7114202fa037c043002e07bc4e940438002005c02181d307de09f2021c3eb07de000400b827d05960764021810f0b5607e404f40438002005c13e82cd03b20b2c15b8253020203dc438845b0a6614941bb8be30086140c0fd809e80872f8c0208021067e04241fc80a9048a0c3c037811d00850426326859f013d03de00b800104fa0b3415b82530c5601a4129853508b218ac0808001002e01041f2827d059a076416582b700420cfc1fc83a301ee0c3c08e858b0712428c1c6806f0e9103de31580a983fa027e5b88832808f130c204400180020aec12981011ea2027c07b848107c6011c5c78bd7015a0c64054846e808f005c04f81d301ee0f8c12984830002011c22884471d7e177451183ab04e623e46418eaf10bd011e00b809f03a603dc1f18253090607540008f510576040402081890bce011c1078109033b02b444141098576008412d81cb048e06a41258b7102ba04740844047888a16440e681cf0afa011c0f78a948313005c04f81d301ee0f8c0ea80011f4a027c07b83e304a6120424180011ea20aec08080210a62148c31584450d86058c0e681cf0afa011c51140f784e6094c000809f03aa062407b81d31ea2005c20b810104b6173c0f78b8f107620fc1ea8542813f000404f81891e8a09cc1298001013e06242418f51002e0404010804103c20a7c05881850fae006418d8b8f033a23e41078da91b26343c7ba8c46833b14d422281ef038d027e1f1826f0002005c129810103c22ea405885cd1ea20aec20b825b0392162c71d809f033a0e9c1ea8bb50b22069c43282b120e5069e6168783196206345b7419d971e12343d68b711081062613983f0800309cc00081d303820c8c15d8235002e094c20b81010042096c07f80fb07d60f940ce84c3031230ac71b90150d8609642678591034e183c41d41a7996230b43c181a70d2a144a0cec00103a60c8c00b8253082e040412d833f0bfe171c0e681cb03523a8c36c8377033917fe080833f0002074c191801704a6105c010825b0a62148c31586310366171e12c80470d2d00061398000808f32c42a18c2d0f06012402340018bfe0c8c11a801704a6105c080825b04de03fc07d83eb07ca078405882590b8e38dc26780010d2f07bc41d4001996230b402480008b8f094c00b80ff01f60fac1f28259016204041378323082e096c40b8cb10a8630b43cb878284b30aec01087ad1f0a096432286510b8e1d241d183b3021e1182303cdb71a4e20d435545ff820221b200bc275002d110e26e8590862f2e040e441b1926e240c14c8932802f005c1298101062e3d440d88535082e096c2218451102d110e12d8443101e41ca221c417131a2b444328af310ba05b4221882a83630c5c7a8801704a6040412d81b10bfe181c2418a2320e63abc40945ff8d2e06c618b8f51002e094c20b810104b606c422f8be30ff641cc4c68ad115e617fc56041b18202005c18b8f510362288c4a88a33112a24520d8c2530c6218ac29185311ea2040401081b11c5a2ea432a80ff0f9e2e3c5114697802e094c229825b0c0f105c40b457f926e24fc1538902862f094c00b825b082e0fac40b401784f2005a0f2cfcb1c1106c6716881a80871bec01440178086))) (q (ReplayFast.packedGroup 6 0x14b47b6862d1dfe078402e82bd08e2154408e8c29019100a60228521004214a42b385650d66076c29683eb043a00a44f1846104de092419d81a91b4e35ac2eb8da4849301141f581d70aca0084014852d08c20d84199824886c30cfc1d3814a808b0fbc022434d939e279414d89d0861b1a645bd42d18a6a16b2150c6f704cd0a5e59d90bb0bd2177c2cd428d9b92315469184b51bc9097620d84331619095e29186311051079e0c881e6840b08144484255810e0d82127c3230fa9090e0bf85d88327064c1274089909a366a03ac04d04860dd4178833b07d600840448075000a3ad40e980a880eb090c19d804d06720ccc1bc83eb00ea08cc124c21d04de35fc62a8de71bca372464b8d230056175c25f87708487090c000823300020fac10e82968487013429a8001048604ec1198001009a0fac29a821d03520d32121c00107d60084014845b17c608cc1f5821d106d0856532841f14d104ae087812d0256317a064cd431af235a46be80c91aa507f603f886e83ef00d430e41f19b0e2c0468441ab890a2082087ccc11ad604a463b40d59ad231e46bc8d7f07ea35f203cc5f1111a3e3a026c079009a011602280d500f200141f5810e82f72aa4545829b1501043e0bd87a081ab011403c800503a604ec22980a880f3011403ac021005305dc2598d3b021e01e403a802880b7191432a404581aa01140e983eb00b503561f580d5046501161f58045043a0fac02282330356210c3fc8435121106ae1f58045043a07841f580450466008413785310a46210c4ef89d100ba3a2c0d5878503ee09720e2c29920b506ae291853103560e8a0c6c7511b6903fe732820081c703bc361872d039a095a06ac005009a074c02dc1ef0fa22752026c275000b0114002902901c5001602283ed01c614d4000837906ea035402284cb04b63b6436e864307c60034026805b03de333c6408d9f1b2a366c1e2800480b71f841588291052a05641c880fe809b035400084cb01c6011436e800d06f20f8c76c86470c8a14241ba825b046209b41d7860d0636071411883af040614d401082a104fe07d41d984cf09da067c0268387031a016c30d84450c0615fa0e2c1ef1b321adc1df83b9199d03fe22283bf191a0e1c0c640eb81d623fc49a82991209038e06a80db9dde000206ac3eb0089033e0b286590db101366f28de71ba63534691804d1bbd02961948dc8808b000402284cb05e60dd41bc85350276096c0f081c101b612140e2404587de011202dc9890c32038a022c00101fe0464342840903fa149409d805b06660ce41f280cf075e0114052864d081a035412a82b105a20efa06ac0cf0002016c022833b064607bc0f840a58002046401084cb01aa085412280a509da192c2e5860481ab04ec06a8b5517a22db4112834c819f016c204813b01fe096c5b8826f107609bc1a687e105220efa061c30d0a9a0e3a052c021048a07fc0fd80cf0d86103c0f08e510a9d016e204813b000207f4178852501fe1a1419180210996080c19d81e1164a016c14581cd03ea090a02dc1e1046200843208245018607cc02d80a502ce0a342c540c383c2080c06181cb04871f8c0f841fd881203fc34280010996096c82385370bba04ec1d8844f0fc209245b881fd0486366c4b3843312d1092612481fa876303fc3428001099614dc1188249081204ec2ee845517c607cc1d887af19ce379c6ef87671a4511567ef8200889f145c15c861104921812204c0ff00020de40844249857609242cd40ff81fe0782106cde71a4634f46cd8de518aa12dc110855c83e334246208d9f081234d2099c4ab0e1503fe12d81ef108609e40e085350002132c07f813b02660ccc76b82fb001e07bc5ca844e826703fc010813b038214d400084cb04623f341998ed703e20bec1f2800f00220ebc5ca8ea101b610343d740ff84b6010c31882bd0c5601a400084170a6a0084265825b04620ccc3758ed703e200441f280ff10a6147409c8f3108aa219c29c820d14d2280c5338a610266291228ec41708b22f8c2c48539041a30d2281c23914790e4636c83910a9a0c7a071c98512fa2604071896a869b09bc6cd41c590d625544ab81c5129102ae1c983a70155013625d804c854304dc150897509ea37846748de519320d346ea418d831a264a0f8c5230d8631340f88850895f12bc26dc033007231b2257cca9006a3192002c369000912161c38242877f11146ef83bf19cd113e13780da888b33ac6f183b91bcd10d64f2894313a205144f04409897e15721fac12d07e9073e0e7827c842715bc10981979f96065a201cb510e0d0f4e33a8ec287572dc441b439792a61f32033c02f00cd06360c68904871b335c674832b185d0e1e095812d18c90c3e313862d0a81082e42c821f041632ea176c5bb07a50a5e0e9883284df22a421a42598d8e1b14218843d1639094e632836719c5092e33385da80af015c51c423992b2023448e421190be23e4641420d802a16cc50c40c384da09e407f868501861b920fecaa712522a2c0e28aa483f308e445382910fc5079e313862d0b42005a0efca7f15120a644b041cf8d86071a055c391071e02ac27241a985621f841488238834f02145ca418d936a26240ef899e81ab0adc15c87e08143028406a8d0d19f2341c61b8b4d0d220bb206ac1e7031a03520d0c20d1951) (q (ReplayFast.packedGroup 6 0x1644230401583aa026c02b801503b20f8c83490c301f201dc03981dd0a1205fc05e815d05d6032c08d87331aee03342a9411b80ae026c00a80cb03b20f8c834807300ee03e40bf80bd02ba0bac86181dd1922008408d82e10fc6117c84d884f04160d940b240cd83ba34644f687891a22117c76582e081970f8c834807300ee03e40bf80bd02ba0bac86181dd07a6135c2a4857d01960f4c16681dd019a14242a1877b0d3a20d41e3825283e7430c74341558a120aec15b900f0aa62ef204dc1d501360ae415b85350fc62f12079c1f3022d026e1d680bd01360774079824303ba15cc07c807700e6046c170834281e7008402b809b075a01dc05e80f900e60fb41f381d902fe046c170857d02aa0e441aa835305ae03cc12485c50a9a11dc36f883d09621f841cb8d9a84930fb41f381dd05fa09241df8d4104de416c29a87e284df284c4fc869b142909265288a4d14a627bc6a080e905d905560ec83ed20ee015c03b824907ce07745f28195081a174479f8b8904323e5436786f704ce08d429a815484930f9c7d88faf08ee087424b8fd11de2171431f823304dd06565288a411422270c5268a231a8219bc71a409b832a005476783e3075a02f407c807700e6077428481d902fe0924165809b215a1e7c08d82e11fa20d6c6748db5077a37821adc1d90fc6077428482c306b628b444c8a2486b707643f186ba85973b3c05e81d900421fd408d87e28493403c50889c312a2294c4078248832b0eb403b908081970fd45114015875a015c07c83f101960d6c05e802100ee01cc08d81d903ba00542a98d191ae21e9479687e708620b2c6598195181d00562848014875b015c8344387a00e16344f240158f2a00546c041c584ee0a3c1728a51142225440e289fe84e317a42ef859b04e20a5c2a6862705cd0d0e29a8e75076639442c742cb99661cc213bca29137a09dc51542578c66095a147ca39147626fc13bcd410a35059651e8a3b146a1ddc518415582ca1f8c3cd815504ed05963f68a2282ab35041f9905b0cd6188202bc057011f09ec13c85ef07da096c021405783ba015c04790ab0001023e080817f1c76015c0ee850903b2000426583dd0a6a089c2d4815902ca16b43cf828f19ee05543f1869f0e65005600a873080af03ec20781dd0a1204040bf81d9011e0f8c00083dd1dde3ee484087d305960d8c29a8ec30022190c14a8413075a0d0c3f180568687077428480b1201e0b0c3f18c1d06261a7c1a18e13097631fc7ad8d448687080c06b88f919a90b0e1a1894a811f07640ee825b0586077428480b1070e32646748de91a9e349425f808e870f1e541a18731070e2d6c40542c38a120b0c6ce440f82022ea2161d00f0f2a0fcc398909505850f760bf80be8487129c24f8504819b18cc1e940cb817a3ea40c8807305c2032c0da8d73094613a406683dc81973ea40c8807b02fe382c20480cb04861272206ccc51ade0ef46be40cd82fe0b840664409a18a382a202c42d0f6508fe3178629047d0fd65268a5514a61ddc52040a9938e27c45018a6914d6299c4aa853f0b721dac2c680a887e7299c50c8e9b12ad0efe52d895513e22984501842507e50ec61f6850887072b8c7b24361845243221aec5eb0a110d6e32b863f07e10d5e24b854a80b7016c1ee433b956a25ea185c32719c10bae7e8882d0942129c3e1408f80fe023a166c40506b507465eb81d1015a2f0a165cba91c5a100a161ca69142e299c161807189ea01c213bc9c714b627c41c18a4484df1e4c4e94015802a202a02bc0571b51082e5108a2b1296220450f41a1841633fc0d08d08849314fc5fe41f993a23a2c4ef41a98fe6212a08ec66108fd042618582ea81ff31b4071cc9b044a319206ac59b09f102a621e901a81431194234846b160d022633e8e24801300241bf854e802f18b4313852309921e1444b857b002d01d6080823280df05cc3ff404d809a2ab45588439154901360268aa1085e2aa2026c42d08662aba022c37f0fd100a6014804d0a6a14bc299800106f20dd4037807507d616b409d8fc700421e7c30f8203044e011203ac0290bde01be026852f00ea00a4026852f0e9e001202bccd31a1a1d9c6d0404d805201bc0ed800109960b3416581d3009a17bc1138b3b0c6604ec24382751066015c10587b11a450136014806f03b6074c026827707d202a2037c3ef07d601bc26480890ace14b42b1885b02123f1c0ad864f027610443d787ab17990226014806f09920fbc11383eb07ca00040f08b3b06660bec31985230c4e04ec76b800f00220d741be840d0f5e02241058d2280df0fac1f283ef0052040412d80050ace14a40eb852d0ac61594084813b00de0ccc17d8011014209f411885bd1146201c1df40a182760014290852904b6008415d826d0d860d5c3a48b7104de0efc41d406f8276096c191833f074e01bc13e888f055d01be09d823504da06a4050880703f100a603785330a5e14d401483ef0e3601d2037c02900420fbc06a804d00de132459d833b05f6148c0f385a1045239e4008889701fd03561f785290a5a032638d823280df0f941f78029004201342648b3b0c66148c3138f6d0c5a079c2d0813b03c2038c056828b00de1e64206836513da0352022c397011100a6014852f07de0b4403a4029805213241f7895f0b5e16b42bc85750af6) (ReplayFast.packedGroup 6 0x57e0c881b282a312fc109412b835205ea087c44b050d033e69283851a35030e0ca8a1d13ca0a8c4ad40a38256043c63d8127199102560b08a1e801319c40048824804b030c24b82f902be08442a686d902b20e3c18a84df0146030c25384a30942125c0128001042a0d141bd80950d661204329837b08b6032c802409582be0fb40af80250a9a033c051838f09ce1b641088001042a0d141bd845b09462cf420b81510112018404a831505ce17a40dc8e1b0446080c444422381d62b242448974842b15341c784e709be033c253853504e2209a012c52f019e15340af838f09be129c24b84a10db20094108821507da159c022880103b6226a10ac54d0db205641c7831509ce028c06180cf092e0d8c7de83650b220d142b380cb07da2212108c54d1f421b620cbc1971a4a12e46894197897613046da415f82be15341c7831501860fc20afc15f092e030c17c837b090215340af84970db2054406180a305f2065c2978393215d057e2a686d902a20e3c27380cf0946128424b821102be085408085a90465085633a8591090d08460ed87870b2214da0afc54d0db20d5c24b80c301460e3c17c815f062a13ac17e84a70942040443c821d042201745fb421193c629ec4948aa315163c040b8866904c21f62106c3e717ad082e2978f5283f30cac079409d984a027464c41f389863b042808443068907461088a948327382c0c9865680bf132402f84eb063e0f5c18e8fd7032217a42cd82450aee1c242a883a680b32f5c056805903a1079615e82b703bf00540f0410b806e1a8a082c4c9023a0c3a06cc0d914d6109c51c40d98836138a039c2f3029501be6b48d9d0bae367a032c9d5064601944ef8ebf13ca276417283ed0b5a32347778db680cb276403289e300e60e641f389db073627746b2806e80e701944f189d5002a24240b981df08f21d843a28073020a0f3c18083af1d3a2732039c9d513b20b9400a890902e6077c23c876100ca278c3a283e713b60c044e680ef04e639b48618db080df01944f189d503be005448489d513b20e641f389db073627744f2866105ca11d403783410e9e3c14039406593aa27641728015121205cc0ef84790ec21cfc390847506461744032832d03ca0bf406c83871bd60f242da839920f1036619185d10a5a1422032c9d920e20194296838680cb17444ea89d905ca0054484817303be11e43b0873f06460f241cc8eef00ca27746b285ad1b6d01964ea8015121205cc0ef84790ec21cfc4ec82e507920e6433383cd018e41c43c5872102ee048c408880d07360e744ed8065065e0bf40ed848d13a2062c4e6406589e613c42e8817308f21d743a587610f1611d4191806100c6019483280d904b61ac412584950d0e18ec1a3810b07f907962e889d513b20b9400a890913be05cc0ef84790eba1d2c3b0873f0e420c8c0f2832d05fa07cc1f89079091a16d4708877904b6017487a838683e727641cc83c9070e11344ee80d307f63dc44e741e593aa077c19189d905ca3bbc6df41df885a27620eac001039f00540148eee839312fc017823a838b132c7d741a78aca011a0d2c4bb1fcd01f600a807c832f14bc0004087810e188a0cac19505520a9c4e8419592860a944a4417f82960782053c0a70abd059629a8eee82c30054014407b8a5a1a4c09d8161002a00a403d40f3809203ca0b0c15b0391057625f821b03c905562f78226827b18cc3e2411d8ce61314313851f0ac2189443d407180e211ca08dc11b0cd63fc208dca670cca29a208bc4bf032d044626285a281d3277c4848173139a018408889b9012e02e407480ed13b61d8c7fe83e713c504460eb89df121205cc03089e10cd63f6c5ea89d71dae1d843a287210646273403082fd06623c0441f810587ce276a074c0e908ca0acc0b980b90d521a9407687450d1e1d8c180810508f204741cc841707ee27946fe89dc81f70e3c1ca815f00f103ce0178f0e819b0edc2de40cb8022006403e40bf8a5a0002028c051015d02a650c8b5b14cd02862658000813b0ca4647409b89aa069203dc5090932090c2618e7510120dfc2c84073869a01ca03bcaa5009a3a2c5454073809a07e200ac07b00ee01cc00a817f022101ee5d680148087083c694804280af0fe418f404383be0cec151813c802b010c00a807b1c59010e00a817f00f602fc2f081d90042005402b80fb04b60f941f783eb00f605fc0ee809d1c760bc40ea8ba901420a7c021826d01e614d404d404384fa010c3ed824706ae045c29a83aa813b015c00a833306720f941f5807b064605fc05881d5175202fc71c809d040609b43a081a70196133417d801106fa02a2065c231075e0b3c22c87af0419027600a807b00ae05fc05f8ba903aa0ccc19c83e507de0fac058827d00861f6c12384970942128c1ab8b7105f602740088e6b01530b3c22c87af1da1010e010825b008613342d782270952073a04dc2af01361ee405440bd842a256204dc2af01522d6c3db405783ba000200ac057013600540b081f303ba2f6c15c82bd056e2edc05e83ed038902f615d82b702aa346417289ec802b075406580bd0c46076404d90c301f200541f681dd051e033422c8223010e0d92066c2e1023e3fe2065c1d900ae077404d801507da09dc14783e702fe2ea471c9053080606540f982e5080a2e3c6d985e30706)))) (q (q (ReplayFast.packedGroup 6 0x12c01b82e308ce11940418c05078604a407a84410eb21c5c1748323020a3f1a00fc06b1802012c1718b4708ce119425c801f010630141e181290e2a306a00fc04b097200cc2648b470c663f1c00f8bf903da0c8c192832b17d22cd42f4805507aa06e402b401f86ee1464628801f1ab501ae5a3804b00660ef41d087370d1a1c943ab8717099202040358633010a0d9c5fc90750aca302c16984d1166a2fa40438b95071209da035c04b077a0e8439b875705c62d1c2338465010601aa040c46708ca0d8c1a58bf906ee01ae7818c0480972d1c019804b06462f74266806b01ee2d7c6058fb70dba2cd4008832917d208ec60080811f723012040c3b901020dd45fc40f780662f74266873d009503d62f5803280d7012c19180210066159403540a78352141a025cb4700662f745af80a70096301409480f521562d1c602812908d611a407b810907be266a084c0331f62061401440f7825211a423283e5135503d601984cd08d6119c234846501ea0bc407b899d0ffa26b44d5835106223d5a07bcc050066133423483e91db63f1c60083b907be268207ac46b08ce11944c589910f1e263a025c3790095029e09d804b00661334235846708d2119457a83730896114417888e516122c547e480a701ea0422025c0331f622cd42668b5f1f8a42f45bb8c0b17d212ec16a804b0e3e2f043698bb9033617bc11381a0810b0bbc5bb4081810211ac23383690eaa119c23283691e05020e5a38c0506d62f72019cb47178e304400a81131822042c0148eef16ee0d3c36887190d921cd411084bf17ba020c1cf8e0f172e2d7c6008bf90066413c5d240838e3a1a241dd8b971802020c5fc85190e223144118808504962fa407b8b34821700a46088eef168e2e5c5bb8bc7180a2f7403f84bf0215044e1b18b47172e2ddc5e38035069e1b24368871d0d420d2c7648bf906ee3012085c36b078204b408540f788d611a402583270609021e04280868083095c2d28041028502ce21b8a8d15060a6c55740798f1a044c0809029218603dc1f583e307da3afc00a8189049e01e472680b280f305dc814811301f2430c0c480791d7e0fb412785ad01f60fac00a85dd1d5e032c0a4883e80f301e440e424f8226040481480fb1d7e09c4119418981f60fac1d8411381f60fac8148eef000212ca059c5ad01662bf45c340f781f60fac814817707c6044c127849705e604ec2408ebf07da1e7c12e818904de403407b426f9d7e0fac0bb83e30276111c240829d17ae056605681de822704ec223902902ee055c03c815702ee0fac09d848107c63afc223811304de01540819029001a0bd414e8159213a000214ec027063206c40898e50852f01e41b24027804e0c6a06dc0290a6a036a082c02102090a3e2f68508850f0f8c02c4285833600bc7f24025804a3f4487042778496218c84e40038006196a121c00304850416001810483e7000c0f940878006021a08ec0030239015e001805681ab000c06a427180060a5a03cc00300f101a600180688313000c0c4419580060652137c003108d0976001887c84a7000c2e4425180060f62127c0030e85092e00186228493000c37e40278006009a103c00307f1081600182e683f3000c2cd41e9800616420f2c0030b1d07460018588836f000c23841b1800611ba0d4c00308d9058e001816282fb19fc1ed415f965e057a0a7cb4b215104f659e865281b306a406c8a6081f7000c2b385630aca14b40ee80290a52148429781db03621e341798f2102fa0fb41f1813d09fe03ec70380cb020203e47c78fa11d5e07bc119909d0aae0744128805d049d03ee00181b10f1a159c2b1817d07c63c841f6813d03ba00a4294852f05e61594296852101f6053c03c8fa11d5e42742c140fb80062e3c07d8359145e288c516858d0c0d06c609d852d0a5e0c5a0cfc1dd005214a429782f283330fb422b417f8e62282a0adc0291f7200020a0c4bb064104460c18df881d70fb42d4406b800617ac0828110807f000c31982968007000c0b08249007e4202021c4b90e25000e0f28c0903ca000c5ed81b716ea07e403540039666000c0808bb6800707940db8bdb00862f3c5bf803d03321b24373800303ca2f3c5bf821717b63f0c60a80dd16c9000e10b8b9904b601ac5d78003046e0a0424981e88087096c07580b102fe010c12d82bb056e05040a9c22900b9050612d82bb056e017401482b90576092c119404381d6096c058817f03ca2f6c15c815302b60aec32483ef060e00dc09a824b07de0fb42e8825b02b60aec15b82290282010c10280e881d7067c0f2825b17b6054c0ad82bb056e005409a887f1f860ae415d82b70c923eec10185a501d62db45aa80dd1795067e1838bdb006e096c15d82b7002a08a449085d107da06c40a0417f80d6067c15e82b702fd06c610282b902a6056c15b8229026a0a740d88923124a32cc47e414180d62db45ce8e550282081a125c57b019608020f2c56503c9092615c815302b60adc5928bc5026a091629687e28487132414282e684770f541be423187aa0ffc00f8fd281c332240938d868067049c01980c50ade0a045d880e084470c2c61741a98352138a10ac4a319ee06d2109c04b1f21084601c8b931f560c3436841b3846a0a820d4c42d04b9025629a8094814314a405041958ca20e2a0bdce1d0591) (q (ReplayFast.packedGroup 6 0xdc325864d0aee0ecc2768055002a1ce40f080ad00961e7a01bc4c9001e058401285250042040400b80150e72225c06581e1006e01ac81b8c28806f08a42bd8201002606e2012c003001e09c2001c5350005003e297800303ba14bc0148e07019604040108017099201141f3803703ae0df4007802500a22f9412582211702187a022c10109920112025c2db07ce0c6a00bc0530992040402d824301fa00547d881610196005c2f485df07da05243a7812f0e9a012c23080371f1a06ac4a687e31579012e07e84c900a6040402d824302c2005c2f485df025e3124102813d0e9a07e400a83ed00be381c7d8804b06ee02ac085824b015e042c0e5824a80970054703805306f6012c12a824b039602ba025c3511dae185438281ae802f014c26480170095016e0c884a300b606d200bc5350c4e014c31682490042430c05f801680b712a42bd8784800718cc0018161002a021470381011eda03e407e80cb004201a4861852d002e016c2bd85a100ba331405182c3105e250a02dc0210a46189c042862d0c6613241d182070042042402d8253219e06540d583651299000e0108627010a18b431984c9218616742f585df0006035426785d107da1ed46d98d231bca372401e83251089012e2d682150b5100de1388101020a14a401b80458a5a061201bc1dd01f203f47a98021006e06640228587052e0362022c0210a420112007c1dd1c0e14b45ca852900e615942a3800f0a320d7c0ee8021112e032c0258679008a040c21583608097151c007851906be077401088970196076c2b380fb17c61f8c0e881531ad1003e0078087009504363398108820706dc3914099820629c405e8a69013201e44ac8a8713c60aa42d68f2f1b3d040e04c80bd14d202d60ec81db01b6393204cc0bd14d20fac50d810314da19b405e8a69021e3afc4ac816d01320b1c3858139147a02d420b810c827302f45348edb021d02d604c80bd14d2043c75f8959145a0d8c52a843b05ca3bbc6c54099817a29a40878ebf12b219d45168a1b0532281c29a8609147a026431a90ab14aa005411c8fe88133043c05e8a691d7e256450d8535147a0a8c4f1816d145a105c52a8015123a08e404c86a70e4e0dc204cc0bd14d239dc05b80b5139602640308a4902221e42087c103017a29a403c8144821b12ac12b41038206256405e807914d1040e0eb852d14e2040c51e81dd024608e450d82a70cc6247475e89ca8207048c0be80bd821a11d405e825914e2256408180e71435040e08189cb021a11d405e825903b2247488781db14d9040e05e810d03a6075c0a240bd821a256423a810f023604e400a891d02de286c7328be3029a055c53280bd164e2d6c3b1825b01da14d451e87f100c2040a0b7c015123a043c536810d12b2074c4e584ad0a6a28f209cc10d12b229542188a07021e29b400a891d1cb21da4386813914360a647664139821a25640b78a550862281c0878a6d002a247472c875f0d72393c6e589e2821f076c50d810d12b229542188d390ec603b40ed8a1b03ba247408681d7139614ac2818e76821b0434538813914da05d40ec81d3123a272c0b9853f082a28f40878a65083a44220bac015123a286c0868a7114aa10bc7398df3159504e60ee891d02e60434538852f147a09743b180ed03b6286c13781d70606272a086c28b02ee043409c8a64821b1a4c7988a07021a180423a81d703a6286c0ba811b147a09dc86690cb1e7a2922145c01502ee0a2c07d81e08517272c48e817303b629b429a8139147a2994724847c84ef10b452a426f84b614bc51e81db1436007452a425d8cc224ea0beca6912b229540be8edb14ca29c41f18a5f196a1d4c3868df703b6286a0a2ca7112b209741378a2d002a29b450d82a7123a37dc81981450e16292451e87010f1e29947708f3d03c109be1f5825d94e2286c4ac8f0714d1095e00a891c849f060483242438026139206cc911147228fc06c8a3702e617f43ef414f829e33820f6c13b03d904c610e82330261013e69b804f1b5508fe0148e8e846f3efc1b24231836e2cf2113d0410745064e43a8bd7062a064a01dc815007508862df84fd076900ee01d8d128087134c02141ed835625320dcc8730529066e0d5894a8313134c4224185819216b2082c10506b9026e37386d5046e17cc003809a8033137c1ea83351f660c6400c8e6b093616045a590a503c9050e10d85d71f3504be3138142814f00f4097406d802a00a403686331f7234146b786ed074901b6318862b064601b40c284c3014d06161918fb91aee18ac3188207187a1c3c319852d00da3604582900e80db0c8c03683231cea18ac0f2406d8c66209c7dc8d770b8230f201cc0390dc201b2052cc55014a37920b1d0d514d610e4528414f865233a20a4c3e71cd5050e31681628253056c3c340378702147c29384a3006e209208ec957129e23ec4aa811382e643c2085c23f080d042676c83f0820b312419e810103ba17ac26286e91696032c0a7854509ba0d5c20582d90f7d03de00a890881eb0e347d6821f20e50216319813a80270704009828a80d3189c316811d00d1007e00f850a8107007c3b74081803e1b02035c0e913a5012e17b814a806f189c121403380420b7a00fcb5f006601ac6008579003e302c01b85eb14f100de00f8c0b006613240358c01168e) (ReplayFast.packedGroup 6 0x600a8037002e0584023807901420004002808f0b5a3ee436e82f9051e1f243cf8349040600341f18215063e07d402887e3188a00e400d405185861f8c60e83130073333c34f879d0071001600b8047002a04a40024047808e005c0ea4047802e0054000815b0276003c1ba81ab023a23ec4aa839302e6146c4a040298356250a00bc0150052040400b401b8a120c4c1618d0c8013006c3388009008e41f473a84990b7e13840d481e90c12000c7b681e10a6a05943cc83651d7618dc04a40099eda00840f085230a62209431380088037014407d8085030e001200bc5650a5a14bc07d81db04b6005400b856704da09e40eb856300ee1ea443587ef00ba01a4777801b16b641cc397812712a901de76c8fb908be2f8c0ce873280d3017450b889d06dd005e296852f03b6005c03b8521004214a436182730a5a14bc0ed81c708c601a200bc1db0a5e14b403b82470342005a03bc27d0bde01a60f7801680c3017464b405b8a6a007601481f2803714bc2308eef19b633cc1958c32801f294c007895700f2299c00d8a630832005448d817300b6286400e8a6f0bfa018404c847b049a12942c68761140a0a943c589e1031604844f94061801e255c6f98a050036298c00a891b00f2299c0b98a530d360f9c52e401d80b6286400d8a63002a246c007895700f2299c0b98a5300f63cc45028061013219c404285351476007434d825b19262972030c00f12ae005402d8f31140a294c03c8a670036298c20c891b02e6174423d87a70eba02a452e874b04b63cb42048f730966195c1a083370939016e007805912ad006e007895702ee045409a400f94a6005448d816b00ee026402d8a05001e299c218847b0ebe1ae40c78e5700c22782007c05b001e01dc04c81230306021c50c8eb10036096c1318f2d13c20fac6fc8a2b0a120b740e286ba803701dc04c8087143219a4091805b1d6228140078a5d0b6e294c00a891b02d60b14813870b14de1c04034801b14c501a633a90b880b7003c52e8077013216dc5298015123605ac03489e10b26016c0438a190546098c5ac405b80ee0264529806913c2164c06b800f14ba005448d816b0246299c08d843108f63e1c02d87610ebe286412f873f0f0227cc1e5910107320e6c5378a63013e1362034c00f14ba01dc04c85b714a6005448d816b024601a4537843d0cba16340448a6708f63d246f5876114c613bc3a2809b04d627cc14990b51e0211841b9835105fa01cc5238a2b1e722f52044c06914de003c52e8077013216dc52980871432409c1538f2d0a2a1c14531864b023e4072034c08914ce19d46e58a190c12003c52e8077013216dc00a891b02d604847968b530b0e00dc03440899b96294c03b84750862048479680a880ef003c52e8a5307da299c2188077011227843a78a7d143227cc69c87610e8a078c5f18a62813f047c30984111e0a18f4230834106a23d9c523408994a60fb453384310e9e022203bca5307da299c2188015123605ac502809f13c2035c72780770d7228643af827b1ed23db4537409f940a294c1f68a67002a246c72b806194de372c6598a18801f0f8c00a891b02d6294c533843100c229bc00789e107ce026408d847b0b263e1c3b08a190f1619dc0c091011c4a27cc12d8efa811328641518e8a801f01845378dcb1432294c5338431002a246c0b58d390ed21c341f380891e5a003a044c06114de299c6e58a1914a604846598a0480c3299c04489e11ed21da4386806104b609d47b58a1880c3299c00a891b011205ac7b48e57140a1d8c07689e101e2294c7fd89f307ce02645e98f2d03a6272404b80b900c23ad204dca530862039c50c408994ce294c2ca82a90862005448d816b0915021e3a78087150e2782043c2030132294c2c980d7016a16b467540779d3238ac69c4075819a36c2039c003171d01c611981fa80df0c6418d84a31e9901ae26f8e8e80d301b431a406580060cfa02ec05d00ca3afc20b806914a2106c7a58a4e80d301740328ebf082e10b42108f4b14c1019602e807902c501761b1805d100e254421f8a5680bb0194034843b14a2105c33a8ec300d210a421d8a4f1942105c034843b08520fac527806b122a288c5088a53011a0fb404c900f07c6293403885b70aa6098413189d9103e27fc083829912ba2ff438587030c7a017437c81eb051101ae1f683e3021901a60328955082e429a032c3630f61017e16f81e480bb1d1c35683d1028e04fc05b405b9eee310c23d405983b6005409d815b00a3000c259404b825601da022c209013500de29680da804b0584105400f857e05ea001c00302c2005408080fd001e076c7128f6d011214243228683004a430c1a2821d03a608cc0988ef1107e06343d18d251bd233a407485a6804b040407e800f06c602240ed8161000608742848233026220fc257868100de34946f48ce91a9e0d3c09386cc801f0714080816100060874007852f0a5a08cc00bc01513a224244e9806513ca27540b886630186250c163843f0265003e0018101043a00540b0800f008e005c0f0805907ce0f5404f4017800601d2007c101002a000c030821d03c208cc76b89e113a224244eb866d02e21aba001c003001e040426483ed0309003e319862d1db1000e00785e9000604042648184801f05840828003001e040400b8021004a))) (q (ReplayFast.packedGroup 6 0x14464d821b039200b4367872f0ee60064017405198f217440088c2518da001c17180370e5e00b410b8c80805b31b400384c105c600ec2ae8e0918e21b3c0d98d72802331b4003833700aa01f46328101002231e410c802d0476037464a402d98da086400384c105c600ec64d8031017632640168c94808b323c01e85d118da001c02280370bee326c63c804700063092023c32704250116647800705c6326403984d3000e31b4171803b108900f60238c6d000e0584284803d00aa01f46328011020231e410c809901ba1a0411d8c94807b05842848c99000e0b8c3978045007a161c0e98015121e02640bf87950dde0f8c512404583a60112023c0470646014401b803c80a3001c1718064808f323c63685091932011c0d28c24808f001c171850900e6074c0808c79008b01d4443403d993631b400385a718c900c60038c9b097a00f410d81c316621b243678c8f0ee60cdc01782ff07aa31c402283af18e900be64d800705c6325442b8598801b31b40038c25193231940068c9b01fe0f1c2e1400d8bde0262003cc65001a00dc64c8c6d097632247d88c25000231e410c8007008e00c464781ab06663ee2006cc6d1936003464a8c65095e03fc5968b92801b326c0068c9900d203fc0288c64801b322464d8339211631940068b931f661b24647868900520ebc1e78085005e31c40378308810b322464d8c65172603fc36780290dee17442fb8c79010a099a037c32318ca326c64480691932422c0088b9309b61b4435a822501be32547e28001005205e41ba80d30b0a18e411981fe80d331945c98c8909b61b4435a822501be3254277806900de0f540e2809c80df0ebc6ff8c7480d30c8c6328c89078a3ee464b40519936322403483c500a2325a034cc9b09b613bc034806f0202309425d821080d301a46444083800231e2003cc89099a001c06380c50106325463a8087184a00dc1ea8155193202748378c78810f3ec464440838182031c1be8c9480f71d3c28440759a32000c0888d190006096c51480ef1cda282c4a58f07145e309c78a905a80df31e46478c9918da050c64d4057829e30ba012c05703ba14b40b0852f004a01bc0cf856501f6076c3f5894b143e3cec03b406f804a14bc02b8565039e2e3a012c0250a5e0584296805703ba159407d81db00e6243c4a587eb1e76287a02bc003111600040cf814a805305847dc813b0002015c11781a10051015e0b0800104523bbc29a84cb1f7216b409d8f1d0022003417c80371cf2015c2f481b7040a177c09782290279015e1f3806f07da1744323864d08ee015c855837d082214d41cb828c80e314d40e7406f87de3ee2035c3c70776339200dc01b1259010e171807310621aac6928d051a36175c021405f81663abc158405d800208ca02dc4f5013101060108040804f06c401380d10481013e62c8dcd1a4e011c6f4402f898e3a0a00fc2bf04d100766a48d87000235bc68982170042021c6db84bf003e185c00e8db5031a3fbc08b81510d9612442b68d5d0d1613ec6d88073019a1eb42de84eb044d007600f86171a26021c6db80011ade085c2b284c3009e00744f18c2b0456045c2b68074803b007c0438021009e00746d9874f1046182402e807b0a6a3aea00ec5650c2e36dc0008d6f1a26005429a862b00060074625802f02ba15a402f404f8aca007c2e8804f1b66005402d404f9a26021c6db84bf000235bc26185650ba230ac22e86cf0dfe1b2436a801f0c2e085c0b0806b1912013c09682610559007e6448d13010e36dc25f80011ade085c5ec803500fe0d3c36486d10d9e1b2c36d86a10ee61bdc34580711cbe06b40dd848f0926143c288806f1b6a06342cb84f70cbe186c00f855b0efa1dd43948e2f06da024c04882a70ae208f4132406f9a26021c6db834f0d921b6c03881ad1b5a397c286806f0da21a8401a822d0bca023a038c06f001e0a046ae828304fe01bc68980871b6e0d3c36786f70ee61b2436d807f097e00046b7821717b202242ee8071046a020c28c822d031a099404d853f0a7606f2041cd13010e36dc1a7827f01120a046ae800100de1774038823505061b3c37b87730d921b6c25f8d6f042e2f646d6875b0a7e020c132809b81060b0414d801f0ad6165a044c2831a26021c6db834f0da21a8436486db00fe00d425f80011ade085c5ec836301263b2414c8db306ee36b43ad853f010609a2037cd13010e36dc1a786cb0d1600d425f80010aaa15946da818d00de13dc26a888b1a6d021e0008d6f1a26085c01b8db5032e3fbc36486cb0db61a2c64480871cbe123c044809b0aaa158c2b384f7036e17443e4409b9a2632240438089000235bc10b80371b6a3fbc36486db1cbe14340df8dad00761b4435084c90a6e41d4047c3631d9236ca044cd13000235bc10b80371b6a3fbc36786ff0c2e18cc42482aa810f322403f803b1a2600046b78217006e36d47f786cf0dfe1b4435086c90daa1324010827f050235742bd8cd701c21bc41b18087007e0d9411b87230c2e18b43138207055a059c0378261009d021e0ed80fb0489021611a82331c31020e2e985d50bae020a03bc073067e243a037cdab1b6a01cc0c440698666288a028c1611f71011e1948284807304dc0f8403782c217ac2fd401b878e088a00bcd09188234d46ce802f00920502002c3d500dd) (q (ReplayFast.packedGroup 6 0x17200bc01d0002003472680430072132472d85a88017000403884cb0191001e0398071038a073c003869e8013005c0064005800600040068e4d0031000e0d3800100060024002823300021324009852500420322002c009001a000424b84a301d608ca001c001001a39342988523001a19d4001815f0016009c0024017804a0ec200ac3ed001b003400a80030016000401b8232802b0584004c009007a000c00a8001049d002600a80050012005c0568ed707c62f5a004c0250002002434281df004e14cc2a88ed703261e4200ac0150002008c00f8009000a1494299802f0bf219f40138029041a3b5a014c0150002007c00485250a6600bc01185f90cfa005a013c02502b1008e00f8009004a1d3c00285330846056200fc01f000a02b401e8016803f0f845eb803d003300140128ed703bd005600280150aa200943a781de802b17a4118400f800201e40bb800320c90016001801102c200540128005001e00640f78023152600c401e8a890cda112400f8fb9003a3ba454880952052083a00fc13b0356258200cc161167e04ec0cd4005802a0004002821d006e15ec07a81cf0a6a2cf2002c005035604ec4a14005802a2cfc0f781611f7200740088019000a00aa00cc025001e2aac29e802d082e05842d98aad007a120c54680330cda017c77485351465005600f81610002068401a8015005200741f180790306009c76c8675007e01045f28073152a22ac00c40418bc239e4128807311f2013a01fc161002a17ea013c161002a0094284803f003e12041f1816100520054000802700da18ac0d88073110d009e01f801f0902060c03c83e302c200a40d08015006a0094000804100661bb401388868083083c01382b0807f007c24081830002389200ac3ed003d00160028014804f00740158027002b000c00a4035803e0fb401a801e807b000472640358cf60094168803f1db100ce54a800f005a2aac8198a8c803f00046148025003d00c6012800f00462a6c0898a92803f003c4eb80f70226277a00bc02503bd003629a80098006058400881cf003a000400f836b0012005c04684b3129500260068025003600040048509001e073c7d6838d00b61f7410c85591272277a00fc025000200340048509001e02640e7801d143e1a7451c801f187a3eb41c683a904363d0a00dc00100da35fa006c0330036000c005c00d0015006e00180010966009400083450bba006c018821d009a00cc0e7801d08c2348c6f38d7f1bca175c0538ddf052220da00dc1cf003611841b281ec806700942ee8345045a00d4019851703c9006e01281610022073c00e80010b62087402c801b17c6449200dc04b06ce365405982e510bd005600d801c801300540044035802a08fa010c021096100c60108722805f00841bf402d802a24aa011c015124d007e00a8910802f00544874013804a09c2006c015001a000c012800103c23db40098023005d004e00083a70e72191c2f08394801b000400a802103a6072c0e6800d003e014c10a823303ce13241ca84eb0766005a006c025001e07340e581d302c2005457b805d0992000c009800d05e6007403980771416288450f866d1dd1007e76b8013000200842758d73044e005c2648232802f00947df80aa80270584000802100260e542758d731e26200a009c161004a2bdc009869f1105004e29a81610002080c0038a0b096621a2003c363004a01cc5c180cf02320de400380a5025a07f40fb400b802a0004012800f00260784726802f00162464483853f002e05a4016400b800200bc7268025001a003c101801f1072271c15a853f012e12cc3a7873912aa026402d86450116415c3718d251b3a1fdc3bf812513e21bd4200800b01ca020200fc025001e05cc016853f003e1d3c02d402d804a00b4007402f800239340b08025001e26f448788771451008e012800f00460004726800d02c2005c0188a4514d6197c39d82fd00ae1a7c017807280630094007802302e600b65ff874f0179005e012800f0002246448f866b0ab61df43b28f69096623ea009c025002a003c0e081d3015a005c009802d0062243448989190a7a1f1a018c0ad038200940068001001e007c02d80410061007e00f8d251a9e315c69f807f00c6068a018c0010062283c52582a70966253a018c025001e14f401890f7142d00c6012800f0a7a00340b0866d1d721cec3be82fd0eca015c0398f81005f049c7dc813b12a900b60b08025001e282c510890f145205c48784013815a0584012800f0026282c510890f02e214f462983ed00e9004e0b0802d0002132c11482330af6004c449402d850e01ca015c06b21b1007e01a802b187100666918de70b4e339a008c025001b004464d800d000e31b426082e300760064612802d0106011c0e48c8f0da20e9c34c8c710092144c03383230e5e02c428481e10ba2007a016cc6d0022038a00cc011193631b40038c6501fe0f1c00c832316b9006600a8011001a0784080807b18f231b464c868100610046636800705c6004400a80191902319410f86bf16020ef41918c95019600dc11d807280330d8c00382e30992006401f8236803318cc0304011801a001c17180370e5e32646128c6d098206940798c8f074e31c2006c03d0ba2011400880190bee003200cc03d0ba201140088c25000e31b426082e318f2) (ReplayFast.packedGroup 1 0x5840028203000600040068e4d0022002400a800700160074007809506d601d400d400f802a003c0028009002a000c1018007001600ec00b83630026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23084 : (runProg 6 (evenMask 217) (s23084,get4 s23084 0) p23084).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h40 h74 h76 h82 h84 h86 h88 h94 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23084 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4178,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1287,(R (R Z5252 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2327,(R (R Z6631 u40 40) u104 104),Z2327,Z2327⟩,(R u63 Z3140 63)⟩,⟨⟨(R u1 Z201 1),Z4468,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1452,Z5523,Z1452,Z1452⟩,⟨(R u108 Z2492 108),(R (R (R (R Z6985 u40 40) u70 70) u94 94) u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4757,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1782,Z5807,Z1782,Z1782⟩,⟨Z2694,(R Z7224 u82 82),Z2694,Z2694⟩,Z3613⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5142,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z2001 u40 40),(R Z6230 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2955 113),(R (R Z7670 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4216 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1306,(R (R Z5269 u20 20) u84 84),Z1306,Z1306⟩,⟨Z2353,(R (R Z6720 u70 70) u94 94),Z2353,Z2353⟩,Z3200⟩,⟨⟨(R u79 Z334 79),Z4550,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1510,(R Z5552 u106 106),Z1510,Z1510⟩,⟨(R u113 Z2530 113),(R Z7033 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3378⟩,⟨⟨Z669,Z4813,Z669,Z669⟩,⟨Z1817,Z5918,Z1817,Z1817⟩,⟨(R u118 (R u86 Z2783 86) 118),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3654⟩,⟨⟨Z937,(R Z5172 u106 106),Z937,Z937⟩,⟨Z2105,Z6414,Z2105,Z2105⟩,⟨Z2998,(R Z7720 u94 94),Z2998,Z2998⟩,Z3880⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u82 82),(R (R Z4246 u20 20) u84 84),(R (R (R Z87 u70 70) u74 74) u82 82),(R (R (R Z87 u70 70) u74 74) u82 82)⟩,⟨Z1356,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1356,Z1356⟩,⟨Z2370,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2370,Z2370⟩,(R u63 Z3247 63)⟩,⟨⟨Z406,Z4620,Z406,Z406⟩,⟨Z1619,(R Z5665 u106 106),Z1619,Z1619⟩,⟨(R u49 Z2551 49),(R (R Z7107 u74 74) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3463⟩,⟨⟨(R u15 Z728 15),(R (R Z5058 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,(R Z6050 u70 70),Z1871,Z1871⟩,⟨(R u63 Z2826 63),Z7387,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3716⟩,⟨⟨Z1129,(R (R Z5214 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2153,(R Z6498 u94 94),Z2153,Z2153⟩,⟨(R u127 Z3050 127),Z7765,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4004⟩⟩,⟨⟨⟨Z141,(R Z4396 u106 106),Z141,Z141⟩,⟨Z1401,(R (R Z5303 u20 20) u84 84),Z1401,Z1401⟩,⟨(R Z2400 u106 106),(R (R (R Z6890 u70 70) u74 74) u94 94),(R Z2400 u106 106),(R Z2400 u106 106)⟩,(R u63 Z3267 63)⟩,⟨⟨Z484,Z4684,Z484,Z484⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5749,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),(R (R (R Z7138 u40 40) u74 74) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3525⟩,⟨⟨(R u79 Z752 79),Z5105,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1923,(R (R (R Z6144 u40 40) u74 74) u104 104),Z1923,Z1923⟩,⟨(R u118 Z2886 118),(R (R Z7612 u40 40) u104 104),(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3760⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5232 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 Z2274 108),Z6546,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3101,(R (R Z7820 u40 40) u104 104),Z3101,Z3101⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4194 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1292,(R (R Z5257 u20 20) u84 84),Z1292,Z1292⟩,⟨Z2339,(R (R Z6642 u40 40) u104 104),Z2339,Z2339⟩,(R u127 Z3154 127)⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4484,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1470,Z5532,Z1470,Z1470⟩,⟨(R u49 Z2509 49),(R (R (R Z6994 u40 40) u70 70) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3318⟩,⟨⟨(R u15 Z622 15),(R (R Z4770 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1789,Z5828,Z1789,Z1789⟩,⟨(R Z2698 u84 84),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5147,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2016,Z6260,Z2016,Z2016⟩,⟨Z2968,(R Z7691 u94 94),Z2968,Z2968⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4224 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R Z5273 u20 20) u84 84),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨Z2357,(R (R Z6731 u74 74) u82 82),Z2357,Z2357⟩,Z3209⟩,⟨⟨(R u79 Z343 79),Z4576,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1519,Z5558,Z1519,Z1519⟩,⟨(R u113 Z2534 113),(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3394⟩,⟨⟨Z689,Z4817,Z689,Z689⟩,⟨Z1828,Z5982,Z1828,Z1828⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z7279 u82 82),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,Z3677⟩,⟨⟨Z960,(R Z5177 u106 106),Z960,Z960⟩,⟨Z2128,Z6426,Z2128,Z2128⟩,⟨(R Z3012 u106 106),(R Z7731 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4316,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1371,(R (R Z5290 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2382,Z6839,Z2382,Z2382⟩,(R u127 Z3252 127)⟩,⟨⟨(R u1 Z426 1),Z4636,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1631 u24 24),Z5704,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z7114 u74 74),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3488⟩,⟨⟨(R u15 Z737 15),(R (R Z5062 u20 20) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1885,(R (R (R Z6076 u40 40) u70 70) u104 104),Z1885,Z1885⟩,⟨(R u127 Z2846 127),(R (R (R Z7446 u40 40) u85 85) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3724⟩,⟨⟨(R Z1154 u24 24),(R (R Z5219 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2157 u44 44),(R (R (R Z6508 u40 40) u94 94) u104 104),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3061 127),(R (R Z7778 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4408,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R Z5308 u20 20) u84 84),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6906 u70 70) u82 82) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z531 15),Z4700,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1734,Z5755,Z1734,Z1734⟩,⟨(R u113 Z2635 113),(R (R (R Z7155 u40 40) u74 74) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3557⟩,⟨⟨Z758,Z5114,Z758,Z758⟩,⟨Z1933,(R Z6182 u82 82),Z1933,Z1933⟩,⟨Z2912,(R (R (R Z7636 u40 40) u94 94) u104 104),Z2912,Z2912⟩,Z3764⟩,⟨⟨Z1257,(R (R Z5236 u20 20) u84 84),Z1257,Z1257⟩,⟨(R u108 Z2285 108),(R (R Z6575 u40 40) u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u108 Z3109 108),(R (R Z7831 u40 40) u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4199 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1296,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1296,Z1296⟩,⟨Z2344,(R (R Z6651 u40 40) u104 104),Z2344,Z2344⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z270 u22 22),Z4500,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5542,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2515 49),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3328⟩,⟨⟨(R u79 Z646 79),(R (R Z4775 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1799,(R Z5849 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2718 49),(R Z7249 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5153,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2025 u104 104),Z6292,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2979,(R (R (R Z7698 u40 40) u94 94) u104 104),Z2979,Z2979⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4232 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R Z5277 u20 20) u84 84),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨Z2361,(R Z6742 u74 74),Z2361,Z2361⟩,(R u118 Z3217 118)⟩,⟨⟨Z353,(R Z4596 u106 106),Z353,Z353⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5583,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),(R Z7058 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3412⟩,⟨⟨Z694,Z4838,Z694,Z694⟩,⟨(R (R Z1843 u40 40) u44 44),Z5998,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u118 (R u86 Z2797 86) 118),(R Z7343 u94 94),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,Z3684⟩,⟨⟨(R Z965 u84 84),Z5188,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2134 u106 106),Z6446,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3016 u106 106),(R (R Z7748 u40 40) u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4344 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1388,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1388,Z1388⟩,⟨Z2389,(R (R Z6849 u40 40) u104 104),Z2389,Z2389⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z450 65),(R Z4656 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1659,(R Z5710 u106 106),Z1659,Z1659⟩,⟨(R u49 Z2596 49),(R (R Z7124 u74 74) u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3495⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1899,(R Z6108 u74 74),Z1899,Z1899⟩,⟨(R u127 Z2852 127),(R Z7485 u85 85),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3739⟩,⟨⟨(R Z1181 u85 85),(R (R Z5224 u20 20) u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2212 u44 44),(R Z6530 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3071,(R (R Z7797 u40 40) u104 104),Z3071,Z3071⟩,Z4034⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4420,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1427,(R (R Z5312 u20 20) u84 84),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6925 u40 40) u70 70) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4716,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1751,(R Z5772 u106 106),Z1751,Z1751⟩,⟨Z2655,(R Z7162 u74 74),Z2655,Z2655⟩,Z3572⟩,⟨⟨(R u15 Z766 15),(R Z5131 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1950 u40 40) u54 54),(R Z6198 u82 82),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R u49 Z2927 49),Z7646,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3799⟩,⟨⟨Z1265,(R (R Z5243 u20 20) u84 84),Z1265,Z1265⟩,⟨(R u108 (R Z2289 u106 106) 108),Z6586,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,(R u108 Z3114 108),Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4208 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1302,(R (R Z5265 u20 20) u84 84),Z1302,Z1302⟩,⟨Z2349,Z6672,Z2349,Z2349⟩,Z3187⟩,⟨⟨(R u15 Z309 15),Z4512,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1503,Z5546,Z1503,Z1503⟩,⟨(R u113 Z2526 113),(R (R (R Z7019 u40 40) u70 70) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3357⟩,⟨⟨(R u79 Z657 79),(R (R Z4780 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1812,Z5869,Z1812,Z1812⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7256 u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3639⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5161,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2083,(R Z6338 u85 85),Z2083,Z2083⟩,⟨Z2989,(R (R (R Z7712 u40 40) u94 94) u104 104),Z2989,Z2989⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4239 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1344,(R (R Z5281 u20 20) u84 84),Z1344,Z1344⟩,⟨Z2365,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2365,Z2365⟩,(R u63 Z3234 63)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4606,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5656 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),(R Z7097 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3452⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4857,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u108 Z1858 108),Z6018,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2806,Z7356,Z2806,Z2806⟩,Z3703⟩,⟨⟨Z1038,(R (R Z5208 u20 20) u84 84),Z1038,Z1038⟩,⟨Z2143,(R (R Z6467 u40 40) u104 104),Z2143,Z2143⟩,⟨(R u63 Z3025 63),Z7755,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3996⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4360,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1393,(R (R Z5298 u20 20) u84 84),Z1393,Z1393⟩,⟨(R Z2396 u106 106),(R (R Z6868 u40 40) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z480 u12 12),(R Z4668 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5734 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),(R Z7131 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3506⟩,⟨⟨(R u79 Z748 79),(R (R Z5071 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1918,(R Z6134 u74 74),Z1918,Z1918⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z7585 u94 94),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,Z3746⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u108 Z2224 108),(R (R Z6541 u40 40) u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3092 u44 44),Z7804,(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4048⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4444 u106 106),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u76 Z1436 76),Z5511,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R (R Z6975 u40 40) u70 70) u104 104),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4732,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R Z1762 u106 106),(R Z5797 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2670 u20 20),(R (R Z7177 u82 82) u94 94),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3589⟩,⟨⟨(R u79 Z786 79),Z5137,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u118 Z1967 118),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2946 113),(R (R Z7660 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3829⟩,⟨⟨Z1282,(R (R Z5247 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2312,(R (R Z6603 u40 40) u104 104),Z2312,Z2312⟩,Z3119,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4180,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1288,(R (R Z5254 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2328,(R (R Z6632 u40 40) u104 104),Z2328,Z2328⟩,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z213 1),Z4470,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1456,(R Z5525 u106 106),Z1456,Z1456⟩,⟨(R u108 Z2493 108),(R (R Z6986 u70 70) u94 94),(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z4761 u106 106),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1786,Z5810,Z1786,Z1786⟩,⟨(R Z2695 u84 84),(R Z7226 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3614⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5144,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z2002 u40 40),Z6244,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2956 113),(R (R Z7672 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4218 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1307,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1307,Z1307⟩,⟨Z2354,(R Z6721 u70 70),Z2354,Z2354⟩,(R Z3201 u54 54)⟩,⟨⟨(R u79 Z335 79),(R Z4564 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1512,Z5553,Z1512,Z1512⟩,⟨(R u113 Z2531 113),(R (R Z7040 u74 74) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3380⟩,⟨⟨Z671,Z4814,Z671,Z671⟩,⟨Z1818,(R Z5958 u74 74),Z1818,Z1818⟩,⟨(R u118 (R u86 Z2788 86) 118),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3661⟩,⟨⟨(R Z940 u20 20),(R Z5173 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2107,Z6416,Z2107,Z2107⟩,⟨Z3002,(R Z7722 u94 94),Z3002,Z3002⟩,Z3881⟩⟩,⟨⟨⟨Z88,(R (R Z4248 u20 20) u84 84),Z88,Z88⟩,⟨Z1364,(R (R Z5286 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2376,(R Z6835 u94 94),Z2376,Z2376⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z408 1),(R Z4624 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1628 u24 24),Z5671,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z7108 u74 74),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3464⟩,⟨⟨(R u15 Z731 15),(R (R Z5059 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1873,(R (R Z6059 u70 70) u94 94),Z1873,Z1873⟩,⟨(R u127 Z2834 127),(R (R (R Z7427 u40 40) u85 85) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3718⟩,⟨⟨Z1141,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1141,Z1141⟩,⟨Z2154,(R Z6500 u94 94),Z2154,Z2154⟩,⟨(R u127 Z3051 127),Z7767,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4006⟩⟩,⟨⟨⟨Z148,Z4400,Z148,Z148⟩,⟨Z1407,(R (R Z5304 u20 20) u84 84),Z1407,Z1407⟩,⟨Z2401,(R (R Z6891 u70 70) u74 74),Z2401,Z2401⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z485 u12 12),Z4692,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1712,Z5751,Z1712,Z1712⟩,⟨(R u113 Z2632 113),(R (R (R Z7145 u40 40) u74 74) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3536⟩,⟨⟨(R u79 Z753 79),Z5106,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1924,(R Z6148 u74 74),Z1924,Z1924⟩,⟨(R u118 (R u88 Z2889 88) 118),(R (R Z7614 u40 40) u104 104),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,Z3761⟩,⟨⟨Z1235,(R (R Z5233 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6554,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u108 Z3105 108),(R (R Z7822 u40 40) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4196 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1293,(R (R Z5258 u20 20) u84 84),Z1293,Z1293⟩,⟨Z2341,(R (R Z6643 u40 40) u104 104),Z2341,Z2341⟩,(R u127 Z3162 127)⟩,⟨⟨Z249,Z4492,Z249,Z249⟩,⟨Z1471,Z5533,Z1471,Z1471⟩,⟨(R u49 Z2510 49),(R Z6997 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3320⟩,⟨⟨(R u15 Z633 15),(R (R Z4771 u20 20) u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1796,(R Z5843 u106 106),Z1796,Z1796⟩,⟨(R Z2699 u84 84),(R (R Z7244 u82 82) u94 94),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5149,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2019,(R (R Z6266 u40 40) u104 104),Z2019,Z2019⟩,⟨Z2976,(R Z7693 u94 94),Z2976,Z2976⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4226 u20 20) u84 84) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5274 u20 20) u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2358,(R (R Z6737 u74 74) u94 94),Z2358,Z2358⟩,(R u118 Z3211 118)⟩,⟨⟨(R u79 Z344 79),Z4580,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1525 u22 22),(R Z5559 u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2535 113),(R (R Z7047 u74 74) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3395⟩,⟨⟨Z690,(R Z4819 u106 106),Z690,Z690⟩,⟨Z1834,Z5990,Z1834,Z1834⟩,⟨(R u118 Z2793 118),(R Z7282 u82 82),(R u118 Z2793 118),(R u118 Z2793 118)⟩,Z3680⟩,⟨⟨Z961,Z5179,Z961,Z961⟩,⟨(R Z2130 u106 106),Z6428,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3013,(R (R Z7734 u40 40) u104 104),Z3013,Z3013⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4320,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1375,(R (R Z5291 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2383,(R (R Z6841 u40 40) u104 104),Z2383,Z2383⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z446 65),Z4640,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 Z1649 88),Z5706,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z7117 u74 74),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3489⟩,⟨⟨(R u15 Z741 15),(R (R Z5063 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1893,(R Z6078 u70 70),Z1893,Z1893⟩,⟨(R u127 Z2847 127),(R (R (R Z7461 u40 40) u85 85) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3733⟩,⟨⟨(R u88 Z1161 88),(R (R Z5220 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2159 u44 44),(R Z6510 u94 94),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3062 127),(R (R Z7779 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4026⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4410,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1421,(R (R Z5309 u20 20) u84 84),Z1421,Z1421⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6909 u70 70) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4708,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1735,Z5759,Z1735,Z1735⟩,⟨(R u113 Z2636 113),(R (R (R Z7157 u40 40) u74 74) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3559⟩,⟨⟨(R u15 Z760 15),Z5116,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1942,(R Z6186 u82 82),Z1942,Z1942⟩,⟨(R u49 Z2914 49),(R Z7639 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3765⟩,⟨⟨Z1259,(R (R Z5237 u20 20) u84 84),Z1259,Z1259⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z6576 u40 40) u104 104),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u108 Z3111 108),Z7839,(R u108 Z3111 108),(R u108 Z3111 108)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4200 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1297,(R (R Z5262 u20 20) u84 84),Z1297,Z1297⟩,⟨Z2345,(R (R Z6652 u40 40) u104 104),Z2345,Z2345⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z272 u22 22),Z4502,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1496 u94 94),Z5543,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2518 49),(R Z7015 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3335⟩,⟨⟨(R u79 Z647 79),(R (R Z4776 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1800,(R Z5852 u106 106),Z1800,Z1800⟩,⟨(R u49 Z2719 49),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5156,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2027 u104 104),(R Z6310 u85 85),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2981,(R Z7704 u94 94),Z2981,Z2981⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4234 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z5278 u20 20) u84 84) u106 106),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2362,(R Z6744 u74 74),Z2362,Z2362⟩,(R u118 Z3220 118)⟩,⟨⟨(R Z375 u40 40),Z4598,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5607,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),(R Z7062 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3417⟩,⟨⟨Z695,(R Z4842 u106 106),Z695,Z695⟩,⟨(R u108 Z1846 108),(R (R Z6002 u40 40) u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u118 (R u86 Z2798 86) 118),(R Z7344 u94 94),(R u118 (R u86 Z2798 86) 118),(R u118 (R u86 Z2798 86) 118)⟩,Z3686⟩,⟨⟨(R Z966 u84 84),Z5189,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2135,Z6458,Z2135,Z2135⟩,⟨(R Z3017 u106 106),(R (R Z7750 u40 40) u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R (R Z3982 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4348,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1389,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1389,Z1389⟩,⟨Z2390,(R (R Z6863 u40 40) u104 104),Z2390,Z2390⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z452 65),(R Z4658 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5716,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),(R (R Z7125 u74 74) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3496⟩,⟨⟨(R u79 Z745 79),(R (R Z5068 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1900,(R Z6118 u74 74),Z1900,Z1900⟩,⟨Z2855,(R (R Z7571 u40 40) u104 104),Z2855,Z2855⟩,Z3741⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5225 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2214 u44 44),Z6534,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3075,(R (R Z7799 u40 40) u104 104),Z3075,Z3075⟩,Z4036⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4434,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u76 Z1430 76),Z5421,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6960 u70 70) u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z550 79),Z4720,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1759 u106 106),(R Z5773 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2661,(R Z7167 u74 74),Z2661,Z2661⟩,Z3579⟩,⟨⟨(R u15 Z767 15),Z5134,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1955,(R Z6200 u82 82),Z1955,Z1955⟩,⟨(R u49 Z2932 49),Z7648,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3823⟩,⟨⟨Z1267,(R (R Z5244 u20 20) u84 84),Z1267,Z1267⟩,⟨Z2295,Z6590,Z2295,Z2295⟩,Z3115,(R Z4162 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4210 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1303,(R (R Z5266 u20 20) u84 84),Z1303,Z1303⟩,⟨Z2350,Z6706,Z2350,Z2350⟩,Z3196⟩,⟨⟨(R u15 Z320 15),Z4518,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1504,Z5547,Z1504,Z1504⟩,⟨(R u113 Z2527 113),(R (R (R Z7021 u40 40) u70 70) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3359⟩,⟨⟨(R u79 Z658 79),(R (R Z4781 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1813,Z5870,Z1813,Z1813⟩,⟨(R u113 Z2738 113),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3641⟩,⟨⟨(R Z888 u20 20),Z5166,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2084,Z6402,Z2084,Z2084⟩,⟨Z2991,(R (R (R Z7714 u40 40) u94 94) u104 104),Z2991,Z2991⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4240 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1345,(R (R Z5282 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2366,(R (R (R Z6786 u40 40) u85 85) u104 104),Z2366,Z2366⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4608,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5659,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),(R (R (R Z7100 u40 40) u74 74) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3456⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),Z4858,(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨(R u108 Z1859 108),Z6026,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u63 Z2808 63),Z7361,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3704⟩,⟨⟨(R Z1044 u22 22),(R (R Z5211 u20 20) u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2144,(R (R Z6468 u40 40) u104 104),Z2144,Z2144⟩,⟨(R u63 Z3037 63),Z7756,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4374,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1394,(R (R Z5299 u20 20) u84 84),Z1394,Z1394⟩,⟨(R Z2397 u106 106),Z6873,(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z481 u12 12),(R Z4672 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5737 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),(R Z7133 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3517⟩,⟨⟨(R u79 Z749 79),(R (R Z5072 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1919,(R Z6136 u74 74),Z1919,Z1919⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z7587 u94 94),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,Z3756⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5229 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u108 Z2225 108),(R (R Z6542 u40 40) u104 104),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3094 u44 44),Z7807,(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4452,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u76 Z1439 76),Z5512,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2477 u44 44),(R Z6978 u70 70),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4751 u20 20) u84 84),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R Z1763 u106 106),(R Z5798 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2671 u20 20),(R (R (R (R Z7195 u40 40) u82 82) u85 85) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3591⟩,⟨⟨(R u79 Z787 79),Z5138,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6210 u82 82),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2947 113),Z7663,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3830⟩,⟨⟨Z1283,(R (R Z5248 u20 20) u84 84),Z1283,Z1283⟩,⟨Z2318,(R (R Z6604 u40 40) u104 104),Z2318,Z2318⟩,Z3124,Z4172⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4186,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1289,(R (R Z5255 u20 20) u84 84),Z1289,Z1289⟩,⟨Z2330,(R (R Z6639 u40 40) u104 104),Z2330,Z2330⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z233 65),Z4476,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1464,Z5528,Z1464,Z1464⟩,⟨(R u108 Z2499 108),(R (R Z6991 u70 70) u94 94),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3316⟩,⟨⟨Z618,Z4767,Z618,Z618⟩,⟨Z1787,Z5816,Z1787,Z1787⟩,⟨(R Z2696 u84 84),(R (R (R Z7231 u40 40) u82 82) u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3615⟩,⟨⟨(R u79 Z793 79),Z5145,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2003,Z6248,Z2003,Z2003⟩,⟨(R u113 Z2958 113),Z7677,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4220 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1308,(R (R Z5271 u20 20) u84 84),Z1308,Z1308⟩,⟨Z2355,(R (R (R Z6724 u40 40) u70 70) u104 104),Z2355,Z2355⟩,(R Z3203 u54 54)⟩,⟨⟨(R u79 Z340 79),Z4568,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1513,Z5555,Z1513,Z1513⟩,⟨(R u113 Z2532 113),(R (R (R Z7042 u74 74) u82 82) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3392⟩,⟨⟨Z679,Z4815,Z679,Z679⟩,⟨Z1821,(R Z5962 u82 82),Z1821,Z1821⟩,⟨(R u118 (R u86 Z2789 86) 118),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u118 (R u86 Z2789 86) 118),(R u118 (R u86 Z2789 86) 118)⟩,Z3665⟩,⟨⟨(R Z941 u20 20),(R Z5174 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2108,(R (R Z6423 u40 40) u104 104),Z2108,Z2108⟩,⟨Z3004,(R Z7727 u94 94),Z3004,Z3004⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4250 u20 20) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1366,(R (R Z5288 u20 20) u84 84),Z1366,Z1366⟩,⟨Z2377,(R Z6836 u94 94),Z2377,Z2377⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z414 1),Z4628,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1629,Z5679,Z1629,Z1629⟩,⟨(R u113 Z2569 113),(R (R (R Z7111 u40 40) u74 74) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3465⟩,⟨⟨(R u15 Z732 15),(R (R Z5060 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1874,(R Z6062 u70 70),Z1874,Z1874⟩,⟨(R u127 Z2837 127),(R (R Z7435 u85 85) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3719⟩,⟨⟨Z1142,(R (R Z5216 u20 20) u84 84),Z1142,Z1142⟩,⟨Z2155,(R (R (R Z6506 u40 40) u94 94) u104 104),Z2155,Z2155⟩,⟨(R u127 Z3056 127),Z7770,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4014⟩⟩,⟨⟨⟨Z154,Z4404,Z154,Z154⟩,⟨(R Z1416 u20 20),(R (R Z5305 u20 20) u84 84),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R (R Z6894 u40 40) u70 70) u74 74) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z524 15),Z4694,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1723,Z5752,Z1723,Z1723⟩,⟨(R u113 Z2633 113),(R (R (R Z7152 u40 40) u74 74) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3543⟩,⟨⟨(R u79 Z754 79),(R Z5108 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1929,(R Z6158 u74 74),Z1929,Z1929⟩,⟨(R u118 (R u88 Z2898 88) 118),(R (R Z7617 u40 40) u104 104),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩,Z3762⟩,⟨⟨Z1236,(R (R Z5234 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6558,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3106,(R (R Z7827 u40 40) u104 104),Z3106,Z3106⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4197 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1294,(R (R Z5259 u20 20) u84 84),Z1294,Z1294⟩,⟨Z2342,(R (R Z6644 u40 40) u104 104),Z2342,Z2342⟩,(R u127 Z3163 127)⟩,⟨⟨Z262,Z4496,Z262,Z262⟩,⟨Z1492,(R Z5535 u106 106),Z1492,Z1492⟩,⟨(R u49 Z2511 49),(R Z7000 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3324⟩,⟨⟨(R u15 Z634 15),(R (R Z4773 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1797,(R Z5846 u106 106),Z1797,Z1797⟩,⟨Z2700,(R (R Z7245 u82 82) u94 94),Z2700,Z2700⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5150 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2022,(R (R Z6268 u40 40) u104 104),Z2022,Z2022⟩,⟨Z2977,(R Z7694 u94 94),Z2977,Z2977⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z5275 u20 20) u84 84),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2359,(R Z6738 u74 74),Z2359,Z2359⟩,(R u118 Z3214 118)⟩,⟨⟨(R u79 Z346 79),Z4588,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1526 u22 22),(R Z5568 u106 106),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2536 113),(R (R Z7049 u74 74) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3397⟩,⟨⟨Z691,Z4827,Z691,Z691⟩,⟨(R (R Z1839 u40 40) u44 44),Z5994,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z7291 u82 82),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3682⟩,⟨⟨Z962,Z5183,Z962,Z962⟩,⟨(R Z2131 u106 106),Z6434,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3014 u106 106),(R (R Z7741 u40 40) u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4336,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1377,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1377,Z1377⟩,⟨Z2384,Z6842,Z2384,Z2384⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z447 65),Z4648,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 Z1650 88),Z5707,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2575 113),(R (R Z7118 u74 74) u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3491⟩,⟨⟨(R u79 Z742 79),(R (R Z5064 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1896,(R Z6086 u70 70),Z1896,Z1896⟩,⟨(R u127 Z2849 127),(R (R (R Z7470 u40 40) u85 85) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3735⟩,⟨⟨(R u88 Z1162 88),(R (R Z5222 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2162 u44 44),(R Z6518 u94 94),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3063 127),(R (R Z7781 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4028⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4412,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u76 Z1423 76),(R (R Z5310 u20 20) u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4710,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1736,(R Z5769 u106 106),Z1736,Z1736⟩,⟨Z2645,(R Z7159 u74 74),Z2645,Z2645⟩,Z3560⟩,⟨⟨(R u15 Z761 15),Z5127,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1945 u40 40) u54 54),(R (R Z6190 u82 82) u94 94),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨(R u49 Z2920 49),Z7644,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3774⟩,⟨⟨Z1260,(R (R Z5238 u20 20) u84 84),Z1260,Z1260⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6578,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3112,Z7841,Z3112,Z3112⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4202 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1298,(R (R Z5263 u20 20) u84 84),Z1298,Z1298⟩,⟨Z2347,Z6662,Z2347,Z2347⟩,Z3175⟩,⟨⟨Z300,Z4504,Z300,Z300⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5544 u106 106),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u49 Z2524 49),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3351⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1808,Z5853,Z1808,Z1808⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z7251 u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3635⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5158 u106 106),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z2028 u104 104),(R Z6314 u85 85),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2984,(R (R (R Z7705 u40 40) u94 94) u104 104),Z2984,Z2984⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4236 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1341,(R (R Z5279 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2363,(R Z6747 u74 74),Z2363,Z2363⟩,(R Z3226 u94 94)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4600,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5653,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,(R Z7067 u74 74),Z2541,Z2541⟩,Z3418⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),Z4848,(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨(R u108 Z1852 108),(R (R Z6003 u40 40) u104 104),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u118 (R u86 Z2799 86) 118),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u118 (R u86 Z2799 86) 118),(R u118 (R u86 Z2799 86) 118)⟩,Z3697⟩,⟨⟨(R Z967 u84 84),Z5191,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2141,Z6460,Z2141,Z2141⟩,⟨Z3018,(R (R Z7751 u40 40) u104 104),Z3018,Z3018⟩,(R (R Z3984 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4352,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1390,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1390,Z1390⟩,⟨Z2394,(R (R Z6865 u40 40) u104 104),Z2394,Z2394⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z455 u74 74),(R Z4660 u106 106),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5724,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),(R (R Z7127 u74 74) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3498⟩,⟨⟨(R u79 Z746 79),(R (R Z5069 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1901,(R (R Z6126 u74 74) u94 94),Z1901,Z1901⟩,⟨Z2859,(R Z7578 u94 94),Z2859,Z2859⟩,Z3742⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5226 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u108 Z2217 108),Z6536,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3084,(R (R Z7800 u40 40) u104 104),Z3084,Z3084⟩,Z4040⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4436,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u76 Z1432 76),Z5463,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2454,(R (R (R Z6964 u40 40) u70 70) u104 104),Z2454,Z2454⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z551 79),Z4724,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1760 u106 106),Z5779,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2664,(R Z7169 u74 74),Z2664,Z2664⟩,Z3582⟩,⟨⟨(R u15 Z768 15),Z5135,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u118 Z1956 118),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2940 113),Z7651,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3826⟩,⟨⟨Z1268,(R (R Z5245 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2300,Z6598,Z2300,Z2300⟩,(R u108 Z3116 108),(R Z4164 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4212 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1304,(R (R Z5267 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2351,(R (R Z6713 u70 70) u74 74),Z2351,Z2351⟩,(R Z3198 u54 54)⟩,⟨⟨(R u79 Z328 79),Z4520,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1506,Z5548,Z1506,Z1506⟩,⟨(R u113 Z2528 113),(R Z7023 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3375⟩,⟨⟨(R u79 Z659 79),(R (R Z4782 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1814,Z5871,Z1814,Z1814⟩,⟨(R u113 Z2743 113),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3642⟩,⟨⟨(R Z889 u22 22),Z5168,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2089,(R Z6406 u94 94),Z2089,Z2089⟩,⟨Z2992,(R (R (R Z7715 u40 40) u94 94) u104 104),Z2992,Z2992⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4242 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1350,(R (R Z5283 u20 20) u84 84),Z1350,Z1350⟩,⟨Z2367,(R (R Z6822 u40 40) u104 104),Z2367,Z2367⟩,(R u63 Z3238 63)⟩,⟨⟨(R u88 Z385 88),Z4612,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5660,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),(R Z7104 u74 74),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3458⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),Z4859,(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨(R u108 Z1864 108),(R (R Z6030 u70 70) u74 74),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u63 Z2814 63),(R (R Z7379 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3708⟩,⟨⟨(R Z1046 u22 22),(R (R Z5212 u20 20) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2145,Z6482,Z2145,Z2145⟩,⟨(R u127 Z3045 127),Z7758,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4386,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1395,(R (R Z5300 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2398,(R (R (R Z6884 u70 70) u74 74) u82 82),Z2398,Z2398⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z482 u12 12),Z4676,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5742,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),(R Z7134 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3519⟩,⟨⟨(R u79 Z750 79),Z5103,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1920,(R (R (R Z6142 u40 40) u74 74) u104 104),Z1920,Z1920⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7590 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3758⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5230 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2241,(R (R Z6543 u40 40) u104 104),Z2241,Z2241⟩,⟨(R Z3096 u44 44),Z7814,(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4456,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1442 u84 84),Z5521,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2478 u40 40),(R (R Z6982 u70 70) u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4754,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1765,(R Z5800 u106 106),Z1765,Z1765⟩,⟨Z2678,(R (R Z7216 u82 82) u94 94),Z2678,Z2678⟩,Z3596⟩,⟨⟨(R u79 Z788 79),Z5140,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1977,(R Z6218 u82 82),Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R (R Z7667 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3831⟩,⟨⟨Z1285,(R (R Z5249 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2319,Z6618,Z2319,Z2319⟩,(R u63 Z3127 63),Z4174⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4188,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1290,(R (R Z5256 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2331,(R (R Z6640 u40 40) u104 104),Z2331,Z2331⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z238 65),Z4478,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1465,Z5531,Z1465,Z1465⟩,⟨(R Z2504 u104 104),(R Z6993 u70 70),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3317⟩,⟨⟨(R u15 Z621 15),(R (R Z4769 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1788,Z5824,Z1788,Z1788⟩,⟨(R Z2697 u84 84),(R (R Z7238 u82 82) u94 94),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3616⟩,⟨⟨(R u79 Z794 79),Z5146,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2015,Z6256,Z2015,Z2015⟩,⟨Z2965,(R (R (R Z7690 u40 40) u94 94) u104 104),Z2965,Z2965⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4222 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1318,(R (R Z5272 u20 20) u84 84),Z1318,Z1318⟩,⟨Z2356,(R Z6727 u70 70),Z2356,Z2356⟩,(R u118 Z3208 118)⟩,⟨⟨(R u79 Z341 79),Z4572,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1516,Z5556,Z1516,Z1516⟩,⟨(R u113 Z2533 113),(R (R Z7043 u74 74) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3393⟩,⟨⟨Z688,Z4816,Z688,Z688⟩,⟨Z1822,Z5968,Z1822,Z1822⟩,⟨(R u118 Z2790 118),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3672⟩,⟨⟨Z943,(R Z5176 u106 106),Z943,Z943⟩,⟨Z2125,(R (R Z6424 u40 40) u104 104),Z2125,Z2125⟩,⟨Z3006,(R Z7729 u94 94),Z3006,Z3006⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4252 u20 20) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1369,(R (R Z5289 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2378,(R Z6838 u94 94),Z2378,Z2378⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z415 1),Z4632,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1630 u24 24),(R Z5692 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2570 113),(R Z7112 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3467⟩,⟨⟨(R u15 Z735 15),(R (R Z5061 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1879,(R (R (R Z6075 u40 40) u70 70) u104 104),Z1879,Z1879⟩,⟨(R u127 Z2840 127),(R (R (R (R Z7437 u40 40) u85 85) u94 94) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3722⟩,⟨⟨(R Z1153 u24 24),(R (R Z5218 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2156,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2156,Z2156⟩,⟨(R u127 Z3057 127),(R (R Z7776 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4016⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4406,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R Z5307 u20 20) u84 84),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6900 u70 70) u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z525 15),Z4696,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1729,(R Z5754 u106 106),Z1729,Z1729⟩,⟨(R u113 Z2634 113),(R (R (R Z7154 u40 40) u74 74) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3553⟩,⟨⟨(R u79 Z757 79),Z5111,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1931,(R Z6172 u82 82),Z1931,Z1931⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7629,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,Z3763⟩,⟨⟨Z1256,(R (R Z5235 u20 20) u84 84),Z1256,Z1256⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6566,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u108 Z3107 108),(R (R Z7829 u40 40) u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4198 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1295,(R (R Z5260 u20 20) u84 84),Z1295,Z1295⟩,⟨Z2343,(R (R Z6650 u40 40) u104 104),Z2343,Z2343⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z268 u22 22),Z4498,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5538,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2514 49),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3325⟩,⟨⟨(R u79 Z645 79),(R (R Z4774 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1798,(R Z5848 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2713 49),(R (R Z7247 u82 82) u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5152,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2024 u104 104),Z6272,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2978,(R Z7696 u94 94),Z2978,Z2978⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4230 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R Z5276 u20 20) u84 84),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2360,(R (R (R Z6741 u40 40) u74 74) u104 104),Z2360,Z2360⟩,Z3215⟩,⟨⟨Z349,Z4592,Z349,Z349⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5571 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),(R (R Z7052 u74 74) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3399⟩,⟨⟨Z693,Z4836,Z693,Z693⟩,⟨(R (R Z1840 u40 40) u44 44),Z5996,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u118 (R u86 Z2795 86) 118),(R (R Z7336 u40 40) u104 104),(R u118 (R u86 Z2795 86) 118),(R u118 (R u86 Z2795 86) 118)⟩,Z3683⟩,⟨⟨(R Z964 u84 84),Z5186,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2133 u106 106),Z6438,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3015 u106 106),Z7744,(R Z3015 u106 106),(R Z3015 u106 106)⟩,(R (R Z3907 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4340,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1382,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1382,Z1382⟩,⟨Z2388,Z6847,Z2388,Z2388⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z449 65),(R Z4652 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1655 u94 94),Z5708,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2594,(R (R (R (R Z7121 u40 40) u74 74) u94 94) u104 104),Z2594,Z2594⟩,Z3493⟩,⟨⟨(R u79 Z743 79),(R (R Z5065 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1897,(R (R Z6102 u74 74) u82 82),Z1897,Z1897⟩,⟨(R u127 Z2850 127),(R (R (R Z7471 u40 40) u85 85) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3738⟩,⟨⟨(R u88 Z1165 88),(R (R Z5223 u20 20) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2189,(R Z6522 u94 94),Z2189,Z2189⟩,⟨Z3068,Z7786,Z3068,Z3068⟩,Z4032⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4418,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u76 Z1426 76),(R (R Z5311 u20 20) u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6921 u70 70) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4712,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1737,(R Z5770 u106 106),Z1737,Z1737⟩,⟨Z2647,(R Z7160 u74 74),Z2647,Z2647⟩,Z3561⟩,⟨⟨(R u15 Z762 15),Z5128,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z6194 u82 82),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u49 Z2921 49),(R (R Z7645 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3794⟩,⟨⟨Z1262,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1262,Z1262⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6580,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u108 Z3113 108),Z7850,(R u108 Z3113 108),(R u108 Z3113 108)⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4206 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1299,(R (R Z5264 u20 20) u84 84),Z1299,Z1299⟩,⟨Z2348,Z6670,Z2348,Z2348⟩,Z3177⟩,⟨⟨(R u15 Z308 15),Z4510,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1501,Z5545,Z1501,Z1501⟩,⟨(R u113 Z2525 113),(R (R (R Z7018 u40 40) u70 70) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3352⟩,⟨⟨(R u79 Z656 79),(R (R Z4778 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1809,Z5865,Z1809,Z1809⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z7253 u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3637⟩,⟨⟨(R (R Z886 u20 20) u22 22),Z5160,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z2029,(R (R (R Z6323 u40 40) u85 85) u104 104),Z2029,Z2029⟩,⟨Z2987,(R Z7708 u94 94),Z2987,Z2987⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4238 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1343,(R (R Z5280 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2364,(R (R Z6753 u82 82) u94 94),Z2364,Z2364⟩,(R u63 Z3232 63)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4604,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5654,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),(R (R Z7096 u74 74) u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3420⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R Z4852 u106 106),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u108 Z1853 108),(R (R Z6004 u40 40) u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u118 Z2800 118),(R (R Z7355 u40 40) u104 104),(R u118 Z2800 118),(R u118 Z2800 118)⟩,Z3701⟩,⟨⟨Z969,Z5192,Z969,Z969⟩,⟨Z2142,(R (R Z6466 u40 40) u104 104),Z2142,Z2142⟩,⟨(R u63 Z3024 63),(R (R Z7753 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4356,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1392,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1392,Z1392⟩,⟨(R Z2395 u106 106),(R (R Z6866 u40 40) u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R u127 Z3260 127)⟩,⟨⟨Z478,(R Z4664 u106 106),Z478,Z478⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5731,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2609 49),(R (R (R Z7130 u40 40) u74 74) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3500⟩,⟨⟨(R u79 Z747 79),(R (R Z5070 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,(R Z6130 u74 74),Z1911,Z1911⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R (R Z7581 u40 40) u94 94) u104 104),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3745⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5227 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u108 Z2223 108),Z6538,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3086,(R (R Z7802 u40 40) u104 104),Z3086,Z3086⟩,Z4046⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4440,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1433,Z5509,Z1433,Z1433⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6971 u70 70) u94 94),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z557 79),Z4728,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1761,Z5788,Z1761,Z1761⟩,⟨(R Z2669 u20 20),(R Z7171 u74 74),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3585⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5136,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u118 Z1958 118),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2943 113),(R (R Z7653 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3828⟩,⟨⟨Z1274,(R (R Z5246 u20 20) u84 84),Z1274,Z1274⟩,⟨Z2302,Z6600,Z2302,Z2302⟩,(R u108 Z3117 108),Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4214 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1305,(R (R Z5268 u20 20) u84 84),Z1305,Z1305⟩,⟨Z2352,(R (R Z6714 u70 70) u82 82),Z2352,Z2352⟩,(R Z3199 u54 54)⟩,⟨⟨(R u79 Z331 79),Z4538,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1507,Z5550,Z1507,Z1507⟩,⟨(R u113 Z2529 113),(R Z7026 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3376⟩,⟨⟨(R u79 Z660 79),(R (R Z4783 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1815,Z5890,Z1815,Z1815⟩,⟨(R u118 Z2781 118),(R Z7268 u82 82),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3651⟩,⟨⟨Z917,Z5171,Z917,Z917⟩,⟨Z2104,Z6410,Z2104,Z2104⟩,⟨Z2995,(R (R (R Z7717 u40 40) u94 94) u104 104),Z2995,Z2995⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4244 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1355,(R (R Z5284 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2368,(R Z6829 u94 94),Z2368,Z2368⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4618,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1606,Z5661,Z1606,Z1606⟩,⟨(R u49 Z2550 49),(R Z7106 u74 74),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3460⟩,⟨⟨(R u15 Z727 15),(R Z4888 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1867 u104 104),(R (R Z6042 u70 70) u85 85),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z7380 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3710⟩,⟨⟨(R Z1048 u22 22),(R (R Z5213 u20 20) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2146,(R Z6494 u94 94),Z2146,Z2146⟩,⟨(R u127 Z3049 127),Z7763,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4388,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1398,(R (R Z5301 u20 20) u84 84),Z1398,Z1398⟩,⟨(R Z2399 u106 106),(R (R Z6889 u70 70) u74 74),(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z483 u12 12),Z4680,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5747,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),(R Z7136 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3521⟩,⟨⟨(R u79 Z751 79),Z5104,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1922,(R (R (R Z6143 u40 40) u74 74) u104 104),Z1922,Z1922⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z7608,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,Z3759⟩,⟨⟨(R u88 Z1228 88),(R (R Z5231 u20 20) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z2273 108),(R (R Z6544 u40 40) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3100 108),(R (R Z7819 u40 40) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4460,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1447,Z5522,Z1447,Z1447⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6983 u70 70) u94 94),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4756,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1770,(R Z5801 u106 106),Z1770,Z1770⟩,⟨Z2690,(R (R (R Z7220 u40 40) u82 82) u104 104),Z2690,Z2690⟩,Z3602⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5141 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1989,(R Z6222 u82 82),Z1989,Z1989⟩,⟨(R u113 Z2953 113),(R (R Z7669 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3832⟩,⟨⟨Z1286,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1286,Z1286⟩,⟨Z2326,(R (R Z6630 u40 40) u104 104),Z2326,Z2326⟩,(R u63 Z3128 63),Z4176⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23084 ok23084)
