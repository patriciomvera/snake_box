import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s33302 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248952545) (lf 134151559610406) (lf 57349)) (node (lf 1826977) (lf 13422362691) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 123156980039726) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 134155384815684) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205143287027277828) (lf 3195187) (lf 9002956965054864048184) (lf 9740205143287027277828)) (node (lf 3959808043) (lf 1008911880586788928) (lf 3959808043) (lf 3959808043)) (node (lf 42336231399437) (lf 123159932829786) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 7305739390291907379208) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812111379) (lf 3440993) (lf 1812111379) (lf 1812111379)) (node (lf 64324987412517) (lf 100065222246416) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761481) (lf 8265123239698251857992) (lf 1761481) (lf 1761481)) (node (lf 16443662517) (lf 111055641018380) (lf 16443662517) (lf 16443662517))) (node (node (lf 101715094462613) (lf 878300893047848976) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 7527091320773662916632) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832853149) (lf 1004418175557320724) (lf 14832853149) (lf 14832853149)) (node (lf 16980599019) (lf 1044916484659019796) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1204363) (lf 3293453) (lf 8560181056392919564330) (lf 1204363)) (node (lf 2214797329) (lf 878301994572759086) (lf 2214797329) (lf 2214797329)) (node (lf 47833655336967) (lf 102266795671606) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638257863) (lf 884799) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 3473723) (lf 884804) (lf 2885804043)) (node (lf 164933992267788) (lf 963882483530252364) (lf 164933992267788) (lf 164933992267788)) (node (lf 1802445) (lf 9298140893534214635566) (lf 1802445) (lf 1802445)) (node (lf 16040911055) (lf 8117477194329896861704) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944596496389) (lf 3285391) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322573461) (lf 7896017190651223769104) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101141145) (lf 9298167939321234718810) (lf 15101141145) (lf 15101141145)) (node (lf 7986896983) (lf 1044956066809085964) (lf 7986896983) (lf 7986896983))) (node (node (lf 3959660571) (lf 878297595049787416) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957843482) (lf 9298140881439586730008) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 794719) (lf 1004396186532397094) (lf 794719) (lf 794719)) (node (lf 14020102025499227619420) (lf 8117369123332002562084) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 10000343173) (lf 3490073) (lf 990889780730953778) (lf 10000343173)) (node (lf 303139) (lf 927840484519739427) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 109964048269376) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 1044909887320064008) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1140973579) (lf 3342661) (lf 134153707094086) (lf 1140973579)) (node (lf 131403384938639) (lf 1008923977362178134) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033618214931) (lf 8265123228703135580212) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986913395) (lf 765702099425329164) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147957909) (lf 3449251) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407757334) (lf 7896125277042280857616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 1004396184519131144) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528306077753) (lf 6789167512429386874900) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286173) (lf 1116999920173121560) (lf 1286173) (lf 1286173)) (node (lf 16980123829) (lf 136349911810076) (lf 16980123829) (lf 16980123829)) (node (lf 1153045214564941984) (lf 11409285162) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 974911) (lf 8117459195324550135844) (lf 974911) (lf 974911)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 945857082321043512) (lf 13355835527)) (node (lf 1026919682161262724) (lf 1116999922186387510) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291179273090748661770) (lf 138551887888456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960523) (lf 90169080578056) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892706439) (lf 3162451) (lf 127558113624156) (lf 13892706439)) (node (lf 92487031319405306755432466) (lf 83572547584016) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2007189) (lf 8855355995265201438784) (lf 2007189) (lf 2007189)) (node (lf 16309182643) (lf 11408850956) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282175639) (lf 3539327) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558581) (lf 98966247473176) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605901) (lf 12818350092) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905641238713) (lf 945837291111743508) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 990879889489084564) (lf 1116999920441557020) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564847) (lf 9298059818845317169180) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 12348547128) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 6789167522324991524902) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 155655) (lf 3162371) (lf 828755794488393770) (lf 155655)) (node (lf 1826971) (lf 13826023502) (lf 1826971) (lf 1826971)) (node (lf 55530505183301) (lf 100067638165556) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638241445) (lf 1004423676470984774) (lf 15638241445) (lf 15638241445))) (node (node (lf 110510650499205) (lf 3326259) (lf 1098979471933669432) (lf 110510650499205)) (node (lf 129205167055019) (lf 1116999922857476160) (lf 129205167055019) (lf 129205167055019)) (node (lf 59929625468997) (lf 131956428636256) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211047) (lf 891787497708224520) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570453523) (lf 3539297) (lf 5570453523) (lf 5570453523)) (node (lf 64325255864341) (lf 119856431841296) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711950551) (lf 9298239987019668127816) (lf 16711950551) (lf 16711950551)) (node (lf 136905641205941) (lf 7248314380) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12416393367) (lf 900827137522073616) (lf 12416393367) (lf 12416393367)) (node (lf 136902151184565) (lf 8043645190834743672856) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305037) (lf 1004393987374891044) (lf 15101305037) (lf 15101305037)) (node (lf 16846315707) (lf 747687705345048612) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 134151828045866) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 918841538044854318) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821732469624815622) (lf 123157516910646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 16376389748) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476885643) (lf 3375425) (lf 1044956066809086020) (lf 11476885643)) (node (lf 11142328850567594852390) (lf 1080976073842098252) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322848423038629232654) (lf 7527136372163099492404) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1974385) (lf 134149546344456) (lf 1974385) (lf 1974385))) (node (node (lf 10182836929063844724740) (lf 3457393) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 9297969740255699828752) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 9298276037806919712880) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 6272631656766815633428) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107127819) (lf 864780748853870616) (lf 6107127819) (lf 6107127819)) (node (lf 12550758555) (lf 9298275989428408090648) (lf 12550758555) (lf 12550758555)) (node (lf 1843423) (lf 1004411579695415334) (lf 1843423) (lf 1843423)) (node (lf 16980599029) (lf 7305739405685070168100) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1105927) (lf 3490077) (lf 108863597101106) (lf 1105927)) (node (lf 1351843) (lf 981891933230809140) (lf 1351843) (lf 1351843)) (node (lf 1477237857281687560) (lf 119859653066816) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 136904835899593) (lf 666607516205088776) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3154239499) (lf 3375433) (lf 1044943972449714246) (lf 3154239499)) (node (lf 16174669969) (lf 1008926176385433690) (lf 16174669969) (lf 16174669969)) (node (lf 12470512453668770955282) (lf 9298239976024551850036) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986896947) (lf 891802890870751244) (lf 7986896947) (lf 7986896947))) (node (node (lf 12147925125) (lf 3187075) (lf 12147925125) (lf 12147925125)) (node (lf 101717107859607) (lf 9298077826646756917264) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 1004411577682149384) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259417144) (lf 801722102096216084) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10477894764999764770828) (lf 878300893853155356) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 138551351525556) (lf 7527082315773431414812) (lf 138551351525556) (lf 138551351525556)) (node (lf 942183) (lf 1099000916034355242) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 111061680865316) (lf 2105583) (lf 2105583)))) (node (node (node (lf 7305658333200028598407) (lf 3309863) (lf 108863999754296) (lf 7305658333200028598407)) (node (lf 56628540137479) (lf 927848738104918074) (lf 56628540137479) (lf 56628540137479)) (node (lf 113813212455051) (lf 123158993305676) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943819) (lf 6789167505832317108232) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 3473751) (lf 134155988795496) (lf 9346855575561)) (node (lf 133602945179827) (lf 7526956208386795044880) (lf 133602945179827) (lf 133602945179827)) (node (lf 65426781003847) (lf 9298167925027583557696) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867109) (lf 11945787404) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14429905047) (lf 107214597963811) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023607) (lf 109961363914776) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555702301) (lf 122609640030220) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249018041) (lf 1098959680724041748) (lf 17249018041) (lf 17249018041))) (node (node (lf 778273) (lf 12080930868) (lf 778273) (lf 778273)) (node (lf 11806492703664705568800) (lf 9298077833243826683932) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925315) (lf 122607895412792) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 97867675353126) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 8560118005998136262698) (lf 1138821)) (node (lf 1564815) (lf 15033172035) (lf 1564815) (lf 1564815)) (node (lf 97926681079912863791333380) (lf 112162266251316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 1004418179181199434) (lf 7449944167) (lf 7449944167))) (node (node (lf 900799099506311300) (lf 3473719) (lf 108858899480644) (lf 900799099506311300)) (node (lf 1053937981793255562) (lf 963880284506996808) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12249124504285601153092) (lf 138554572243056) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449960495) (lf 1098953083654275080) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013723795) (lf 3342691) (lf 12013723795) (lf 12013723795)) (node (lf 12416622771) (lf 138548129792016) (lf 12416622771) (lf 12416622771)) (node (lf 16711868569) (lf 9298140910026889052236) (lf 16711868569) (lf 16711868569)) (node (lf 16980549813) (lf 13556596748) (lf 16980549813) (lf 16980549813))) (node (node (lf 101715094446217) (lf 981891930814890000) (lf 101715094446217) (lf 101715094446217)) (node (lf 1116998273120780468) (lf 7600977376260437671960) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123709890863261) (lf 105014366863396) (lf 123709890863261) (lf 123709890863261)) (node (lf 9298289549712696230074) (lf 93469494558756) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 2483101701) (lf 3195157) (lf 828760192534904882) (lf 2483101701)) (node (lf 12953329821) (lf 1008913530592428078) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489772093634) (lf 105565599039546) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642343) (lf 666607512983797768) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42332338626571) (lf 3506497) (lf 1099005860212703300) (lf 42332338626571)) (node (lf 11745452199) (lf 1135019269370642508) (lf 11745452199) (lf 11745452199)) (node (lf 113813078204559) (lf 8043699249423435006004) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657386792662171752) (lf 9003056017858387312648) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 99516071190675) (lf 3178869) (lf 99516071190675) (lf 99516071190675)) (node (lf 16443154581) (lf 7600896307069098344464) (lf 16443154581) (lf 16443154581)) (node (lf 50033349713947) (lf 122607895044152) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577781975) (lf 7305649324896429572116) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550643867) (lf 918841536568459288) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 102265050841116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 1004418176765280294) (lf 1843297) (lf 1843297)) (node (lf 16980549853) (lf 9002839860469435924516) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4764803079) (lf 3440927) (lf 127555295051826) (lf 4764803079)) (node (lf 1351717) (lf 878307492667850806) (lf 1351717) (lf 1351717)) (node (lf 127556839325832) (lf 138551351017536) (lf 127556839325832) (lf 127556839325832)) (node (lf 1080992019110461640) (lf 8559955857719852957704) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5301985295) (lf 3293515) (lf 13556875338) (lf 5301985295)) (node (lf 16107552912) (lf 1080987068958376032) (lf 16107552912) (lf 16107552912)) (node (lf 8929206034056095482002) (lf 9298077849736501100602) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 1098968476816801804) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691192343) (lf 3416479) (lf 3691192343) (lf 3691192343)) (node (lf 135801968418983) (lf 6862891440528599253016) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 1004418174752014344) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554745) (lf 801722104780570644) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10478164980977407000588) (lf 900827138327379996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138551351476380) (lf 9297969746852769595420) (lf 138551351476380) (lf 138551351476380)) (node (lf 876611) (lf 11946156082) (lf 876611) (lf 876611)) (node (lf 2056431) (lf 127554355527716) (lf 2056431) (lf 2056431)))) (node (node (node (lf 40133315338245) (lf 3375405) (lf 8117477220718175928376) (lf 40133315338245)) (node (lf 100617059360903) (lf 1116999922454822970) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478226456770) (lf 123159127523406) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15772246187) (lf 8560054936911655288840) (lf 15772246187) (lf 15772246187))) (node (node (lf 1224996691971784716) (lf 3391835) (lf 1099005860212736104) (lf 1224996691971784716)) (node (lf 8929043885775664726162) (lf 6420169578360718196752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248573974) (lf 8043699260418551283784) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13724936103172250681396) (lf 909828284765110284) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 31337759301653) (lf 117660831105059) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524279119897) (lf 119856968712216) (lf 66524279119897) (lf 66524279119897)) (node (lf 12839366271999406604316) (lf 1004396185324437524) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8389615707) (lf 9002902902068126203924) (lf 8389615707) (lf 8389615707))) (node (node (lf 188431) (lf 13087719478) (lf 188431) (lf 188431)) (node (lf 17248559289) (lf 9298167905236374257692) (lf 17248559289) (lf 17248559289)) (node (lf 1876069) (lf 122609103093828) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 909818389160558630) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 11409063978) (lf 1138823)) (node (lf 2214830105) (lf 16644595832) (lf 2214830105) (lf 2214830105)) (node (lf 47834058006599) (lf 123157382692916) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798631) (lf 14966997074) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 3277113) (lf 111057922768964) (lf 1138699)) (node (lf 7315218469) (lf 1117002671837872200) (lf 7315218469) (lf 7315218469)) (node (lf 14765629642) (lf 8265006131814288850990) (lf 14765629642) (lf 14765629642)) (node (lf 16175194319) (lf 8117459179931387346952) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161436819) (lf 3309929) (lf 14161436819) (lf 14161436819)) (node (lf 12148170901) (lf 6862999522521609830416) (lf 12148170901) (lf 12148170901)) (node (lf 2040009) (lf 9150666036628746534988) (lf 2040009) (lf 2040009)) (node (lf 8121147507) (lf 14764703756) (lf 8121147507) (lf 8121147507))) (node (node (lf 12416458905) (lf 1135014318145765392) (lf 12416458905) (lf 12416458905)) (node (lf 1116998273120764056) (lf 8855355973274968883224) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 16980353181) (lf 1004418176631062564) (lf 16980353181) (lf 16980353181)) (node (lf 70926889558109) (lf 6789203550022498926628) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 4630618117) (lf 3375385) (lf 828760195219259442) (lf 4630618117)) (node (lf 12953329809) (lf 878304193998700596) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 123157785346106) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 74771354189832) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5167521805) (lf 3195205) (lf 8560199086184591867974) (lf 5167521805)) (node (lf 16040452263) (lf 1080977173353726030) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998018190) (lf 8043708256622689763380) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194345) (lf 828743699054886924) (lf 16175194345) (lf 16175194345))) (node (node (lf 86321931657349) (lf 3252619) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772796967) (lf 9150449830861283524624) (lf 31339772796967) (lf 31339772796967)) (node (lf 104575551798932480008470554) (lf 122604673400840) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2039929) (lf 738671709997269012) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 981891931351760920) (lf 12550627467) (lf 12550627467)) (node (lf 12550840477) (lf 113260167282716) (lf 12550840477) (lf 12550840477)) (node (lf 12987084341976450695200) (lf 828755794152849450) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056879) (lf 1044925280483311652) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 9003056040948131495986) (lf 10134560903)) (node (lf 125906229436549) (lf 963877534855512118) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979623499) (lf 119860189937736) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 6567779555349635563528) (lf 1925227) (lf 1925227))) (node (node (lf 13892722831) (lf 3440975) (lf 120960372670546) (lf 13892722831)) (node (lf 1466419) (lf 1117024662070427760) (lf 1466419) (lf 1466419)) (node (lf 16443482323) (lf 9298059838636526469184) (lf 16443482323) (lf 16443482323)) (node (lf 16577880275) (lf 990883183660941324) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838659591) (lf 3383707) (lf 5838659591) (lf 5838659591)) (node (lf 9076653869361651925142) (lf 8264843990133075312664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 122606552645644) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 828743702544842772) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14832345243) (lf 963877533110681628) (lf 14832345243) (lf 14832345243)) (node (lf 516143) (lf 8265006121918684200988) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 1099000916571226162) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 9003001990056021557284) (lf 1958111) (lf 1958111)))) (node (node (node (lf 79791760533807327459983364) (lf 3408175) (lf 127555697705016) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 918841539252813888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 123159664394326) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389501035) (lf 97865662087176) (lf 8389501035) (lf 8389501035))) (node (node (lf 10805715081) (lf 3293533) (lf 10805715081) (lf 10805715081)) (node (lf 31339638579237) (lf 7895909104260166680592) (lf 31339638579237) (lf 31339638579237)) (node (lf 16577650839) (lf 9298077857433082495048) (lf 16577650839) (lf 16577650839)) (node (lf 16712114419) (lf 1044936275599491084) (lf 16712114419) (lf 16712114419))) (node (node (lf 10330320810210796666888) (lf 878285499884830736) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11511308769138242387992) (lf 138548666662936) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 139103322218715) (lf 1004411578487455764) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255266907) (lf 127553281785876) (lf 8255266907) (lf 8255266907))) (node (node (lf 1319067) (lf 12885450816) (lf 1319067) (lf 1319067)) (node (lf 1597507) (lf 105564793733166) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 7248314431) (lf 7047258149) (lf 7047258149)) (node (lf 17249050849) (lf 108862791794726) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 155653) (lf 17248952513) (lf 6789203553321033809962) (lf 155653)) (node (lf 1269911) (lf 13423370312) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 131953073193006) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1004413780866187334) (lf 7852564517) (lf 7852564517))) (node (node (lf 84122371432583) (lf 3227955) (lf 990893080339775544) (lf 84122371432583)) (node (lf 7181131819) (lf 1008913531800387648) (lf 7181131819) (lf 7181131819)) (node (lf 59929625469003) (lf 131956025983066) (lf 59929625469003) (lf 59929625469003)) (node (lf 8389501005) (lf 101164197019656) (lf 8389501005) (lf 8389501005))) (node (node (lf 3422724115) (lf 3473761) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412501) (lf 105562780467216) (lf 64324987412501) (lf 64324987412501)) (node (lf 2040023) (lf 9150566955237920948296) (lf 2040023) (lf 2040023)) (node (lf 16980582645) (lf 557068) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893333) (lf 878301992559493136) (lf 10268893333) (lf 10268893333)) (node (lf 136902151184567) (lf 7084387477402337886232) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053766861) (lf 1004423673115541524) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980599003) (lf 9003056024455457079316) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335435) (lf 3326221) (lf 891806191956049962) (lf 1335435)) (node (lf 4362346521) (lf 878304193596047406) (lf 4362346521) (lf 4362346521)) (node (lf 56630687948871) (lf 105565330604086) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257831) (lf 884831) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033287691) (lf 3506491) (lf 16375513156) (lf 5033287691)) (node (lf 164933992218636) (lf 981896882039767116) (lf 164933992218636) (lf 164933992218636)) (node (lf 61028197556295) (lf 7527091336166825705524) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 8560199052099731406856) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004497941) (lf 3375473) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622757) (lf 8043591143241168617488) (lf 12416622757) (lf 12416622757)) (node (lf 16711950489) (lf 9150666047623862812768) (lf 16711950489) (lf 16711950489)) (node (lf 7986667575) (lf 120953527566348) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 878300893584719896) (lf 6107144219) (lf 6107144219)) (node (lf 12550824107) (lf 9298167903037351002136) (lf 12550824107) (lf 12550824107)) (node (lf 778331) (lf 1004400584578973734) (lf 778331) (lf 778331)) (node (lf 14020102025499227553884) (lf 8560090981101837107236) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 11074084997) (lf 3375389) (lf 1044932977064706098) (lf 11074084997)) (node (lf 319523) (lf 927848737702264884) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 112163071557696) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 74774038544392) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1140973575) (lf 3162439) (lf 8560235114981610897478) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 1080981571400237142) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512453668972421186) (lf 8855419039062914973748) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7852679251) (lf 801730896981164044) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516339626117) (lf 3473785) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957927) (lf 8265060158517142978576) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 1004400582565707784) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710259515496) (lf 93468420816916) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 15944730714125) (lf 1135014318682636312) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980123805) (lf 138548935098396) (lf 16980123805) (lf 16980123805)) (node (lf 843877) (lf 1004418177033715754) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 8560181053094384680996) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 1044936275599589432) (lf 11208417415)) (node (lf 1026919682161262724) (lf 1135014320695902262) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291233316286277107722) (lf 113263388508236) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449960491) (lf 8560027915313891016712) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892968591) (lf 3277139) (lf 14764834908) (lf 13892968591)) (node (lf 92487031319406406267060242) (lf 6641512492847125954576) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16443482261) (lf 9150503900445091135552) (lf 16443482261) (lf 16443482261)) (node (lf 9224480056519836713138) (lf 990885382684229644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429659287) (lf 107212584542232) (lf 14429659287) (lf 14429659287)) (node (lf 31339772813337) (lf 100065759117336) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398229021) (lf 122608834625548) (lf 51133398229021) (lf 51133398229021)) (node (lf 16712114361) (lf 990873288056537108) (lf 16712114361) (lf 16712114361))) (node (node (lf 270363) (lf 1135014318951071772) (lf 270363) (lf 270363)) (node (lf 1581121) (lf 8043699236229295472668) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 14966784056) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 7305676356389798494246) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 7305739408983605051434) (lf 286739)) (node (lf 1237135) (lf 14362894422) (lf 1237135) (lf 1237135)) (node (lf 42336097181701) (lf 102266661453876) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547813) (lf 122608834936902) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 3391797) (lf 909835981346619460) (lf 110511187435657)) (node (lf 129204361715851) (lf 1135014321366990912) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132458639373) (lf 136354475212896) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 9127362568) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 3162467) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 123154966773776) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101255833) (lf 8265105227498765598796) (lf 15101255833) (lf 15101255833)) (node (lf 16712114357) (lf 13288128524) (lf 16712114357) (lf 16712114357))) (node (node (lf 88520954912905) (lf 918841536031588368) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614280857) (lf 8265006119719660945432) (lf 136901614280857) (lf 136901614280857)) (node (lf 16980386013) (lf 1004396186398179364) (lf 16980386013) (lf 16980386013)) (node (lf 16846250203) (lf 6567806592340562624548) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1089541) (lf 3490065) (lf 990885383758381098) (lf 1089541)) (node (lf 6510092321) (lf 927848737299611694) (lf 6510092321) (lf 6510092321)) (node (lf 127007486189767) (lf 131953610063926) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781927) (lf 122609640243282) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624369291) (lf 3408193) (lf 120953527566404) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 1117004865827602467) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920488879339945998) (lf 7527172400960118521908) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856946281) (lf 8117513223126915891208) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182836931262867980292) (lf 3482023) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702591025317) (lf 7084369458605781860368) (lf 134702591025317) (lf 134702591025317)) (node (lf 51133398278219) (lf 122604673818632) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130743) (lf 6567779561946705330196) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107389979) (lf 878307490654584856) (lf 6107389979) (lf 6107389979)) (node (lf 16845856939) (lf 95667980976156) (lf 16845856939) (lf 16845856939)) (node (lf 1827035) (lf 1004413778718703654) (lf 1827035) (lf 1827035)) (node (lf 16980599005) (lf 101166076067876) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1006706695) (lf 3522845) (lf 8560181060790966075442) (lf 1006706695)) (node (lf 1368227) (lf 1008913530995081268) (lf 1368227) (lf 1368227)) (node (lf 15638012103) (lf 123158187999296) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803273) (lf 7305577260705321746440) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5301723147) (lf 3424585) (lf 9003056051943247773766) (lf 5301723147)) (node (lf 16174817425) (lf 1080983770423492698) (lf 16174817425) (lf 16174817425)) (node (lf 14698602707) (lf 7527136373262611120182) (lf 14698602707) (lf 14698602707)) (node (lf 8255332435) (lf 11006148620) (lf 8255332435) (lf 8255332435))) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669479) (lf 85772107743256) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 1004413776705437704) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710125199416) (lf 7305712375291212873748) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 85837127537679366701088780) (lf 878301993364799516) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1135012671697354908) (lf 8043591149838238384156) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 843843) (lf 1004403883919212594) (lf 843843) (lf 843843)) (node (lf 2105567) (lf 8117477209723059650596) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1122313) (lf 3326247) (lf 8560181064089500958776) (lf 1122313)) (node (lf 10847144907794593103878) (lf 981891933633462330) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410282221707) (lf 131955086458956) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943787) (lf 765686708007419912) (lf 16040943787) (lf 16040943787))) (node (node (lf 18143082815497) (lf 3490135) (lf 16375513196) (lf 18143082815497)) (node (lf 133603213631667) (lf 8264825971336519286800) (lf 133603213631667) (lf 133603213631667)) (node (lf 47834326425623) (lf 9298239982621621616704) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867061) (lf 1044932977064558604) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7896026202252887867526) (lf 109964249595939) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279136281) (lf 112160387203096) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 134155384815628) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712016057) (lf 108861583835156) (lf 16712016057) (lf 16712016057))) (node (node (lf 221207) (lf 12080144436) (lf 221207) (lf 221207)) (node (lf 1441222253865320480) (lf 8265123215508996046876) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1990851) (lf 1099000916973879352) (lf 1990851) (lf 1990851)) (node (lf 8658034785) (lf 828753595465138214) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 828755797172748330) (lf 1204357)) (node (lf 1826959) (lf 15033983072) (lf 1826959) (lf 1826959)) (node (lf 11953940559313576148996) (lf 113261777895476) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986815079) (lf 122609103372362) (lf 7986815079) (lf 7986815079))) (node (node (lf 900803497552822404) (lf 3506487) (lf 1098987168514752580) (lf 900803497552822404)) (node (lf 1053944578863022218) (lf 981894683016511560) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12249052438445024641036) (lf 138555109113976) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449731119) (lf 7453376393276635529224) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 3178857) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 6641611572038928285712) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843401) (lf 8855446073854818779212) (lf 1843401) (lf 1843401)) (node (lf 16443547829) (lf 990902974870536204) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268876937) (lf 1008913528579162128) (lf 10268876937) (lf 10268876937)) (node (lf 9150449853405433594008) (lf 7896125281440327368728) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 139103322218653) (lf 122606552907812) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 8117333094534983532580) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 101167015591986) (lf 4630585349)) (node (lf 15100813469) (lf 1080971124630487086) (lf 15100813469) (lf 15100813469)) (node (lf 7896134315035445444742) (lf 109963645616186) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755017) (lf 738665108095467528) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1140957189) (lf 3522881) (lf 134148204101700) (lf 1140957189)) (node (lf 11745452175) (lf 963883583041880142) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998051014) (lf 8265060178308352278580) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200723052) (lf 738671705165299724) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10268876947) (lf 3195253) (lf 10268876947) (lf 10268876947)) (node (lf 134702322458773) (lf 8043618164838932889616) (lf 134702322458773) (lf 134702322458773)) (node (lf 67626072694811) (lf 122608834625599) (lf 67626072694811) (lf 67626072694811)) (node (lf 16577781943) (lf 90169885884436) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698127515) (lf 927848735823216664) (lf 14698127515) (lf 14698127515)) (node (lf 12953542837) (lf 105563585773596) (lf 12953542837) (lf 12953542837)) (node (lf 1585337444088922204) (lf 1004423674323501094) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1153060609606975708) (lf 891802890871013412) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4764852231) (lf 3473695) (lf 11946262578) (lf 4764852231)) (node (lf 3557072901) (lf 900827140072210486) (lf 3557072901) (lf 3557072901)) (node (lf 1663051) (lf 112163608428616) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 666607518889443336) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9731956875) (lf 3391821) (lf 134153975529546) (lf 9731956875)) (node (lf 131954281660560) (lf 1117015863829921888) (lf 131954281660560) (lf 131954281660560)) (node (lf 1810643) (lf 8855419042361449857082) (lf 1810643) (lf 1810643)) (node (lf 16846332147) (lf 765703198936973324) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838675991) (lf 3506557) (lf 5838675991) (lf 5838675991)) (node (lf 135801968320663) (lf 7084252369413516525592) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 1004423672310235144) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130793) (lf 828743699860488212) (lf 16712130793) (lf 16712130793))) (node (node (lf 10478164982626875768844) (lf 918820090991108124) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 532543) (lf 7084369465202851627036) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 14966734898) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 11006738468) (lf 2056415) (lf 2056415)))) (node (node (node (lf 40133852209157) (lf 3391789) (lf 909828287046959160) (lf 40133852209157)) (node (lf 127005875364007) (lf 1135014320964337722) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 131955220676686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1126030764498567338) (lf 765686710691774472) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1224996691971784712) (lf 3490139) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8929061900174174208146) (lf 6641530507245635469328) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14430134471) (lf 8265060189303468556360) (lf 14430134471) (lf 14430134471)) (node (lf 13724918087124272316468) (lf 12348489740) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 18143619751945) (lf 119859854393379) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524816023577) (lf 123155503644696) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492372788972978204) (lf 1004400583371014164) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8389615675) (lf 111060607123476) (lf 8389615675) (lf 8389615675))) (node (node (lf 516119) (lf 13087752250) (lf 516119) (lf 516119)) (node (lf 1581217) (lf 9298275991627431346204) (lf 1581217) (lf 1581217)) (node (lf 7315726437) (lf 778308) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 11140628518) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 1044928579018194986) (lf 1204359)) (node (lf 2214830097) (lf 16912769148) (lf 2214830097) (lf 2214830097)) (node (lf 56630151028807) (lf 131953475846196) (lf 56630151028807) (lf 56630151028807)) (node (lf 6912794663) (lf 14764728412) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 3359035) (lf 14093533252) (lf 1006739467)) (node (lf 7315218445) (lf 1135017070347386952) (lf 7315218445) (lf 7315218445)) (node (lf 1679562) (lf 7527172397661583638574) (lf 1679562) (lf 1679562)) (node (lf 16175194287) (lf 891787500258377736) (lf 16175194287) (lf 16175194287))) (node (node (lf 7748434236364146507923) (lf 3342697) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443154611) (lf 7084360451406527102992) (lf 16443154611) (lf 16443154611)) (node (lf 1646745) (lf 9298239989218691383372) (lf 1646745) (lf 1646745)) (node (lf 8121147495) (lf 15570108428) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393353) (lf 878287699444989976) (lf 12416393353) (lf 12416393353)) (node (lf 1531963) (lf 9150503878454858579992) (lf 1531963) (lf 1531963)) (node (lf 139103053652125) (lf 1004423674189283364) (lf 139103053652125) (lf 139103053652125)) (node (lf 68727329366109) (lf 801730898189238308) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2483200005) (lf 3408153) (lf 891810587452407858) (lf 2483200005)) (node (lf 15100813457) (lf 878307492533633076) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 131953878499386) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 891787497707765768) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5167620109) (lf 3227973) (lf 120959567364166) (lf 5167620109)) (node (lf 96218744414351) (lf 1117005970372755534) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092016033906830) (lf 8265069185507607035956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 9932275724) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537345173) (lf 3375481) (lf 10537345173) (lf 10537345173)) (node (lf 65424633258023) (lf 8265042144118633463824) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 1004384089891045384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440393833) (lf 91269397528596) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698111115) (lf 1008895936929988632) (lf 14698111115) (lf 14698111115)) (node (lf 16980074677) (lf 119857237147676) (lf 16980074677) (lf 16980074677)) (node (lf 1585337444088922144) (lf 1004403883382341674) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1007735) (lf 90167201792036) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 891813885987291192) (lf 11208302727)) (node (lf 98967120789636) (lf 981891933365026870) (lf 98967120789636) (lf 98967120789636)) (node (lf 50032947060747) (lf 123158724870216) (lf 50032947060747) (lf 50032947060747)) (node (lf 7449976939) (lf 6789140484234552836104) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222795) (lf 3457359) (lf 127557442535506) (lf 11745222795)) (node (lf 63225610018867) (lf 1135039060579942512) (lf 63225610018867) (lf 63225610018867)) (node (lf 16443400341) (lf 7600977398250670227520) (lf 16443400341) (lf 16443400341)) (node (lf 16577880243) (lf 91266713174028) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 3408255) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 9150287705672744402968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817037) (lf 122606686879756) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249018101) (lf 891794094777991188) (lf 17249018101) (lf 17249018101))) (node (node (lf 10805813397) (lf 981891931620196380) (lf 10805813397) (lf 10805813397)) (node (lf 1581247) (lf 9150449837458353291292) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 122607895085112) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 1044925280752042020) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9740205138888510980100) (lf 3457327) (lf 12348915768) (lf 9740205138888510980100)) (node (lf 1035927981061849222) (lf 927848738507571264) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 131955757547606) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 8560090965708674318344) (lf 7584194661) (lf 7584194661))) (node (node (lf 87970662170760) (lf 3318163) (lf 87970662170760) (lf 87970662170760)) (node (lf 31339638579221) (lf 8264843985735028801552) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 8265069196502723313736) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641320629) (lf 101162317971468) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10330428900450345598996) (lf 878287698908119056) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106115288719541) (lf 7084333434206809341976) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709890977949) (lf 1004413777510744084) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255266875) (lf 9932996628) (lf 8255266875) (lf 8255266875))) (node (node (lf 1319063) (lf 13087801408) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 109962840309806) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 12818677828) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 891803992932794406) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 286725) (lf 17248821441) (lf 97867943788586) (lf 286725)) (node (lf 1269903) (lf 13691543628) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 136351119769646) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 14966898758) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499207) (lf 3277107) (lf 9003002001051137835064) (lf 110510650499207)) (node (lf 90068884532267569981440010) (lf 1080971125838446656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458688525) (lf 136354072559706) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016824881924623630630988) (lf 8560117987306438590472) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5570207763) (lf 3490145) (lf 5570207763) (lf 5570207763)) (node (lf 31339638464533) (lf 109960827043856) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761433) (lf 9298140907827865796680) (lf 1761433) (lf 1761433)) (node (lf 139104933028021) (lf 120952453627916) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 101715094462601) (lf 878304191582781456) (lf 101715094462601) (lf 101715094462601)) (node (lf 136901614297241) (lf 8264979098121896673304) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733389981) (lf 122605479493652) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980598971) (lf 6272640672762163413028) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597579) (lf 3375377) (lf 127554758180906) (lf 1597579)) (node (lf 6509830169) (lf 878307492130979886) (lf 6509830169) (lf 6509830169)) (node (lf 47834057990151) (lf 109963377180726) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911047) (lf 1826924) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3522875) (lf 990907372917112900) (lf 11476787339)) (node (lf 1433647) (lf 1008918473160097827) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 8855274923874838855732) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 127552476479496) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182728842672787832836) (lf 3408241) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416622741) (lf 8264952072126085890064) (lf 12416622741) (lf 12416622741)) (node (lf 16711753881) (lf 9298240000213807661152) (lf 16711753881) (lf 16711753881)) (node (lf 16712130803) (lf 127550597431308) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107127827) (lf 878301993096364056) (lf 6107127827) (lf 6107127827)) (node (lf 12550824091) (lf 9150666008041444212760) (lf 12550824091) (lf 12550824091)) (node (lf 778327) (lf 1004403883113906214) (lf 778327) (lf 778327)) (node (lf 14020088513050675347548) (lf 801730900873592868) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11074183301) (lf 3391773) (lf 97863783186482) (lf 11074183301)) (node (lf 352291) (lf 963869282075574307) (lf 352291) (lf 352291)) (node (lf 1477237857281687620) (lf 113262583201856) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 136905372803301) (lf 6051198663690790535176) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3154255887) (lf 3293511) (lf 8560280150977884684358) (lf 3154255887)) (node (lf 12953444497) (lf 1117010368419266646) (lf 12953444497) (lf 12953444497)) (node (lf 12470404365078690807826) (lf 9298140896832749518900) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7852679219) (lf 828752495148040204) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312389) (lf 3506553) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957911) (lf 8855355968876922372112) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 1004403881100640264) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259515448) (lf 8560054943508725055508) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 18143888187405) (lf 13087506460) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980025501) (lf 7895990175650529263644) (lf 16980025501) (lf 16980025501)) (node (lf 942181) (lf 1004423674591936554) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 891802893421166628) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13355901063) (lf 3211559) (lf 101162318069816) (lf 13355901063)) (node (lf 1368103) (lf 878307492936286266) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 117661435084876) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255266891) (lf 738665112927502344) (lf 8255266891) (lf 8255266891))) (node (node (lf 7600842263877932630150) (lf 3359063) (lf 134155183489116) (lf 7600842263877932630150)) (node (lf 102816619602099) (lf 6715299469142098378768) (lf 102816619602099) (lf 102816619602099)) (node (lf 134155184259220) (lf 9298077853035035983936) (lf 134155184259220) (lf 134155184259220)) (node (lf 2007157) (lf 1044928579017981964) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 107212852977692) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136309) (lf 102264782405656) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605853) (lf 778252) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018089) (lf 1044916484390289428) (lf 17249018089) (lf 17249018089))) (node (node (lf 270359) (lf 13087653934) (lf 270359) (lf 270359)) (node (lf 1441187619047669792) (lf 8265060165114212745244) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1892515) (lf 1004418177973239864) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 93469628776486) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 7453313361573549899818) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 14631329882) (lf 1564823) (lf 1564823)) (node (lf 11953940561512800755778) (lf 105565196386356) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 134155989721252) (lf 1099000917913403462) (lf 134155989721252) (lf 134155989721252))) (node (node (lf 684626317392527492) (lf 3424565) (lf 13288128580) (lf 684626317392527492)) (node (lf 837765199679471754) (lf 918844288233209928) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928551661581) (lf 138553498501216) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584210991) (lf 990866690986770440) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 3260771) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741530132) (lf 131951059927056) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16711868617) (lf 8855401037858544992332) (lf 16711868617) (lf 16711868617)) (node (lf 16980549861) (lf 1044943972181000204) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715631349909) (lf 927848735286345744) (lf 101715631349909) (lf 101715631349909)) (node (lf 136902151184537) (lf 9298023787849274884120) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101304989) (lf 1004400584444756004) (lf 15101304989) (lf 15101304989)) (node (lf 16846250171) (lf 765702101170208804) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 872488965) (lf 3522833) (lf 1044928579286925354) (lf 872488965)) (node (lf 10805813401) (lf 963877534318641198) (lf 10805813401) (lf 10805813401)) (node (lf 113812943986823) (lf 136351656640566) (lf 113812943986823) (lf 113812943986823)) (node (lf 15503777959) (lf 1099000918718709842) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3440961) (lf 1098999263142838340) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 1117004870861127756) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920488879339913230) (lf 7600977391653600460852) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577380161132323242088) (lf 8560235080896750436360) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10182836931263069331460) (lf 3506545) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12148056213) (lf 9150404794865009737744) (lf 12148056213) (lf 12148056213)) (node (lf 51133398278171) (lf 122606552866852) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577880279) (lf 6789140490831622602772) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361555) (lf 900827138058944536) (lf 10537361555) (lf 10537361555)) (node (lf 102816351084699) (lf 98966515908636) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 12819152934) (lf 1827031) (lf 1827031)) (node (lf 17249050869) (lf 8117396144929766834212) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1543577607) (lf 3359007) (lf 9002902918560800620594) (lf 1543577607)) (node (lf 1400995) (lf 1080971125033140276) (lf 1400995) (lf 1400995)) (node (lf 13490512009) (lf 131954281152576) (lf 13490512009) (lf 13490512009)) (node (lf 9150666052579048063176) (lf 81372987424776) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3154239495) (lf 3162443) (lf 120959835799626) (lf 3154239495)) (node (lf 12886327440) (lf 1117012567442522202) (lf 12886327440) (lf 12886327440)) (node (lf 16309248211) (lf 9150503894947532996662) (lf 16309248211) (lf 16309248211)) (node (lf 8255332403) (lf 990882084149297164) (lf 8255332403) (lf 8255332403))) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 6420169582758764707864) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407790235) (lf 9127321608) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775554793) (lf 97866467393556) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10478164982626875818004) (lf 878304192388087836) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 138551351525532) (lf 8264952078723155656732) (lf 138551351525532) (lf 138551351525532)) (node (lf 843811) (lf 122607492431922) (lf 843811) (lf 843811)) (node (lf 2105535) (lf 115459727441956) (lf 2105535) (lf 2105535)))) (node (node (node (lf 40133315338247) (lf 3162411) (lf 891813888537444408) (lf 40133315338247)) (node (lf 10847144912192639614982) (lf 1008913531397734458) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410416439435) (lf 136353133035596) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 7305676339897124077576) (lf 16846250187) (lf 16846250187))) (node (node (lf 10035172900632860393480) (lf 3539287) (lf 990907373990936658) (lf 10035172900632860393480)) (node (lf 6863008549520194945170) (lf 9150269686876188377104) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104422856248672326) (lf 7600977402648716738632) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13724936103172250681444) (lf 101159633616908) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1253401) (lf 112163272884259) (lf 1253401) (lf 1253401)) (node (lf 35737953542169) (lf 113259898847256) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718491165) (lf 1004392886789505044) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445854497302812360888) (lf 7748524305053594992660) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 221199) (lf 13087703092) (lf 221199) (lf 221199)) (node (lf 1581241) (lf 9298140883638609985564) (lf 1581241) (lf 1581241)) (node (lf 1990819) (lf 122608834625604) (lf 1990819) (lf 1990819)) (node (lf 8658034753) (lf 101166210285606) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 9002839863767970807850) (lf 1335429)) (node (lf 8191210140627507527822) (lf 16107724912) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953940561512599404548) (lf 117659824472116) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 1099000918181838922) (lf 7047274567) (lf 7047274567))) (node (node (lf 900803498022609030) (lf 3178809) (lf 13556596804) (lf 900803498022609030)) (node (lf 8633913991695749628042) (lf 1008916280780783688) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12249124504285601153036) (lf 9297996778346138517550) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194347) (lf 108860778528776) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013756563) (lf 3211625) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025331) (lf 7527055287578597376016) (lf 134702591025331) (lf 134702591025331)) (node (lf 2040033) (lf 9150593979034708475980) (lf 2040033) (lf 2040033)) (node (lf 9298276040563618513076) (lf 111057922768908) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12416393365) (lf 1080971122617221136) (lf 12416393365) (lf 12416393365)) (node (lf 1116994424628740248) (lf 8043699234030272217112) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16980353229) (lf 1004411579561197604) (lf 16980353229) (lf 16980353229)) (node (lf 68727732084845) (lf 8560054952304818077732) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1409392645) (lf 3293461) (lf 7748461271151486107698) (lf 1409392645)) (node (lf 10805780625) (lf 1116999921649516590) (lf 10805780625) (lf 10805780625)) (node (lf 8486430125394151096454) (lf 112162668904506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 765686706262343688) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1946296333) (lf 3547567) (lf 111063962566726) (lf 1946296333)) (node (lf 16040452267) (lf 981897981551394894) (lf 16040452267) (lf 16040452267)) (node (lf 999912930287337614) (lf 8855355988668131672116) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657395039200723048) (lf 765693303332175884) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10537312403) (lf 3277173) (lf 10537312403) (lf 10537312403)) (node (lf 9002839869819446395028) (lf 7379562399781945344016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 67626072629275) (lf 1826879) (lf 67626072629275) (lf 67626072629275)) (node (lf 16577650871) (lf 8117306064141126238228) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627475) (lf 963859940656201752) (lf 12550627475) (lf 12550627475)) (node (lf 12953542813) (lf 109961632350236) (lf 12953542813) (lf 12953542813)) (node (lf 1585320401457348640) (lf 122606687453222) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1056891) (lf 11006410788) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 134152364916786) (lf 4765048839)) (node (lf 6778429477) (lf 918841538581725238) (lf 6778429477) (lf 6778429477)) (node (lf 50033081294923) (lf 113263120072776) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621465800) (lf 9002677715489687502856) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9731956871) (lf 3359055) (lf 990902975944425546) (lf 9731956871)) (node (lf 131954281660560) (lf 1117015865977405536) (lf 131954281660560) (lf 131954281660560)) (node (lf 2007251) (lf 7527172407557188288576) (lf 2007251) (lf 2007251)) (node (lf 16443662547) (lf 891803990382395404) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691175955) (lf 3539325) (lf 3691175955) (lf 3691175955)) (node (lf 7010591510958326464662) (lf 7526974227183351070744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 122604674187272) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775456441) (lf 101165002326036) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361557) (lf 918841536836894748) (lf 10537361557) (lf 10537361557)) (node (lf 516155) (lf 9150404801462079504412) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 1004418177570586674) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 134151425392676) (lf 2023663) (lf 2023663)))) (node (node (node (lf 40133852274697) (lf 3457325) (lf 115461069619256) (lf 40133852274697)) (node (lf 819750800901554310) (lf 900827140743299136) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634004080183119200394) (lf 136353267253326) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194667) (lf 801715505026449416) (lf 7584194667) (lf 7584194667))) (node (node (lf 1224996691971768328) (lf 3244381) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8929061901273685835922) (lf 6862891436130552741904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16577650887) (lf 8855355999663247949896) (lf 16577650887) (lf 16577650887)) (node (lf 13724936101522781798452) (lf 945857082320945164) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 31338296188949) (lf 136352529055779) (lf 31338296188949) (lf 31338296188949)) (node (lf 11511056563710617616408) (lf 131951596797976) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15101305051) (lf 1004403881905946644) (lf 15101305051) (lf 15101305051)) (node (lf 8255332443) (lf 8117477200926966628372) (lf 8255332443) (lf 8255332443))) (node (node (lf 516111) (lf 12885426211) (lf 516111) (lf 516111)) (node (lf 2105537) (lf 98967723868206) (lf 2105537) (lf 2105537)) (node (lf 7852597349) (lf 1826884) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 990883183661187110) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 93465736675370) (lf 1335431)) (node (lf 4362346525) (lf 16913031292) (lf 4362346525) (lf 4362346525)) (node (lf 43435608825863) (lf 136351522422836) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040927463) (lf 14967079004) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 3391803) (lf 14764703812) (lf 2885787659)) (node (lf 7315169293) (lf 927853678659469347) (lf 7315169293) (lf 7315169293)) (node (lf 14765629642) (lf 9150503890549486485550) (lf 14765629642) (lf 14765629642)) (node (lf 16040943823) (lf 9002902895471056437256) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 3244397) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 7527082309176361648144) (lf 99517816152213) (lf 99517816152213)) (node (lf 2039961) (lf 9298276018015710412876) (lf 2039961) (lf 2039961)) (node (lf 8121147479) (lf 884748) (lf 8121147479) (lf 8121147479))) (node (node (lf 6789122479188201341064) (lf 10939990040) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11584834533905444192282) (lf 9298077831044803428376) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9298167940976811278492) (lf 122606553235492) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 114852675792889672658419804) (lf 7305712384087305895972) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 909824986230325298) (lf 4630683653)) (node (lf 15101075617) (lf 900827139937992756) (lf 15101075617) (lf 15101075617)) (node (lf 57729259987013) (lf 136351925076026) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004680) (lf 9126903816) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 81000833945388945089052676) (lf 3260741) (lf 127556637229126) (lf 81000833945388945089052676)) (node (lf 131403384971431) (lf 1135020368882270286) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 8855364995867386429492) (lf 1728595) (lf 1728595)) (node (lf 140753663541480) (lf 1044916484389896204) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 99516071190661) (lf 3408249) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 9298059812248247402512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357895706) (lf 1004392885984198664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440295481) (lf 747678909252026388) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14698373275) (lf 1008913529116033048) (lf 14698373275) (lf 14698373275)) (node (lf 16980074653) (lf 123155772080156) (lf 16980074653) (lf 16980074653)) (node (lf 17248821469) (lf 122606955561002) (lf 17248821469) (lf 17248821469)) (node (lf 1007727) (lf 1098968476817063972) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355786375) (lf 3260709) (lf 909828284765208632) (lf 13355786375)) (node (lf 125356406513826) (lf 1008913531129298998) (lf 125356406513826) (lf 125356406513826)) (node (lf 50033081278475) (lf 131954818023496) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742795) (lf 738665110243147784) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706443) (lf 3490127) (lf 14093746258) (lf 13892706443)) (node (lf 32439284424723) (lf 1135043458626453624) (lf 32439284424723) (lf 32439284424723)) (node (lf 2007261) (lf 7896125303430559924288) (lf 2007261) (lf 2007261)) (node (lf 16846315731) (lf 93463052107788) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268893331) (lf 3441023) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 9297861658262689251352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 122607492284428) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283577) (lf 909808493555908628) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14832378013) (lf 1008913529384468508) (lf 14832378013) (lf 14832378013)) (node (lf 1564859) (lf 8043681221830785957916) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 1004411580903374904) (lf 1876131) (lf 1876131)) (node (lf 9445859000902036996286) (lf 9003056033251550101540) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9740205143286557491204) (lf 3506479) (lf 134152767569976) (lf 9740205143286557491204)) (node (lf 8486322024707295297670) (lf 963877535526600768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688581) (lf 136353804124246) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930637) (lf 9002812823478508863496) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1204243) (lf 3375457) (lf 1204243) (lf 1204243)) (node (lf 64325255864371) (lf 9150287701274697891856) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798001593970114710) (lf 9298086864632337252424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549875) (lf 1098979471933243404) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330428900450345598984) (lf 13087408144) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101717107974297) (lf 8264925054926368129048) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853197) (lf 9932890132) (lf 14832853197) (lf 14832853197)) (node (lf 8255135803) (lf 134150351650836) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319055) (lf 13422362659) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 112161863598126) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 7248535620) (lf 7315693637) (lf 7315693637)) (node (lf 17249018097) (lf 127554489745446) (lf 17249018097) (lf 17249018097)))))) (node (node (node (node (node (lf 90119) (lf 9482761497348356702400) (lf 8560090984400371990570) (lf 90119)) (node (lf 1564827) (lf 13691805772) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 138550143057966) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1004418178912763974) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432581) (lf 3309875) (lf 1044936275868319800) (lf 84122371432581)) (node (lf 102816082649227) (lf 1116998271643877440) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551710733) (lf 138553095848026) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 828737105475076104) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 3514795) (lf 5570256915) (lf 5570256915)) (node (lf 64325255864357) (lf 112159850332176) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101255881) (lf 9298167929425630068808) (lf 15101255881) (lf 15101255881)) (node (lf 16712114405) (lf 127550328700940) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893321) (lf 878307490117713936) (lf 10268893321) (lf 10268893321)) (node (lf 106115288703129) (lf 7527136356769936703512) (lf 106115288703129) (lf 106115288703129)) (node (lf 139103053766813) (lf 1099000914557960212) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315739) (lf 91270471270436) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1597587) (lf 3408145) (lf 11409391658) (lf 1597587)) (node (lf 4362346513) (lf 900827139535339566) (lf 4362346513) (lf 4362346513)) (node (lf 98531217785703672605851654) (lf 112162400469046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 16375513183) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 3350935) (lf 115455969345604) (lf 13624270987)) (node (lf 61026049777679) (lf 1008918479804039244) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879339946054) (lf 9297996781644673400884) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8855513644349823500462) (lf 9127690248) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182836931263069331474) (lf 3441009) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 16443187381) (lf 8855247882485865283600) (lf 16443187381) (lf 16443187381)) (node (lf 1117015867253129368) (lf 9298276029010826690656) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16712130791) (lf 1099005860212703244) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959644171) (lf 878304192119652376) (lf 3959644171) (lf 3959644171)) (node (lf 16845856947) (lf 9298239960631389061144) (lf 16845856947) (lf 16845856947)) (node (lf 778319) (lf 122606687125542) (lf 778319) (lf 778319)) (node (lf 14020102025498824900700) (lf 828752495953510436) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 90169886703749) (lf 3473693) (lf 1098976173398458418) (lf 90169886703749)) (node (lf 417827) (lf 963877534721294388) (lf 417827) (lf 417827)) (node (lf 1477220814650114056) (lf 117660629778496) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 132506789388489) (lf 6567707497755597504520) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5301739535) (lf 3342663) (lf 990900776921169990) (lf 5301739535)) (node (lf 16174817455) (lf 1135024766928781398) (lf 16174817455) (lf 16174817455)) (node (lf 12470512451469747699730) (lf 9298167918430513791028) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986896979) (lf 90164517175308) (lf 7986896979) (lf 7986896979))) (node (node (lf 12147990677) (lf 3539321) (lf 12147990677) (lf 12147990677)) (node (lf 135802102669491) (lf 9150503874056812068880) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 122604673859592) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872496543863466164280) (lf 6789203541226405904404) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 51129237020685) (lf 878297595318222876) (lf 51129237020685) (lf 51129237020685)) (node (lf 105565599989916) (lf 9150368772665060474908) (lf 105565599989916) (lf 105565599989916)) (node (lf 876647) (lf 122606955888682) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 9002902910864219226148) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13356032135) (lf 3227943) (lf 1098979471933341752) (lf 13356032135)) (node (lf 56628540203047) (lf 918841538850160698) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509478091) (lf 119860458373196) (lf 129206509478091) (lf 129206509478091)) (node (lf 7181262891) (lf 9002749773083725561864) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187857) (lf 3424599) (lf 15570141288) (lf 1187857)) (node (lf 100617462112403) (lf 7084234350616960499728) (lf 100617462112403) (lf 100617462112403)) (node (lf 1761367) (lf 8265123235300205346880) (lf 1761367) (lf 1761367)) (node (lf 68727597867123) (lf 828760191729549324) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282159239) (lf 107214463729699) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558553) (lf 105563317338136) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057741) (lf 1826828) (lf 68725987057741) (lf 68725987057741)) (node (lf 141303956185273) (lf 81371108769812) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 270351) (lf 12080021539) (lf 270351) (lf 270351)) (node (lf 1441222253865320504) (lf 9150503880653881835548) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1990891) (lf 1004423675531460664) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 765703203366191142) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 101166478721066) (lf 1106053)) (node (lf 1826967) (lf 15033172003) (lf 1826967) (lf 1826967)) (node (lf 11953832472922519257092) (lf 109963242962996) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 14966931530) (lf 1892455) (lf 1892455))) (node (node (lf 7379382255801213173892) (lf 3424567) (lf 945864778902454340) (lf 7379382255801213173892)) (node (lf 1053944579064422562) (lf 927851487487967304) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59929625468941) (lf 136355548954736) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449960527) (lf 74774039003144) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013707411) (lf 3309923) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741415444) (lf 136349106503696) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14430052505) (lf 8265123241897275113548) (lf 14430052505) (lf 14430052505)) (node (lf 139104664461493) (lf 108858899480588) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10805780629) (lf 963877532305375248) (lf 10805780629) (lf 10805780629)) (node (lf 864792845495992472) (lf 7527172385566955733016) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 139103322218701) (lf 1004403882979688484) (lf 139103322218701) (lf 139103322218701)) (node (lf 16846119099) (lf 7305676355290286866468) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 9003056036550084984874) (lf 1409359877)) (node (lf 10805813393) (lf 981891932828155950) (lf 10805813393) (lf 10805813393)) (node (lf 127008023060679) (lf 138550679928886) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 134155384815724) (lf 1908841) (lf 1908841))) (node (node (lf 909820593553129611) (lf 3473729) (lf 127550597431364) (lf 909820593553129611)) (node (lf 91277957943849737030778894) (lf 1135019264605519907) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405532717255) (lf 7896125296833490157620) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242088) (lf 8560280116893024223240) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321931657363) (lf 3539313) (lf 86321931657363) (lf 86321931657363)) (node (lf 16443154597) (lf 7527109330774125920272) (lf 16443154597) (lf 16443154597)) (node (lf 67626072694859) (lf 122606687084582) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880247) (lf 738671707312914452) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361547) (lf 918823944382414872) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109995) (lf 100066027552796) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 14966636582) (lf 1827023) (lf 1827023)) (node (lf 17249050845) (lf 828752498637864996) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 2617319431) (lf 3408159) (lf 115460666966066) (lf 2617319431)) (node (lf 1466531) (lf 1135014320561684532) (lf 1466531) (lf 1466531)) (node (lf 15638012041) (lf 136352327729216) (lf 15638012041) (lf 15638012041)) (node (lf 1117024664621465828) (lf 8117233999950018412552) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5301723143) (lf 3260747) (lf 127556905664586) (lf 5301723143)) (node (lf 16107700398) (lf 1135026965952036954) (lf 16107700398) (lf 16107700398)) (node (lf 14698569875) (lf 8265006138411358617658) (lf 14698569875) (lf 14698569875)) (node (lf 7718199347) (lf 1044925280483049484) (lf 7718199347) (lf 7718199347))) (node (node (lf 1677910035) (lf 3391869) (lf 1677910035) (lf 1677910035)) (node (lf 100617327796375) (lf 6715317487938654404632) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 14966390792) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130805) (lf 8560090972305744085012) (lf 16712130805) (lf 16712130805))) (node (node (lf 10478164982626875817996) (lf 878307490923020316) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 138550948823196) (lf 8855247889082935050268) (lf 138550948823196) (lf 138550948823196)) (node (lf 942187) (lf 1004411580500721714) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 120957285662756) (lf 2056439) (lf 2056439)))) (node (node (node (lf 40133852209159) (lf 3244331) (lf 111063023042616) (lf 40133852209159)) (node (lf 88859811120685952352403462) (lf 1080971125435793466) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509461643) (lf 138552156323916) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 93467615510536) (lf 16846250155) (lf 16846250155))) (node (node (lf 1224988445433233416) (lf 3359067) (lf 1044956067077619804) (lf 1224988445433233416)) (node (lf 8929061901273753084066) (lf 85771570872336) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104422856248672278) (lf 7896125307828606435400) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 112434676557187077582389300) (lf 891813885987192844) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13745439023113) (lf 113262784528419) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524816023605) (lf 117657945423896) (lf 66524816023605) (lf 66524816023605)) (node (lf 12839492374438441861196) (lf 1004393986301149204) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2056315) (lf 8560181044298291658772) (lf 2056315) (lf 2056315))) (node (node (lf 516123) (lf 12215148598) (lf 516123) (lf 516123)) (node (lf 12953526433) (lf 9150593952646429409308) (lf 12953526433) (lf 12953526433)) (node (lf 8929278100447367282850) (lf 111055641018431) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969249) (lf 828753598149492774) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 891806189405896746) (lf 1597573)) (node (lf 1318945) (lf 16644333688) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 119858847760436) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 14093639762) (lf 7047274535) (lf 7047274535))) (node (node (lf 900803498022609028) (lf 3211577) (lf 990902974870536260) (lf 900803498022609028)) (node (lf 2885984269) (lf 1080973874818842696) (lf 2885984269) (lf 2885984269)) (node (lf 14765629642) (lf 7527136368864564609070) (lf 14765629642) (lf 14765629642)) (node (lf 16175194343) (lf 7748524298456525225992) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 3260777) (lf 14161240211) (lf 14161240211)) (node (lf 12148170917) (lf 6715425569931664982032) (lf 12148170917) (lf 12148170917)) (node (lf 1843353) (lf 9298167931624653324364) (lf 1843353) (lf 1843353)) (node (lf 2023543) (lf 14093533196) (lf 2023543) (lf 2023543))) (node (node (lf 10805780617) (lf 1116999919636250640) (lf 10805780617) (lf 10805780617)) (node (lf 1116998273120780440) (lf 8265060162915189489688) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14832738461) (lf 14966620196) (lf 14832738461) (lf 14832738461)) (node (lf 70926889558125) (lf 9002776810074652622884) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2483134469) (lf 3326229) (lf 8117396152626348228658) (lf 2483134469)) (node (lf 12953329817) (lf 1135014320159031342) (lf 12953329817) (lf 12953329817)) (node (lf 8486466154191170060422) (lf 119859250413626) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 828737101985054728) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42333143965709) (lf 3178821) (lf 8117477228414757322822) (lf 42333143965709)) (node (lf 11745419407) (lf 1008919579315667022) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998050958) (lf 9298077846437966217268) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200706664) (lf 801722100888010764) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 12147925139) (lf 3309941) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 8265006115321614434320) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 14966161471) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9150697582724241866934) (lf 8560027921910960783380) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698111123) (lf 963877532842246168) (lf 14698111123) (lf 14698111123)) (node (lf 16980123835) (lf 112160655638556) (lf 16980123835) (lf 16980123835)) (node (lf 12987084341976450695200) (lf 1099000915765919782) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 990882084149559332) (lf 1056887) (lf 1056887)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 1044932977333436466) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 927848737836482614) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 58829174317131) (lf 117661166649416) (lf 58829174317131) (lf 58829174317131)) (node (lf 1117024664621449416) (lf 6272631650169745866760) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11745239183) (lf 3408207) (lf 1044946171472969802) (lf 11745239183)) (node (lf 16107700368) (lf 1135030264486920288) (lf 16107700368) (lf 16107700368)) (node (lf 1728661) (lf 8265042170506912530496) (lf 1728661) (lf 1728661)) (node (lf 16443662515) (lf 11140382732) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838659603) (lf 3359103) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651925158) (lf 8043483061248158040088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 1099000913752653832) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130745) (lf 7748461254658811691028) (lf 16712130745) (lf 16712130745))) (node (node (lf 121506572230805) (lf 927848736091652124) (lf 121506572230805) (lf 121506572230805)) (node (lf 516151) (lf 7379562406379015110684) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 122607492759602) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 990882085223497764) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9739988966106397196292) (lf 3359023) (lf 120958627840056) (lf 9739988966106397196292)) (node (lf 1035927981531652258) (lf 918839888039215168) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058123378647646346) (lf 138552290541646) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68726792478797) (lf 7305712368694143107080) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956873) (lf 3277149) (lf 9731956873) (lf 9731956873)) (node (lf 1482805) (lf 7600761199080276983824) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 9150503904843137646664) (lf 14430036119) (lf 14430036119)) (node (lf 13724936103172250566708) (lf 990893079265738764) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 31337759285257) (lf 138551552344099) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511308765289750364184) (lf 136349643374616) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 123709890977997) (lf 122605479165972) (lf 123709890977997) (lf 123709890977997)) (node (lf 8255332411) (lf 909808495837659156) (lf 8255332411) (lf 8255332411))) (node (node (lf 86441664369572614215221262) (lf 12886237248) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12953526433) (lf 100067235512366) (lf 12953526433) (lf 12953526433)) (node (lf 7047258181) (lf 122609640030276) (lf 7047258181) (lf 7047258181)) (node (lf 17249050865) (lf 91266713419814) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1597575) (lf 3326217) (lf 108863060230186) (lf 1597575)) (node (lf 6509830173) (lf 878300895061114926) (lf 6509830173) (lf 6509830173)) (node (lf 56630687899719) (lf 138550545711156) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577798375) (lf 15571083368) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033271307) (lf 3440955) (lf 15570108484) (lf 5033271307)) (node (lf 164933992267812) (lf 927853686511222860) (lf 164933992267812) (lf 164933992267812)) (node (lf 14765629642) (lf 9298077843139431333934) (lf 14765629642) (lf 14765629642)) (node (lf 16040943791) (lf 111059801817096) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944596496403) (lf 3309933) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322573477) (lf 7600869285471334072336) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711950537) (lf 8265123247394833252438) (lf 16711950537) (lf 16711950537)) (node (lf 8121147447) (lf 16375513100) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 13087473688) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 8265123213309972791320) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 1099000915631702052) (lf 1826911) (lf 1826911)) (node (lf 14020102025499227619436) (lf 97867541135396) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 4630814725) (lf 3473689) (lf 11945934898) (lf 4630814725)) (node (lf 8265006124671490523280) (lf 918841538447507508) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 40136939708425) (lf 138550948364346) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803303) (lf 990866690986311688) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1171471) (lf 3293509) (lf 13288439878) (lf 1171471)) (node (lf 131403384971407) (lf 981902379597906006) (lf 131403384971407) (lf 131403384971407)) (node (lf 63228026216531) (lf 9298086853637220974644) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 747687700647411724) (lf 1990771) (lf 1990771))) (node (node (lf 10268876933) (lf 3424633) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407855638) (lf 7600977371862391160848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825607806998102042) (lf 1004393985495842824) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 70926621122665) (lf 6567806583544469602324) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 8043618171440365453450) (lf 1080971123154092056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953493661) (lf 131951865233436) (lf 12953493661) (lf 12953493661)) (node (lf 15101304993) (lf 1004411579963850794) (lf 15101304993) (lf 15101304993)) (node (lf 974959) (lf 108862657576996) (lf 974959) (lf 974959)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 12348588088) (lf 11208351879)) (node (lf 125355399856260) (lf 1080971125167358006) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 136352864600136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742763) (lf 7305649318299359805448) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222791) (lf 3539279) (lf 134154512400466) (lf 11745222791)) (node (lf 92487031301390908245950482) (lf 5756068777307456864272) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810581) (lf 8265060184905422045248) (lf 1810581) (lf 1810581)) (node (lf 16846315699) (lf 891806189405683724) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893319) (lf 3506559) (lf 10268893319) (lf 10268893319)) (node (lf 1515577) (lf 95667712540696) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 122607894986764) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712114409) (lf 9932668948) (lf 16712114409) (lf 16712114409))) (node (node (lf 14832345237) (lf 1080971123422527516) (lf 14832345237) (lf 14832345237)) (node (lf 1564855) (lf 8265042150715703230492) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 1004413779926663224) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 1098968476817391652) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740205143287027277830) (lf 3162419) (lf 945857084065988664) (lf 9740205143287027277830)) (node (lf 1400875) (lf 981891934036115520) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 138552827412566) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389533805) (lf 828737102790721544) (lf 8389533805) (lf 8389533805))) (node (node (lf 1543675923) (lf 3408225) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 98965710602256) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843415) (lf 8043744296414825070664) (lf 1843415) (lf 1843415)) (node (lf 139104664576181) (lf 108856349327372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84122774184073) (lf 878297594512916496) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614297269) (lf 7527082313574408159256) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980353243) (lf 14966489108) (lf 16980353243) (lf 16980353243)) (node (lf 16980599027) (lf 990873289130475540) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564833) (lf 13423108168) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 113261375242286) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 14966161476) (lf 7315693605) (lf 7315693605)) (node (lf 17249018049) (lf 11140956198) (lf 17249018049) (lf 17249018049)))))))
set_option maxRecDepth 524288 in
private def p33302 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5221cc403087110d620184348863100c2184433880610ca23ac40508e911de2028476a46b1a6488145578b56155a2a9c5ab0aa515462d585508aab16ac2aa50f9880a43e22e0c5a90b81485e2019216a39b09348e642618c1609828b2c24f22c945361ef914c9267092c4995233808247740a5523182060b7c8d3d1a7025548be0bd922d920220f64a0883c84f318b413c484f909e07da915c03d082548a608291eaa44f178438a487f90fe252449886f291d7241c475488f9282223a912c6f32447104c910c8bf126d487e08191eaa43b0acc0528290a43720d449b52198c56188c3b642c18fba0b0410a521780ce18b421c40df81be036c014441387f6104a90ac0170bb6097a909c5e3003e4602908c5a10fe616da907cc4116d20d9c612520d8492010c8ed920b8baa097a904c2490c464484007827aa40f0874902c1a10399480e0dd80d30429480610f8909039a212e45a884aa2db08ac8b651ff846a06722ddc5a10b7547f63118652a3f71a5c34a85eea3f30f7c0b08354a3ef240449fc941127d47d68fa8b6706d22d8a8fac37306d6308a8f9c99f06e627ea8f8c6230c9d47be158828ea3db1f1c3e787b2a3d70fec01e8129236e104a8f1d1e316ed459e3fb916723b217ba8b6c5a10fe616dc8b690fea3d3101433885eea3cf07e4101819ca3cb010c02d808ca3c7313c1b38c2ca3c30804107819ca3bf005c00f808ca3bb006c04651db80b609ea8ecc62b0c4e1f7216fc24705bd475e116819ca2cf1fdc8b351d58c2a014431e91d380fa474648c881d91f620728e7c0410326024a364c35b02c2059c04946198496188c13b433b8c321b2419d85d304da205c48851cd8ce202b414951cb8fc21bac3d051c98bee18f28e3c65f0cce4262789c6a30d3e17ba780cf011e263c1423f8f229e273c04789847d1e11471622185f708253c4e2418f019e2a3c4c2448f00a38701140a551c1890a120485551bf807210562fe8414917f23ec45f51bd8c161c5241ac8fb106946ee35d86b90fb946e61fd848b038e451c8b191b7918220de4538836a36b177c2f08790a367175c2ec8790a20b18b488244b78b52036425b51b1900a17028d7c68d07b2031415551ad8fc61dc433e85610f461acc8d5c94f12a224921f5c7e507a608ac1f551a98d1a19fc35945b98fce0fa2199c5a10fde16e2130c249066609828d3d19d105d46963c087f50fb9468e20185af0b5a10e28d0c7550ece1f728cfc2c3014e038c23a519d929221fa8cdc67f0d02345a130c04504c1466611a919781b203ea8cad1950c0617fc85951959f7617ec7de5193a322428430090eaa32317ec2fe90a2a31f0464268433f87ae0cfa03cc033082201e48c6c81b117143ce1e990f2a31700cc208518988060184071843884f3092c03382b904f145d620185af22ea36ba8c3c8a910ef256443b518583fe084407d518391fe21164a888448f031e043bf85eea303092c13c5105849644128bcd17f214245e484a517fa2fe120423f8f1ca2ff43442468f10804719b423a847100461e1c2f7517d83da03c28bdc1a30a7945e6243847f1e0545de34686b4a26f16bc0719136a2eb019c21c51739d163a9c2468e3ca2e345c4850848b1e3945c6244848f1e0545be78c90e3091a42728b6c8b1120b241c482516b8efa06ac1cf516987ba1e348b3c6950fb94596370811905e1458e1818103025545862fc8256a2bf01ec8aec85b1037252c40d515b8f0a1f728acc7f70f65455e3c187b2881b0fec20651558f361bd28a9c3fb082945461d48214a29f22ec48ec939123917762ee85d70521204640889350de9453639a816906b1452e2ee85d9062e0e8c17948cd919a252445b5149831605fc10a51478c0200f420a5145820a04aa8a1c21f03ee16dc426895911f9450620086c3020a1322419c85d0eb32484419474d8e9a1d643ee513f82a61c740be8749227b21044838944a277113c04a40978c12097204ac097001e025289cc7530eca1f7240ac405102924ce311834900c609ea40ac671015a11d2407c5f51036207440788151266246437985c90c790436086810b0429449643f89491261218e8928862a26f1a9425b51358b5e1a9425d513382c20df40ce486b8b5e12da40bc81710d5231643488fb118944c63e186b512ae2564491512f92922332461c60b04c5202e40588c2a24b2524489486d929221b288dd125223544b61f68398a257058c10a5125806600bc8928f5e84b7092412d48e39022238a894c615084d449e31e8915901e2452892c2490056096e196825a910b2044442512384920ca412d51218c12097a432c94b10c9447e30490aea23b092412d511b806200b476548d1902a234288cc7e90e89097e124825ea22f2524431486f927221ba131c24904c5445630b863ca2271824783511181ea443e4818829925620a2886c16702ca00a20aec15f02ba00a2885c7830366154a884c0c501e5441e34180b909294416033827aa20716ac23284b683eb07d40f6877307421e8c880c89b12b2253287fc3d307d543f605282b3052943ee87d836f06c230b287dcc4f06ca308a87cc1af036611da87bd0f720e6123482e50f7890e120483250f58bea1d043764eb386da0dbc4e0440f87f6103a718d0f51c6200b40188eb29c6343d472280371c6143d60178035007638ca879c22b07d1) (ReplayFast.packedGroup 6 0x4c0606884aca5ff15ac91c52998f1e155a91cc21f016a48e494c890303da20a407852fd88324bee391815b09e14be60b08358a52f1a2c94b52f7818e12b422086b4a5eb43fc95480f0a5e74acc94386b2a5e319f43f1856d03461dc422a87a3258a14f2977c845109d25563d1884b90962552770c29d1dc14bb60d5877d07414aae95582aaa4bf073c92f80f0a5d706ac29e52e98b2e1282973c16106b54b962328496a5c7016c8c052e185220ec296fc7e50ace1a0c92c524184521f942b585b711fe240c422882924814a0e4009282a5bb1a6c35e52db8c46460296cc19b01294b5e3f390fea5ab16342e052d383661552968c68b09554b3e3168436a59b19fc35852cb840a03ea964c1a30aca4b1e3b8853ca58b229c4a95299843e4a62961c22d02760782960c469015d4afe2329136a4ef49dc35952b18fc64ac491c52bd8ee64584346828124df248c43b889b24de0aaa0fac7730f4607d44a6887705554aee11d92b98b12170295bc465233f06f43c785548d6f467c4a946b18d6e1ee435852b5843e16da959c21d255d4ac647f8903126a24a495652af8fe243fa956c7a30f7a1aca955c7bd07414aa641588b0a54f08ac952c7f3254743fc950c8b124eb24142dd45938b2649d294fc7f321fd4a760218262a5371c343d95299a472460c0e75297818e12aa94ac82901e54a4e3f7868b24ee1ad2948c6070ca54a3e0d081cea51b06843f7928b839e4a268c185b6a50f22cc497528584761702941c23b2503162c2e0527f8086493293ec845107549ee07a92799052240c2dd5277a4ce16ea93ac2330b8149ce42088b0a4e3115420c90b488931064224526f83da0e82936d247012149ae05f80f2a4d316dc933c9051259499646a8824a4c720dc42b52618c42194a92fc829108d497647188bc8a771dc429d525ba3561e8a92cc5b724af1e8c92ac93511fd494e88780f2a4a30fa445889052421493e45f8854a49b1824131524b921a23f2924c81311f9444611480b9222216da923c05700b20852921c1b3248603ec0f080d301aa051409a8028a48b003442a52438366021404481e1093204d42358028a48302d48bed17d039d48fe8889238a47b07dc488520381e21acc416c82d125d47d634c84b8a3e7006404651ef8c0248928f1c9210ba5475634c86bca38b1dc449551c1818e03ca8dfc043223946e63f291b18ad616da8d4c1532285467e48285b6a31724a4359517b874222964528908a2eb046437082f2a2cf092c8b342c187c20b028a1c5a122851b261ef86c88677090c19d516f8882475203cc3fb00f1458e202919ea2c31f8c8d451558bf64552894d17122dd25862d5920292bf121c8e0495d891a46fa4adc033238925668f98a1892a3092c8f7494fa3ea478a4a5c5a9236116e61e985b8882b0fec20a49498b5a45d24a0c3fb231524e601e91b89257168c8bd490787fa44a247dc24122c1008e202802291e700f48b142ab87b20aaa142c245050922d6113910888530ff4214434187ae0d02136c24304d909ae121826a84df090c13742ad87b20ab2230c3ff08c10cf61eb833c855f0f6415742a987b20aa212bc24104ad0b8e12382e285c3091c17043e987a60fa21f3c3d307cd0f961e983e488230fec20844c78802131a213c3fd084d130e20084c2898b100426245398b4614e229ec5a30a7912ae2d384aa8a6f168c29b4851916a2142459c8b51165229645a88a4905b22d441641f7920e07da424c9071091237648388dc914f241c479482b920e20aa420c9071081218645388609047229c411481f914e207a444c8a71111003647d800c91f323ec47c482191f62082494c92b1251236e49588da90f724ac43d4875925621d2446c9411119239e4a088e691972504465493592a2253a478c95111e1234e4a888d2913b254444e488b92a2222a439c95110e524364ac890c9027256440948ef92b223ba472c95911c923564ac88d49137256444d4921924224d247bc92111ed2266490889891eb24e447a48979296225a485c949121520264a4880891c3252447047c392c21f0a4abc95b0f8524464af87c2921f25743e1490d92ae1f0a2e9c90d0ba5242e48585d290af24442e94855921e174a0fbc85503ed214e42981f690a3215c0fb484d90a207da409c84d03ed0036409800c901b203400648099012003291dc4a108ed0e761ea839c873f0f541cf43a187aa0e8229fc5a30a7d14ee2d1853a89db169427644ef8b4a13ba278c5a509e112a62d384a8894f169c25344ad8b4e12b222fc3ff08bd118e1ff84628993100426445b78b4216da2d9c5a10b6516d62d085b4a43b093490e5211845648428edc24b23b547a612691e8a47308a419952378fe643ca8c7c6e1231d451e1fd9146a2d70f548b540978492025a885c5872215448e022912285870f84161425d8492097225dc5af09750a36126828c85230934148428f849a0a3a2a7c5ab0a9d11e6202847888e710142394471880a11c225ac5af096912ce2d784b2897316bc25c435787be0d5a1adc3df06b50d761ef835c87630f741d8427b849609ea13bc24b04ed09f6125827c8527093414950fd849a43f2176c24f05d90bc612782f089a3101c2684275849609d221bc403086d13f62d684fc86ab0f7c1aa435987be0d6217ac24f05e90bbe12782ee85e7093c1794295849a)) (q (ReplayFast.packedGroup 6 0x123420854838e6a4f3aa40c605007e095aa3fc9470e8951f610e9352a8f7042436784c8a8f32b9c48849479166251a444c2e11112215aa3bc22307d151d63f683e8a8e7113c0c98094a8e3205c460546d82ee51b2a37d11704d551b622191eaa8d722fc8a94077809e05dc03b54698e821bcaa09c52b08c536b63ed87cd1b5a504aa33c07b28cb474431d54638c2a18eaa30c257261e1042a2fd18d082551761838256a8b700cc209918d00f5516645b8412a39300cc46088b9103e245403e836b2391515e007825ea8ab0f841ed82cca8a7054c9e3913da27a05eaa07d40f1811509e01f942704ad5146028807ca89f1d0460e544d8bce1c52a16c16d2859509e42d8915284d512e33b890aa89300fc9a6d34d04ad511e028817700f951161ee83e1288719c40568294a2ab50648aa54418cbe242a6d6d43b1b5950fe5cd932da65a333293ad27511254cb61b3836b19c523ee2fc932d11f550f6301830104ad2b9e2d380d103ed2b96572836915cd50ee1ef83e10c3150e6279943780ba10daa09c3e107b6504a08cc3dd07be046437082f4a86b182c12f5433851e0a342eb801104bd50c6094921b0de550be36b82eea85b1ce41c9542b88821854a14c051085120ce01d81291066095aa13c43d0c2a4722a12c4f30896508e3108436a8431b3c08484c6a83f506c12b541d92421bcaa0dc6f32833248442e541785de0bb42ec801304c5505636286f2a8271af41675411a21e4f72a07cb6106ce3032a06c51d071d230e02188c2a8170f7c1f0805b04e9502634686b2a66f0f543b9890ca5eb089c97a46df8dbe4cdaa03c7730f4550167aa907d06163eaaa01c0b70436073aa00c80125091bf637e870d1e254ffe38e8742a673034499c53fd91c6174a9fdc79d12a624142d953f98d6e1e729c9c0a70935236e11480c7272616ea3dcc0c711d2239446d88fd095a1ee49ee53f78062180c183915d80fa457412b53f5809e00cc03e918d081d4fce38e81530fd608940bd8839108223944a284f10e924fc620b93ef8c5e11429f6c1bd0f1e154a92ac7e524a94fae06980d5005106b60d781ad27d3021c0418028a5534aa41f453e783424f963b9839ea7c708f44a553e18e660d729efc7e50aba16da866c55b08aa43329a8c22926a14f7611485baa7b70a0499253d98ad6073a9ebc1530e3a13ba9ead10d00520b9c1ac53d3843e068c2af928aa753087c9d453c586d64f128cdc36b02a21c7c1a04d13a33634943418d12a7a319fc3d353cf82d213f29e6c55d16b94f2e3b89258a79308940be53c78e3a1d129e2c15127814f0e780895f212e123486a4113822e044c10a4bed8ace15a42ad8bec974f1a045d353c18fd648b6112922c99a71dcc3b88cd2a77f0e1c0ce53bd84461f9c1b683e8a7771f9c3b88561263d4ee61ee81b104294e3e2bd85c0a627165c989938f00514d9e148869d26cd4ede35280e309714ed691086eca58306bc06e92c0a7670a049765331863a4cc29d8c89d11554dce9b98410a75f461c155529f84564a7a9d6c89b07414bae3be92eaa7570d8459653a983421df42af933f87424dec0e7518b8ada19f43f1821f2372462c92c4657921a4cfa32ac6550baa195a8bec21b105621248be53a5816e4e929d3c0c7274b086c9d1d1b92743443c078485390a603c293cc22924f203ca924c5a102a649242dd539f809e09b29cec07502f94e6e3378292a733048c10c81cc97df1dc43d14be797ce2fbc2b68d1497cf15ac2b38be6a72f0104047539582ca0d529c9c4ab2723236c481538f835a04d40f052558b6e49543d0538d89a213920fac28103e949663f29258a717101c2028550a35f0a048d753898b2e080c961538788d606ec2aa53858036052a9c0c465270149f693e81c8a62f1f8c10d867f016a480a46cd31711b1237e42888dea70706dc10a53818f8a1f249bfc555040a21aa9bec84b039d4dee42488a292ab06843b98955039d4ac633f92b0a317240c3de918aa58b1dc449592c50f454de616c8358a6ef082c1ad5375904623029b9c63d26e3245445c536f8aba4842991c23326454db6020924700514dae923808ca6d320f445683e8a6cf19c443553658c5210da9b1c845039d4ae611e880525714cbe115932ea6c308ec940c7f925014d7e305825ca6bb447412e80110bb94a8e11492a2a6b7443c994535991e223fa96ac23310024b529abc8a70a794d56119859126454d4e87f81cf109222c29a8c0c701e14d3e2ca84a0a69b4c3c209534b88a644da9a4c8e511fa16ea9a3c6090ca54d160d681af00514d0e10a834f0585214e4148852a68323c446b533f92461aca999c7ef045216ec34680c511fa240c43b8829125246bc99980f0a65f1fcc997533d8e5a1f7299dc45526731a4c25553378db61f7299ac69305554cce14d86b2a6630114131532fa5420faa996c63d122a216a995c66f05294ca606280f0a64f1f942db532583421dcc1d0532390021702895c5ad22554c863f3931fa1fe1e8c98ec93511554c6e09c812f00514c6614083a0a62f239c27845938ff2164a98ac07501e548b62dd922d02f94c4e0a281e0a61b02d498652f38fe24bca2c7c7f90b1e4a12988c1ed25e94c3e43088c0a4f701d493d530d818a0a0407891af261721dc412530984160672983c77d08aa14f2982c3e924e605f2981d10d06b5) (ReplayFast.packedGroup 6 0x185c2e1860f0b5a16bc90b843108be368c69f843b020605dc8f586649b87185c30a85c30c1e04746b788cd1b7a05b40c98dbf0062095c42f881d1c0a16b42d78431234610ec024807c9b7f16b42d78d49242e34fa6dec4e10c5e04746b788cd0c2e18546d285c30b921f2c2d485ad0fae36dc3b687410a4e10ec332803f244936962d685af1bba485c6d24d5b8b5a16bc6ad4db584d636ae88b8818919b16b42d788cc9b4f13846bf48c7903e231a6d0c04f22b936761a182ee8d83054c36186c109dd362e32e890a9b0b08a491f4d71848a17cca204d6f84b635fa678c36d11134da40bd46ed8646447232cc1090d9e2222194c04504bd041e32c8107298235c414d83288cb30ca467881070cb2530414d8d8a8cb3041c19484df1c3e17cca608659053637146de83fb09ae370c4ae88bd124235bc36186ec9adf53041308dc89a6f36fc90b8da08ddb1e6c3764d0389c236da32cce1f09c2530414d8dc90e82448c6dd43299c3e0ca42fb8dfe8653387c0838d8519e2367426b8e2b2982371c6818d370b5616bc19484710cb2175c6ff803928b21004122890b0d9e4cc46eb4329865200e46ff432988f6387c0838cf11a060ca42088dfe865322f44908d851b3a135c7158d6f065209847178d898d861bca194c4e11c5e36cc3a083291bd135be6c28d9d05ee36ca6a1c4df094134de2d685af0c2e18546da4d2d8042052a681c43b296e382c21e8dfe99e3041ca60829d052e371a5cac10f029523de2218940820f041c26f8d7e91bf185c027826a91a3110c8e4425b808a096a467c443087a381422f8d4e919b185c30a8d89242e36523ccc22b0fe6494236ac3ed05ad173e02182d7077e4472083c1071afd0ffe2d685af0c2e18546b792171af1041e70e86d51c3e1f4c3e584d707fe0fec2fb80390916041c2e78e111c2a1b0c8a988b70cc2242c3d9849f1c261e6c55746618b5a16bc30b86151b56485c70145cf9c3e17dc2e7848b0072121446691528b9f135c70c410789ae041c708865d1c55171e46f84aa820f041c707445f8b5a16bca5741078daa197471785cf0daa38741ff848b0072387c2fb9153116e238429584c90986055c07e8009225e027c22f8d810cce22e448a88bd11ee248446088230cb2171c0838799119e1bcc18388d1172a350c6a08661074600441494b958bee110c31e48d19c3e1f2c3eb85ab032a146c3b68d450886340a467c5f722a6230440f8741119e05b40ca8d45088601f2467c7410e7216a42d68527093216a42d58d0f27e62e523ccc09f0b5216ac0358041032619843a084991a1e4f045ca46618dda1bcc3cc82f70296070405e85710ae7031c93c41078b9e1b5470e83ff091600e470f85f722a622dc470852b0992041c261815701fa44bc04f845f1b02197445e88f712422304411859f0cc201040c985730dda1bcc3cc82f70296070405e8571018e08a42dd88fd1a6e204a2b9c1930e8215cc6cb46618daa38741ff848b1c3e14ac32e85ab0cc23554221849f19e1198636a8e1d07fe122c01c8e1f0bee454c45b88e11172245445e88f70b8e10ec31e865d1c3e1d0433081951bd1198670f873f0e821cec2e7852b099203f46c085731a5a19822b9c5ab119e470c0e085730dd6127c65848cf863a0ca46e543ff89ae387c6f88e011bee17d4361866524ce14ac1ff8485119e2344471885500161322332c5ad0b5e185c30a8da7242e37b2330c6610b3e199448888eb0a56130c264815709e2534e20b8450a4cf19746ff4e0980b6024a6dacdb5242e382a6dbc5ad0b5e36dc90b8e0c9b67011488e4d838b5a16bc30b86151b66485c7044d7ba4ce1aca36ac4e11b0635ec36a8d849b0314aca3d46d58b5a16aca698d810daa1344009829d286a35b2a69c65d07fe121489788b712ba35da190c6d7021e0c8417951dd80264772a68c743127e243a213c0550c36109a90dc6c324364512a67d1f70e9153360298808a997239c42654c982a608943f2922f0b6d531e2eb8292a98b01748d154c3809e2022408c811117912062409152a90f521c46054c18b5616bca5fc0ad0ce211e2274c6d705e5128e27584e9094a128c91e54bd8196033c40454bb87460f22a5cc5ad0b56463aa5bc5ad0b5616bc21884330bbe006423c54b587460f1aa59c48b22a5486e90d86f497430c9c3d94b5796ae52cc5cf856b174152ce2af856517454cd60689334a9631c443d954af889a528a9d7c3ed06460f42879c7f321e6034434993aea95b499c35a531da63a1e82a55c921122d52a62d685ab01fa04140818d691aba1b8426854a7821e470a8c7c407231d5296191825ca7eb0c2c12b4d638b5a16bca2893f51ab7358c90b8d5aa947017421954a18fca1e9a988c56d016e086c3f1931126a5504e38e81530fda0dcc1f488ad107a239c49f817d279b13c42208748a63f1f9c3b8931ea59f019c9674b5796ae4f345ac515b8fee456a9b8d3710c754b2e0fc92ca9ce701541354e5985624602242c09f090a504a723c2971ce53916723830106063912723ce4706163962a4fc5cf099152763108434a9370bcca4cc5e70525525e1d191cca92b1f5435e54938f06153a0ccc67108ed06260cc8189042952461d182f2a91f18542208051084d52361a1827a90af185c9cf4817902e215aa45c615088218f2a44c8651019521e41b8128a90b))) (q (q (ReplayFast.packedGroup 6 0x4e0a6a2c5610ee22fbc9dd895303c64d5a69fc22f232d34de0d18d2e9a67087c0e64d2f843e073a681c21d251d23b63f593c688af0ff4405890b08ae523a449ce15298237222e6c6c505bd14b63f5822526924f5a242c30b060636320b9c43d2455049636b8714814337d46d384850142224c19e843d0bee013401e81050826230445c883710c22454466863d02e60492242c0a106be224c19e843d0bee01346b78315007a041420988c1117220dc40f8915288e18f469c84dd0a5a071c092c12506e204aa0b9c4dd1ab2071c6cd41078c160cbc12e40a18142041c6af829d1bd1041e050803f067a10f42fb8daf0ec613846bf84131182218412b82f705fe041c0b9829d1aaa0bdc0cd912c82e717346ae4107814200fc2fb833d087a13846bf84131182218412b82f71172245440f88b7101605ca050c33d087a17dc0838d591abe35bc050832b007a34e420988b7118222e4405881f122a05ca083c893067a23b46c78107062a3512083c43d009a17dc3178107006a104c45c89150c7a18ec3f488c1103e22dc470912f10160414372806b00a2523c214945b0d164f1c06384dd128a14b446e8485095523b64a48d9682e7013431e863b0fd2047437285a9040208240289451085205cc9e3894509ba24140f085bb177a048c60c4893867a10f42fb84d50dca36bc026862f1ad2041c01a8413116e230445c880b103e218448a88ed1bca1d8c31e863b0fd2224c6cc80a11aa20144a28842927ae4f1c65dc8e51275224e3178107006a224a4a4c60b06560972476c62f020e00d419e843d0bee104c4608861103e00d4a238d51119a0c546cc48cd860a095a449c25705ee0bfc2e68dd4901f1fac9e94665864e44b2330c3a3079d1216295949f090917361a185cb87da0e42296cde71aa60ffe0179446867b16b42d78daf242e381218ac32f118505c6021825e81430cac461404d8c1e185c30a8171009a36fca62833d1ade35fc466831501420c0468143158c1e185c30a804d1b7e531419e8d7f07fe369418a8d0287ff53146d8433d8c2e18540268dbf02e20bdc3078da907fe233494e88c30bb236dc18483031b4a0cf405043ff85fe0c140508d3f1b490cf66d4817586860bc400d948c809b185430b862f009a041c6ad404d8c2a185c0268db7067a05c417b860f06160c0c46680a102ea003c88e4175a34652346d440a18b5a16bc0ba404d8c2a185c3328443006634bc30985c30b92172c2e685ad0b3e16bc27083ff09ba13542098d83101e22dc08288e1098e1324295852d0cc25304026817302de13c44768851009620240508d36809b185c30a84d5101e13746c185c909c20ffc0828665088600cc2e18413116e2384264852d098e230440f88371a5e184c2cf8125010201f410d804d0096532c278433d8c2a185c6d283151b6e369c30a86171b4a0c546db8665088600cc2e185c902ee137426a84131b06203c45b88c1020a238441b881f099204942b181c71ac50c560b88307061236f20b8c6651b8e00f430a861702e20d7c69786130b8617242e585cd0c1e16b42cf85af067a36dc4678413116e230447088371292485c8d1845f009236fc4498da329720c5440781050992131c8f5812b1012068c0a984f102e632ec06594ca9293371c01e85c302e2185430b833d1b6e233c20988b7233a0d7c30985c90c1e36a44a491db1b7e224c6e786d7062a0bc400d827a912700f420988b711c2467408191eb05be05bc1a0889309aa23ac40784f1098d252619b83431b9e1cfe08182de867b371c01e86150c2e05c430785ad0b5e3714466833d0876110c2188dbf1b52066c0218e08867b371c01e8dc5119a185430b81710c2618442e185c90c1e489439f833d129236a219ec03d082622f449086f5244a0d7c69785ad0b3e16bc90b8d33121e223c6ee8dcf067a0c4c1a18c089bbb00f420988b7233a040c16f919b23d534ce2d587710646305a697c5ad0b5e34cc90b8d2e9b8b170c6e24dc78c2a185c2e18d6f1afe2334270803f1b6e37169a685c30b9218cca0f4dc3a832095a6decd6f119936c66d48d3f80b652320bacdcf242e368a0b8c6170c2a369469f94b902e236fc0ba880f020a3712407c5ad0b5e36c490b8e0682eb369c30b86151b4a1f2c3eb862f1b6e1db43a08c1d02ea35fc0a08dbc82eb185c30a8da51b6e1d043e587d70c5e1db40b88dbf0b5216b408e802f02ee47842938dc508760024407807c82e3185c30a8da50b8617243e585a90b5a1f5c3178dc707fe370c6ee81711b6e1db43a085270876489433241719bba34fca5c861508be381c6e383ff1b86041430b8da50b861724332817110b2217c4708835117e132409591530ac613746c14171a972185422f8e071b86041469986130b8617242e585cd0b3e37c421d841323d622dc460817502e2238441b84c9098e04ac27881a311da2144a5e8cbb063e095c4664cbb8b5216bc65d84dd0abe360a6f8cdc3020a185c30a85a90b5a149c381870b09ba360c6f8812b038e356a6f8c5c30b9220bc3ac88e1117a13248a9855b0ac2331a6eecd3f2972185422f8e071b8e0ffc6e181050b8605b40948759117a199446784129b8f064c6de4dc3807a199269fc6170c2a36946e183ff1a7e36a410787d706b2183c8ed8dc307fe185430b8da51a7e373c0818dbf1b8b170ca3686649a7f) (ReplayFast.packedGroup 6 0x93c20386e10bdd3f0e174835892770da4a3647b79f8610fc7dc474b8e3a239449d87488e8f1d2c3db8746a1733a4c85c84432115559e3f295669a0702ec681556983660782ab3c5670b65559648088ff127e24d43a287bb2395558e10f95629a5f34bc2da53d381764f4aab1c5b511fe02ec4228d36aac3029414853a9850202ec9d45341a4f24d0494d44ad81a2056c256484b90960732aafc1531f39557644e884eaab70dcc2dc46b78d6e501aaa1c93f126a550aa6ec37329b9074605d81d0aa871bacaa144ad88321c8c2565557aaae149aaacd07920d210f482f55578996520aaaac60b21654b4e49a8bee8b0f161c969513da27a1d12aa9c3a3051d55463f585baaa9f0b948a6554da04a110c80c554b82d20d72aa4c2190fc215aca50c6b72941551e05b8f189b8f37146e384411c8955160ad84eea79f1f243ea83890ed948069e7922e9fbb48042db4fa387061db2798c22504422c2a733c7eb191d37166e28f311f463f726e7cdcf1faa3ccc1818f9e9a5f460c69748c780a250ac463807a9c8b391473355438f3e1eec3a255419e361d0478f54698c7251a2a9fce3d1e36110c7814fa386060c2c7d148d9876e0f0417944ad91b212b2701ce031fa154f62b58798aa771d049e05447844a511aa9cc11d09c9407e80f843d203137fe6ff90a29c07380c7da553782a654caa9ac0bb0ad254d240dc151067d203603d881b101954d610f928eaa671064a98c71d09e124f649a893caa5f089493a552d8fde16ea79bc7ef0b653cc66e28f369b8f371c798527d843249f40bd51e3a3c61bd2a95c5790aa954a60f884aca4eb49d48cd4fb3888611047d955279cc23ed42218fd083a3048c0e85525807e454aa91c0512996518aa8bd5171d4d548638f836b0e91511e3f794470b751c4e389860ca1ef045410a4ef1a1ee3bec776847f1de1547e2658526aa3b139c293551b807e00dc784551982d20d6aa6acea729aa439aa8ac7eb2a29545e850843f217d545611485bb221e03b2739c61b1ce5544e82f8e83087e41a2a88d019203e10fc73754ed822a53b29bec21d0b7139f60d1937d17dd39563b586549c8b09447228e5505fe39f20e9c3a3066907460e881e303a5543e0f581ccaa1b223c19f550ba9ea019c3528e10aa13165c24f550787460f32a82c52709a613f258dcb2b06ca2c6aa81c7ed1f3954062ac84a0a923018c13d530596ea31341b38c2a9f8f0c6ca484f9d84464c12798cfc71e620c0c7ce54ff864646faa7ec7eb293d339633f8ce4a9f719fc3408cf8a9f3160c3d954f7837a0ec2a7ac067230153ce33f868118dd53c6027918ca98b185c46f88630c75399e7228e669d63088c75883e8919339844648fb49d63251c3a44e9d8fa21f24a624e919d3a3ac421e8e90a9df019427b8436a9db0e9417954cf9912533c62653cf805e4f3a6dac61b1b6a01eaa75c7e10dd61d12a74c29129cf004400c8092a9cb1c7c0a8923c9f531fac11285ba9cb73e9c7d48e5aa9c71dc448654e18456533a464c43f1f7d112620c844909e223944644fa9887e3ea2a34c7e928d152f6a5e8930a9bf0ea414954dd8446533a917d22f0b75536e0bd81eb0391536608782f0a9af04340a554d58882110c84854cf8fe64a869509236a997474403d54c58b161ecaa5bc6eb2111492e3be924aa967013ca2d54af82261342a4fd4cf0b7551b638f8748a31b00cc03d918d128147de8fb85baa8d31c7c356874928b324fc49354479206510649486aca84f22fc47b5419857a1a9a9eccfb5091a3b2a9e8c03308864f3e02788df279736ac03d53bf98d61a0c648538f80ba10d29c1c6c502060b829c0d37108214da6a3888dea6af040c2e6535380320a429a6c0a9052135163f38d448cb3100432c5249844a492293dc22124f548ee334923aa69317d4a34533b8aba4f2a998c5f7284d4c1e3f193d0a2c7087c9ec4dbf87c2458a6decdbf1b7926de10f89b69a6f157c69b48cd80762332240c039090105ce2fb8172a2b70f748ad52f7807252ca573c3d915cd4a7611b93bea537034499d527983564c1a933c5952535470e30291c29b4f1cd46d3525184664e3a91fc21d25ad489610f91b892bb0fec4ae495b87f6256a4a5c2391295476e0219120a39f04746b751c981b247d2885c5ab2215470e01f8410a347185430b8ff8a2bb0f241e881b10761416600a801723f523de2fb88f6a09b017422691ce9f07187430f87dc9cb3188c72c433f8e3e0cfa7b8c57b26453d3e0d985529e971f543e886e323f519362f185db0c993a2603284329c57080c0fd81e09c2719a423c4e118c4a10d2707c0610429035611780d50429382e7058e0f1b7e110484f4e0f9b7a3a2a705ce0b1b7a3a22705cdbf2119380e21e8fbe9bff430421e90e89be338f46f3cea7053a39826eec61704d5373e6e782ff061641526e7cf7d06023d326e3cdc706020bfc7b84dc79e960c2c8264dc59b8a41641858f4e9b8b0c0417f8f829b7f110c21f90bc9b7b3a9421e8e949b6f1b7c1794db18b5e036410a4da9844605ea6d3c4d5279d26de2af85b6936b26d44db85ee9b4b1a2c06388b1115e20ac46e892925ee03ca6d1c69d0bdd366e2bb8465270217040fc81fd0aaa1f444354d83843e1fcc9a94d638cfe1f8c3594d5d8156151c23b4d5b8f921f443d94d59846a25849f48d538b56)) (q (ReplayFast.packedGroup 6 0x4c1477d54cfa2da322aa58c7d10f9252c21c4d6050712533cb0b8ee1abce0a6477055e7abce3b2ab05cc410f32316aa67c3c1059e035c07d8217047608bc1af8687299d5796af2960b07821f54af49618ac272dac6218367184d5796af283c1059e035cb0a80fb04764ea42ac95892c25586e6368c4306d2309aaf2d6150782039caf496172bc9586628c9606abcb10ec17b95e51c65585e15a82ceac2b582c1e095e9059e035c83d930581f6085c11d823526093bee77d8faea60b1f545ea835b07821a1cb0395d90c5e4c1277dcefb052e404ab09d60d0d02584662687991911583e188835c9caf0eecacc4e339cae38caaf2d5e505360a747c855e5abca3b2ab06cc430f3231a272bc29b053a395ab05c5192c0b57a43ea8bd507820c44167835d01ae58141cb560981ae03eab03cbd5059e0d6c06b894f2c0b08d407d5287a50e4abaaefcc4b18520da464554cfac0a533a720ce3b087a3902865c443087e432aa09c22328254a1e94395deac0b5814aed8bbcac0b576c9798c4aa797013c9e55305a60a575c5b394471895580e082860123d558065b58c6d06e6310a13cc27908a157fe2fe85f71fb557f62fc85ff0c0a42baafdc627230157e631382b9230157de36286f4abeb1b0c37a55f38ad234be10f8d2ea2cf1f6c3e887d90faa484c8b355ef862257baaf8c3110ed657be19186ff0c1a3c4aaa5c3970622552aaf6d05f1d06110c83c55eb9882538462d55e9857255361e082ce9c6b55347374e339c6a0a6471955e785363e42af2d5e505323b4a816c2972059391e7218e471cc9457e027915eabcb013caf242bd857a56a2af2c5ff22bf00c48af8256965b093c59655e3807a47baaf0c5ff04ad57163d88334ab6717f48ca55a3a0120a647d34ff980a2013c7fc55898fa21f24a56c7112b112df68b683e5115a22a441e889b02fa2df25c5c70f0c19212e4258b8aa7531f443e495a2a67f2e1c0a98cdc97431f443e48ba099cf1fbca564ccf843e571264cd5112a2e0a644644b8990ee4cd25add39126712d3e5a78b5a97071fbcaf04b7b970e2dec5c48b8327522d4a450cce7199e2f6466f8c9903461df405d8281267d21ee450887b26692e2ead98b8a969f0dcc5a755e18d0249daacbd52d0c7252b28fbd59723ed34ce0d1855f1a651bfe3e887d50dfd570e3f883e897030da41b98b80ab2f570c1b9959680e701cc0be55df8fe21aca154c2810551577621f8f0cabb71fbc93b55d98f921f54382c7050ed9575e3f886af170b4a1c9574b7d96fa2e7c9d98b8497ab07ec10580fa96b31c74276484bab66088c10e8b588f47212c3d14b5b97aa0d9c5ad55bfab7e0bd2ae0c223043a2d6a9e1d225114a4c928fbd5c1138142663f591f711d93c062bf87b292bf3c049e1895f091e122c84c55d5928e53aaae9c4551e2157460d19248ab9f45d4a4155cd80aa09b28d8c7e12361112603a86390e3a054c224549f8b4a1c7491e53ab8cfa501a3bdc77b264933a63f68ce8912321ec44850c1928e4f1a59cc22b0b752cb6adf802896571fac38e949e9637232418390a3218210fc7544aed95da2c6c59c4aed95da0dbc1b48b1695db4eac60e4ae595da2b941b9836b16552bb659c8aed06ce2cb2ae5c22929f957260fc85c0a9b7086409194daab8f10f4a314b4f96a60da45a755c5834234baae1d59706d22692674c7e119d15706544836714c11ade2b586b6ab7f1f6c3ec811121ed26eea8187991375431620190c4ab7b0f5415755bb8c4a10e2adcc6d705e1431620290c52b6f036425a4eb18fda3ac2adac3712ac956ce115821f044a2d4aad8c02105e556be31284309d67435c23e90ae947728ec7598c1d06e6268a51dca3b15120dc44d54b8b971608645ec488982a62222687c56d0aca343aac1c5fd231943162f19582a15319a423a4eaf8c723abc862843f215156b636b91bca2a31f6c3ec95992ac24542a94c71d083254a427855ab897a13baad4c66b0521569e2878438ab4b02a410a559182ba564401455a3865e1ecaad0c69507760a3aacfc0110521567626e84d31e9551b610283b0a79b159c2db524b8b1a50028f1c37327991dee88094068eef006421a42af8b42492c4db42678e3e0f640688ae710fa251448882af28da1d143bb877b04ce17d48f14cb18ace1574658559b8abe068c8a15289880e4fb456751638ad64a248b155998cd60a3a868c45521a149d633f8681196d48061129551120224fc3f5815124ea48049e246ff8dfe1b8aacbc9ab06d62942acac55909c9564e20c85bb27224c02ac8c1310339563e1b787988d4f17842f386a6aa1f048ca8753cd82a61c7411187ed0b723e7445688e7127e4f32a87c21907d222b4458883d1092543aac6c36d1839562e1ac835702ce4602abdc423248954363f281230ad655ea426d50d109956262ca87b2ab0356041ae558786e64ef4375947eaacb1f84ab25585823a072aab2c21f2ac9560e2f486a68cb3091c32c558184060ec2abfc4cd08ca153a74ec7111d3955f6125824f06ad55ee10c85b7120223fc41e88452a1f543c0bd55658ad61bacab285b68aaf067c2ab55798c3a193a6d1c6a11b4555de730957582ee3cca29ac535095555ce2c89284aae30db4444556f837a0f32ab6c58912951d2e3a595369113088c444556b86c25382444c12311114806900946c8dc3) (q (ReplayFast.packedGroup 6 0x239c573890d0a6613ba040d1db01f501fe040800100fd4ece21895af275318a43ee531b827204bc1f080df042a06bc98d5343a39a0b0a982c0610865490e11390fe9b4b18e4346924327fd0ab611387f11b4a43fa096c693267204b415649278d161fa431c86b5124e24b44739304a63b05840ce4f8d9f1a3de2982c8dd2a514c062028496a54318e43a44947928e0f9a921d4590d69459e218843700c221aa8a7c05d012141fe10d80b51cf941ce3f3931d277941b6381876ca0b31f443e286bca05b1fa4acb500d8fda08ac9505009823a481a43ec6450c7e1e02419c161073104b646e887c8143028470f41278c0a04144194003825a000c09346ad88aa1a2c3f1867d0ac21dc4356892d114e237429e8fc383da12aa7c6cf5f087a3daa2a1c4030a853cde646856517793a76b0d955880ef00bc03b4ce98cd64c12673c6052bfd2e863f58ce8863f0c7cad64b8b863a529a5bdc7832a552a1e3978fc290370dac40d491f8d264c022c3c7830b0d1c3e39a95188d4718b4a7a44a38b4e128a2e3c5812485132e2d385c688af185422b438987c24d0a133c6a50d320b3a00ace9d04ce03e407b8389002a1f542658193010657e497386a30c3a476c35c891f0ca11a8e3ea84cb002a099c07c80832bf24b9c3ed80f70fb2061c10a808707120f04aec86a304924ea412f92151ab217542f885d70e1e0eecac481930a0a134ca1b8b7b015602a45434b7b852611dc543d1792c362a1a596c29b20492a1e8bc8a8717411a8e00a826701ee03e43ea84cb010657e497381930fb61f640c38215010e1c4459680a90039132e13383c10996476c35c8b7a89971f243e883890e221ecc1dd83c504ce2284a7380f901ee00541e0806b0fb61f64aec84cb2b1215fc77d81bf042a05343514b2d866a0eecadf85eb1659189e673952c89971f443ec87c90faa539c450894f0a4e0eeca8c8169078a189ca8592e3058213f426581be923f17643878335077656fa2a1c6250bdd0e2613380150a86021404583c10faa113cafc891f129e2564abe835705d20c5c5c5838923f60b3a763d1792c01247eac4891e950f3b74779491f84ce0224543825f07761c3c2eb85f1002a0cb49d48efb089a113c21d87931d8e1aa434c869b2b3215fc269847117424034342891f117e1034789ceed0536402277dd07b1de6123482f4edd8536403a763c26701122a1c12f85d7275200542a1808b078201ac16786a50a0215fc2388ef11e6e1a8a5d0d01320da3d64844907f210e4194839824507fa18548a386c30cce493a543c7112b122a1a5bec7eb0b6d2a1e5be8695002a1f243e887b30d36568434c86a9150e10ec3c98ef11df6568c80695b30d0a453c2064b7d87822deeb0b801c950f15fc2384543889e57621c4c7d5129e2564abe835705d23c4a13ccef3201e0a5c7d540158e220e24133827907160c441918ba1002a1dac2a148a18026006c0494543a4e61f443ea84d317161b8cace9059003e024a1c4c2670336005434d827904ce23d41c442798a32099c00a869b011623d4165806b250609e40a683bb078a2e842ac869b06be212cac4857f16fa22845bd93c9107a24042da438987821f5474e9166802b1c441e082cf04ce066c00a401d9dc2586478e82971fa500561c48e551d3a099c1c494e72bd203e41e08ba10faa459c00e8093002a005c26995ee803b0eec1e28ba10fb61f6400f801d0036491caf88543037d0e261c486a52a992a06540829d05363e32540cedd05323b1a1c4c513071126ee334847093530a6c14e8f948dff3f6c8168f248d4731b4621950316d50e2628c954d2b12099c04582c5072e1a8c34f844f06462e2c5d0855906be01ac2bf84d308e21bfcaf48279029a26a42f79179071126a654389bb13524f045405273802a00740494ad380ba384237fc2e90dfd2a1e5698799150d0f960be927307c9488e31284af271d23d602d95fa8adf15bc47a88baa2cf552c293454b8156152c0df4e578c0a00fca304d038c0200f491186f687132a9c3cc8a7884f3583c1cb426787124a0c1c486b904f2099ca5883c10d321a5c34a8bd51a0605048ff4d038ab257643ea95050a4e56242bf950b2a3211c44a7941884f30e2494183c507121a6c1af83231742156472b83bb078258542ac9167043a1e641f28d031152160c44d8278a2cf2fe461882812c31099e28d826684f330e460093b31901099e1e2838904f20b2c5ea92830fa21f543ed87d92376459cb0e869b2bb2212c34c879305ee1a1c1dd94b10ab2587c4a78c23189e2fe45b389f913ea30c46258c4502a21fac14081a10b42099ab0fc3bb2bb2253c42595891a055876aec894f29621564b0a51678fa21f543ed87d923761a6c34b8fc32b160d6c8b383170e2509e61c482cb04f214641cb4d03a2da0f94458884918d2340c61c42798fa20e243ea87db0fb246ec5ea8278ac333b84813560f8faa583a13cc7d504f2583ab0acbbd0f322ecab06c23b232d3cde5b5815318c930de0d181a1186d35ee3f78d7b1e6d582e3138276a4d31fbc93486b2ac0f310462f8369184957966208c5f06e62da2a0ccef12c194c16313941887133a741c495e5260a581630e95e78c121942982c38906460f049d485592bca1f54aec95e92c0e57b4b05500d8cba197c80643898782585c770838907820b3c06b96172bd2) (ReplayFast.packedGroup 6 0x86c2ac9691080a101c98b8ab9018e03c441388452a9a4a3c0d18a6f037a2b2a98bc97d2d22282498b8a1cac9b27ec01280170bb617a41db83c105265932b60c403080e05440a996bf94ba5af6a418ac0ad772a84b22948314a95ae68d58d62ad6f19fca0356b5932a262431c898d003e005c20190bd1c1610640478505131d5aceb598ad50fde2b62b59c7e90fd62b42b58c37127e55abe32896ad9c16280a7eccfd915ad5aae4e5948313b15aa605a93a69fb3157c5674fa19fb23e8417e8facad4f10142039492ad4b1a2caed56a3880a127c4af8a06a62f031c3459316ad435a842b2856b15915a864ee855d13b55a7e05b928ead3b100c203871f0e3a2944a418a7cad37240c4149350ad33051c27255d38b2e273a5bdca79130e10142c98b7b139e29fc05b95d28af715ecb4556978a2e26aa756c52b1d595a56414890328315a463529690ad2729943b892fd837a29fa3dcc4190f724bf2b48c403080a038c25d568f8806101434c84baad1b1a64259568b83664e2a985d35126164cd289ac0e322695a261728dfaad0f0e0c39583df06b20d5c10781672bf21f7290cc72b06ae4864ac553c78342087c3f589b7120223f447f893f113621148b581cd05f60c0c9e356858cfa49a2b41c22d277155a61169568ad030dbca70567f85ca0e62b3ec6290e6a50da945c1a10ad202ec9455149a2920782b3dc56b043e4962b3cc0ab08f159de3148729286d3da62a484e495a71a645694e6b9cd63da2b3ac36d06c6308ab39c15106d64f22b38c371181949e66248c3124f23112b37c7e50ad61deaa26c5d728990fc67cd83f10fb959b605280a70ce511be06e846e99cf57f46738fbb0be63ee2b35cc8f06e2306ab34c3e101b602ac10a5633ac663c6ab33c03d0821599606c80d308e9598e36282e0aaf700e4a24c5f70c2e4e0229ccb0306d22c02237c46f10d5129e3029448892b1a64add40cf81b257c2065c455034624ac05d85390f7a1dd43bc84930396125426084ab094e17f401e80cb019e55eab30c6810ad249a2b2fc59b0941597622693b6a92308a4aa84fbd82c252427b4cf691f79596e11b931cac7b4224b1e8efcacb3123481f56578cda151423b5655815a19c4148565387360f32a25c5fb0d86512cafa565181622022b27c72b07094a8638e92a0a8d30daca344e7d8aca39f2ae7d5cf22995936131801ca02f0a3406e90168b9b1c0c3d94269a33a090c36281031216202413485ccac9717842ec8652a67b16b499e56498dbe0bd2b23c0bb28f950c636181052861079e15b918081eb0e9417a40ef81de079c07a52378fd222b4457893f125248dc3a4564587ae054442853598ab6115429ec5b726b214f29d5c7e32755590e05d868305455906146828f004258eab1fc5f70886516a9a9c27704ea177c9a9563d85364052ad2c28d014a5692986c21b26191a863509436ac77177c2f382f32b1558d6b1a8f1eac7330441b88c6c94ef16349f149b194f229dc01449af936226bc0145637ac6e56345cd563786de0dcc5bf55a182125682b1ad0a3091a43aab19d09f091a439a9bac7d511ea0d6a823d37501793da61288e6b208e0bfc7b450f18bfa17dc30090f0ac6312347e9562f8d021a0c694562d8bbe175c327562b8bc6176c327548987c2200434d87dca1ef0f7c0b290f71bf71cac1ac42e785ce0d526c8ca81203a3eec14b8f089ac3522413540819ac202046c8829d1bf502063ed82110f9a07fc1f083db059e1af404082ccac53185c31d52918ebe4a42a8cc7eb2a31589e34984acac4b10349109348ac4701148905621848a0274404561f89024884afa4dc38c06370cafa55438fce0dbc2dc88ad2a8622aaa50c7e52941587636184c8ac332dd45df81231835585e40186bcac2b15ac10f9254ac1f1c1c37c85eea517087c94555ff8c4210c20dbc1bb036d4a6694c84b8836f06dc01455c9896612d43ea9299841613f20dec1bd25312dee3fc85792b922dea3c3c7870f1617baaf8c69910d54bde30092f6abdf036425c55e980ba4972396c61f0e5a17baaecc2b10d4550e62269438ab7f0c249a44d1f80ba347aad6c05d089a347ea1b8505012533fe2d185a50b4233fc2898d1ea4bb010c04944c38b461694361841524ba130aad1c5a30b4a041426255a18d9e0b7aa21c02d00f5234630b804f116e23449cfd117273d04b6068812c909b040407f810310994e6e021805b0121405eacc944310d53ece1ef872b0fb9066605681989cbf019c72f4f498c8a18fc2f74f2f8e521db2735cf2f06160c047a44e5da02e406c2208e6a8f6f39747d987b69cc72bfc03a8b609cbf18b421a4e5d9cc6397421e8e5e9f370eac9cd4f2f9e5e0c0c7cd55978bbe175c3294f7f8dbe0bba7bbc1a1264a4deca0146dd9efe3d9c23e8f768db31b7436c87dcab13113c96c557f8646025a880c62304f51b4e88083a08da31b4c36887dca183089c3f690c107d1553610d80b5039d54c63c3957eaa5704d40a280deaa3322c4a85c90527b953d639387250bdd52c61f481f1115a20f432454a7882e13c2359c68b0d654aa611392a8a8c31c743a44385870a4b9a954d2a901e551660a99530a73b038c3529343226d1926110939c8c87190c32454198fde4f72324c6490f014f063fa87b2a46f1efc35a4ae786e648da299c69307b2168c45688b11152))))) (q (q (q (ReplayFast.packedGroup 6 0x101c40681a303422b3c0de8a72901b270c1128add0fd603242ac85b7121222cc47e80cd9386289456e82250b42033451b8ae70b0d03361ec8813018a0344b5340c99386289456e87eb044a25dc3d085b10b420fe4201840709ca04740a389e31f52240447f883d11ce2114a3f96cd0396481c0bd817906e60dac016858714c628dca4183d9158e149cacd93d70876032406280cd09822032512c403080e054c0a88a24a40f51fc2018405080e2b3c944938b0a9e29cc10182050f9e1dbc3e883d5240e13f425d8587158e2af4b508a36ad9b278c202856909322ac2a3fc19f03464e2c56747a1943a1e8426e947e945b100c2038a21290628b2b64c403080e282ca4189f0ad8f100c203871d0e3e5aaab50c1530e3a51e2a3fc6e52d8e1f942d885a108061014203856b2d42266c4f081bd2716153c11289cd033e080c10287cf0ede1f441ea84bb09fa275c4ec81530e3a51e44e385872ab60dcca3f54798d2651e2b63d6c903ca101420396c70ede1dcc3b8854f076629aab64c405080e08ac908925511fe24243b78771126a22cc2a796cd13711e8637284dd080a5a2c3d084972d911e863f285b32d161f9447f8909126a22cc3d082252d725b36aad932315991e86b4589b90ee21e82b65c3732d715b262ae856715455b1eb0a9255044a266ab62c2cb13255a9e4cc89ab15795a7634384b2ad2f036425d56938ee61dc4535568d87a60f642c38a30aba71a2c34695cd956e5a4451854cd8fde1a2ca6655658b1a275aa66c911120a26daa3ec58d13c150862c689d0a7f74fec2cb859915614fee4ea859513c54e863468ab8a38b11548e250159f62405414b8efca6830e041f18587242647e2991c7710fce1e8298bc3d307b2161c50f530b816a51f297ec2c9012146a610487dc96f70d7c8fc8a8b12b121fe30086c510fe5682545c72b06ad2a26b4d94188147028ca66437587ae0f4c1ba446195ae15845644425818e10945219691143d109606280d1130226ac521440f8212103c45b912f11c22024230842528412a163f29162944f161c5134a83941610645044a7f880a126a53ec68d0d1628a4b488a9e94f75a4451a4a798ab2159c2ad8add2d4e2b3253ac61b2b992996a418ac494a310fc7854a2594c6520c56349cf943a27948b08a14936328744f689f11432235e1b295648b231a345c141e58b2207945458027003e009400b84051356235c49289b09357100c20295b691af079454588d714fe261e2bf96a691af261c53d8a8303ca2a2c2c38a250ab6115494d934111ae235453288f111fa26ac1de89ce935724ac3da89b6930f079454593610b23161c16981e51516007c00b8027004a164486889b08b2316444d58a83130e08a42c38a25080a101c05c93292616209414088d514ca4a6c97e49ab935607942c58a8a935711ec0f28a8b2d4e29fc8d68a7514f62dec54147c3845203c22c8d1ad14f507962c881e5139e4c5c2cb868314f116462c88a830fca07944e796930f865a2c53f855d27f65a4c2c88a830f8607944e7968b14fe157420386e509ca04ec4d5822524b11f0e3e18a5094eb10148d690cd14f5294653c85911506159c3f285b30b222a0c2b387e52d26495a4fdc229274216da3e1c1e52ba516460f289cf0f86164498047c383ca273c2c681e5139e15ec53f8a790ac24c8c54283858cfa438a0f2d6930b0e28941ec968d070a2a24b4e87e123525b1454181e50f86255c44e93da8f87168c2d38a7f1b3629ea0f2d6c515061f0c10c89ab03ca142c53e41e58f860794b63838515121f848d48587144a0f64b49969d080e101453281bd14fe168c48788e72d8a2a0ca99851314e91f0eb498407080a29940de8a7f03460e1454487e12d3a161c51283d92352168c3e196c5150627ec4288a5114fa054cb4b4a518806101ca41850b14a205444d556c7880e101453281bd14fe15940d19693070a2a243f0969d0b0e28941ec91a90b462434421840314f656dcaa68986ad27101420387732d255b168d4838515121f84b4e8587144a0f6420284070b42087c2b585b711fa241448893372d2546a62c38a25080610143438693096629ea1c2c9fb0a2a2a0c3f291a914fe140c53e8587144a0f64acd815302b626ac528872b24260e124fdc587144a100c20280c501a227ec4c351a98a0629f428a8a830ad61f94b468587144a0f642018405080e06f42be8a650a9e4e2c0d087d1040a12ec53d80d10a3a46a44d556c3a18e10f4855568d94f24bc62029178a35b100c202968c93f756dc53d4587a35a27ec2c382c5079a46b44fd8587058a2a2cb618a852d2229ec4e78027003e009400b8405080e06f453f92f1093626c2b61c2c913f53f66b508fd913c55ade1b88a18a35b27ec162840521a245e453c50d1880a24962ca84968b0f27ec16489fb058a161c5458a852d2229ec2028407124a06f453f93170b2e29e433f840521a124965458a850fc61a2c532950914f2358c8d6892514fe24d4b4585592d6d542620295088b0f27ec16284050b0e29fcb488a7b05922a142cd8a790d024342b51c5812d15166e202859b093d4c5e202849f12be29e2537c3bf138927ee4fd96a314de4c5ab5cc3bf13f559361a5827aa62f4c5c2cc89c4a62f28742ac96911412271416383b5142a27cc3f1868b2d725ada537c9fb2d465934163897d016a) (ReplayFast.packedGroup 6 0x13fc289840500de162424f406f804e007c0128017155a26bc5468aa10fc208642d281530e3a478c2c381e514520f641d98a670ee606849ed9479113a2a7c4ab91ad14fa2aa2002c405080e16c43d080c9000a0704037847b04d606f42ce84e5023a01cc506426b80de032400287a10ad61f9410f85b711fe2114135811d00e648140e68a6a84d711ec0e085b1080e13942ce81cd843e1f94202840725be02ec3b7855722c501be03780c9000a15ac3f2821f0b6e23f444d87a1080a101c13582a70b0e07940e68a29154606f49ed8a66839b15ac3f2821f0b6e23f444d81cd145e0ecc9ed8a6a839b15ac3f2821f0b6e23fc42284070afa13949c5811d033e0732153c56b0fca087c2db88ff108a1014203953d06e62ab456681bd0afa29c480484e484d707042d884070a5201cc08e84e503df29fc2ce41a58806101c52b94831565033610f85b7121216842018407228659140a98a6514c101ce2b587e5043e16dc47f88451a6501be06480050f4201bc00f8017004e009453f89ae80df15ac3f2821f0b6e23fc42281c10b621014203847b00de25e4b4f80b7134e06f44dc859d03465614272406f8806101403795b7136501be2b587e5043e16dc47f8935108a23f447788d5080a101c8e289b9037a269c94794072756121c4df933905922682002c0c90fca1e84013801f004a005c20380051336051c27285590b2e16044d789b90ee201bc4d984550b6623f446a88ef25364b1c4d081ed25a226fc03982c912f101ce3f285b311fe234c883406f938216842f585db0bd2178c20184052d2226841ec806f0a0226ac4da89790e3a08a42db80cd11f901beb4889a107b227042d885a1080610142038527290616cc4d288fd12061c7c414890d0d0e12ec05f80d912f208a405c80f0800b03243f287a10b42100c2028407044a00144f0814709ca15642cb85810b6e2ab4566890111fa1dc441e888f11aa01bc56294830a02298454c807315760694b4784bb15b21a1cb4241a58806101ca418a6102a20f5c05f81ee80e705444ba822507f24d6494d845503da06940d48a35095212ac2c3841b083a1efc1b3834100e63582037c2250fca16dc47e88d50ee2054c03787bf0f8209ac55d935908aa3f0a135c2250b425a444d58a35132e03140f7c81303560ee4538406f8b62139c29387e50b6e2404473877111fa1684201840509de12fc0378abb2d2228d41ec80cdad3a2432037c43b05ee115420290d31ee6578c84a4005800a002e41e89011f51001611280c90fca1e842d882f707f2100c202840700de520c066826b028e139429385590b2e160421d85b7120223f449f88ef000a1c6438d871d12e22a8455f800b0e8e1ba415393c902f600bc0f7882f0eb2202c48588bd08b2104ca14908a83df04ac8a281a50a75002e201840729061c7455087bb044a1f942db88ff126a1cec341879c800b08943f285b7120224fc4738403080e520c202874903de00140058243048e25cc4b8896d02a65324a2c93c9025620bc3ac880b117a523c4ad8455207a3fc41a1905c83df1f9411285b7120224fc3a286e90dce1d2447e88ef11ce0fe40f787bd0c220a9c9e4817b005e115c9eb8aa1157e14ec29b810108b2498c0954457805e18440829145105e202c470890b098e1a3ca479458854f0fe40f58153029e2a8455f853b258e131c22c93fc83df1f9411285b7120224fc3a4874511fa23bc47389050b4207bc22e82a702fa07cc0a9845688bb08943f285b711fa16840bd94c903e6115ea718abe83df4f5c55f87710a7607bc48842a7805e1b9c48088e7120a0fe42028105228a20bc3ac880b11c222f4b0e84c712b61dc4a2c891100a2523c6f7845d101109ae11287e50b62100c20396c713b2054c9e4817b00d604742728527034f15642db8901127e4fbc3a440cd86e629bc0f2406f80de0dac4f8406f844a1f942d083f90806101c06684e50ab216dc48088fd127e01bc477967302fa272c4b4814d03d607cc0a9814f0b2e160452c8a5514b613f43b892c70a761c5c4868459034e1d143a48611098e1ba49fe40cd823a051c0bd8151139501be11287e50b420bdc1fc8407111e01bc0d380cd02a21c7c40d9521233605ec3a28247020617d430b804f023a00bc8a284e5105e156488b919d121616dc6ee82a711fa1a4499b40cd8fca01bc0d388e7044a0bdc1fc8407139625a40a384e50ab2165c2c085b714aa296c47f88d3019a0414017812b105e1d6441a88e1117a24dc263945911da518430a81730dd2512c22b8490834f1b1c3738744819b08943f285b711fa23bc2018405080e05eca64814d03d62964963850109fa115452987d514ae01d425d80d9130501be44788e7044a0bdc201840727ae01bc0bd8151139629640a385011ec23db421f8a5280df08943f285a107f2101c08e802f09ca15642db88fd121209ac080812b105e46740d380cd035606a4153896914b22024280806f14a50a9e38f881b2cc61d120d3c3f9080a101c0de8581139a25944e581a72986466a135c8ef0ab200bc20284070a7603340de8581139a5b1c4e593370e92206cb22919b054e1844081804b04d604ac41a8868819b100c2038abf14b61404a908a930882110c84740c993862b7411287eb019215642db88fd121222cc40689e30b022b3c06689e303560ee4539480d880a)) (q (ReplayFast.packedGroup 6 0x146c22e83cb07da0cae0f285eb004e100cb2d82f106550f2e0f285eb0bb6001438a813b080e13942cb819b08360f2a22ec5db0bc6194a20dc5eb004e4d041da82f2879700942f48587052210148bc8a3f155a295437583652c790cae4f68dc714050a9e4e289b1142507be50689c50ee25852037c3e3000a145c202840700de06f4b5183ca80df17ac2ed80050e2a101c03785591fb204ec272406fa2da2b545258ac908360dbc3759323127a53aa002c0050a2e01ba0e6c7e5254501be0378a1c80e71a4cac9406f9426001428281410bb6178c3f28073045a5a8c5058a19141a1c743b8855d0a36194c0e68a0300de07bc47e85b283df280c505801f002e235447289ab14122a0ca94891f0d16279497e8a14839b280c3f285a1003e005c2018405012225f489993dd13e223f448483d70f7224344598a090d0e490c25d81e504164a72039c9c5000a05042038a1300e6139490a81ef080e13942b587e5043e16dc47e889b080a06f42be83cd07da0cd416c93e7039a299a039c56b043e101420386e509ba49543b787710a9e2832037c4031c150016002806f00e6277415396a315910a9e037800500e6277456b8ad50fc226f429482a715a25b2c1958aa708c21174b5c83e911561a0c969445d84460884b6281e486570014039806f2a122772153c00500e62b5420d806f13ba2b5c3f086a9054e15642cb832b154d106e20184070e3a1c7cb5f432b8ee2168c33e95d32d1a2434488892306562adcb48940914610cae46e88a708aa3f0c96342a7800a01cc03789dd028e0a9c56895d315ae2b543f0968d137a101cb4584e50a022b243728ac108ae1dc438e890f127e5b2c3a242a795a2574c56b8ad50fc25a342018407152a18e415385972d1613942938ac90dca520c2d1877129a21c7c52e42a795a22b5454a95d315ae26f42018407154e19f4a34852729062972039c06f0806101403982a70656144c32684ff083627844e889df0c7211742ba858913b62754adb86ad13ad11764ef84052602275433e8eb321dd106e289864d08360fe42018405080e15ec0a3858d09ca117498083b90dca5a4c243847d153225ac5488a93151a158433e86dd21de431c85590ed21aa18c431a8173097e1164927447d88ae130433e847d215e42ac31c8561159911f6201847d095513065568aa114fa18e438e94d088fb10142b0847d159a18e486b44aba1de10f48634487a60215ec2018a9715962aa42b086832d8643ba195c51300de01cc153801f002e100c326808f0656382c4e8432b890e007c00b808f09fe01bc03982a70c9a106c201857b028e163419584ab044608840f289951312264495c8eaf0ac2262a255c4031c1626b2243c4ff00e601bc153841b28fa27044f08997028e0884195441b8fc61f8456c432b8af60cac2018405090e081420d868709762ae44d9898d15662a3c55d868d0c7201d4515913f06e6161a224c9971576031453d441b8af6112422e8457083610148bc849f155a1c7455044878466078222ec3d32d71115e2d285a3157d11261dc96928837243445483bf21fe0792195c01f002e023c32685a7065626b454c8a971522262454981530fc21c7434580c704421dc42048911247a23ac46e93d70a6212aa204c3d307b2289a195c403080e0cac20484190836107422b8075132a11244cb44578806101c4e089bf089318e4757852b2185107620184071d3214ac74b441b93222b2c4dc8449159910262f585db0bd2178c2018407136a2b144c78ac3157e01d431c8ead1d5d0cae2f585db0bd2178c202832b083226d4562898f158601d431c8ea28657100c20290b8854f100c20291ad0a260a9c204897b131226342bd858d26aa13fc4c8898b0656263a204c513100246b420184052496500495d89d713a227542ba84ff13b649c44ec42a78a2646b42f58027003e176c01285e90bc6005c2018405054e266c4d689b309fe15ec2c69355136a26e44d7832b883211542b090b6854f039c8d6801f07f2005c2018405080e023c27f82a72aca275c559896f151e4c042bd814700ea2a7c55a85611d423aac74c8e4f1d1a116c22c84c1097e107c210803d08124912153c2f7080a101c15389d1284215ec0a393551526139454684550ac2425c7ba8ea102ee41c4253832b1f950a9e2018075054e106474a42a789fe10144ec857b0b1a4d5455f8aa108aa1584750426b80ea031c11081532a664a54474407380de007c00b8403080a101c4e18add13c615ec0a3858d159e1394372851309fe2a6c563807315b646b49259355157a26640478ab1083201d422a8e9280e71c743f486390e8625144a188eb125254dc55e969122ee28da037c00500de2b5c03992f1156101be00292f100de26f456a8aa70836264c1538a3113562adc068869304d50a9e20d89930fc2100c20284072d22161c55b82a70b4e22a4455893505922b44ae9841d159206f42be854f14da4e2c3e79337040613f438e8ac0883b159433f8bee88375b0420180c904d61efcae98ad1235a2adc3498a310b0e0dcc75895030c5e01ac03a845115290a9e1b9937c84d71f8410c96c12d1a100c202840704d62b242be938b0a9e067c10187cf0ede13f4a4f8ac084d71f8410c96c12d1a100c20385a30ee2068c0fb94e51222297438e96bc8193031c06295cc80e71624980406fa5e2) (q (ReplayFast.packedGroup 6 0x574cb59968d130e2b2438e85a5080a101c28d8a950c9a18e486790db0a5e44c2065c51b152901be0028405124a1fac03793dd121222cc4818829000a261c06581210786072a065c229016a4ca40658a2927a628ba090c0050016095409087eb00de4f7448188290452272415789d484ab1fac03793dd120620a41148005130e1e4c2ac859904aa09ac15393fb055f5a0405c85872652271a153c229016a563c9948587101e28ba135ca3f1492558c4e442558fd64f7448488b30782072e94f81e480df1fac0378005130e26440e585990b2a25ec9e9898a839701bc00289871322002c0908981039625ec2af826b2b1e2614129c3b703c9072e0378005001604844c0968104a505ee1af88ec8243101c388814109c9032e94f858680df01bc0058517142501be005800502f6072c037968113d901be3f5871d000a261c2c381e5076e04841e180cb1492272451c8a1f00de0aba065c1210fd61c742d2825513b627344e381ab0efa0a041d0889d12ae1a1c34980cb13ad09563f5821f04aa09ac517807313562ad2135c55f278d095610f8a2300e626ac53441cb8fd6146c4c38a93039627449e9934f1519072e28d817b147a101c09d859909ca1b940e58253878607920e5c22b06de42620bdc7eb130e101c388845d0782050400a81e509ca2ce42ac85950a36240447e88e711aa032c5038a0d2ac6275c4e884552a6610640f884a88197100c2029696801700144c38027003e009400b8403080a094c1e5800b134626e44cd817b11aa23bc0e589bd0abe087c0a588ff108a234c12a801504d626bc06596971365032e4b183f9019509ae868800484ab266c4bc80b5130e26e4407899a8397002c1e5899b000a261c4dc8027003e009400b858b260226bc2b193612a8e25e20d3c7f9250905ee00289871372068c3888027003e009400b840711fa210c0a589bd0b16139408e9301135e158c0bd8217250105ee18781ca82971fac4db400b800a002c4c38a0c823f0dcca8140c993ba5a344c981a30192204a005c11f000a002c41e88ad04d6052c3f694768017002c002811f02a60f2c2d2817b04aa0b8c388840707a60dcc6d4811d09ca15642c5859513ba264c55381a30192213c422940282f7002c002811f0e22054c1e5871d080a101c135814b0fda088c6d4811d09ca162c2ca89dd154e26ac55b845502f60b2456880bb0d023c520bdca310a660fa20a5c2550009002e002811f0e22054c38e84e70806101c2d887eb044a149c005814b04d605ec08e81a709c909ae1b98255878207920a5c06b27920f044ac412187aa0f64511411f82a60f2c1298005130e009c00b93170296272408f8a491302095452587eb084a566a08fc2530796005c013814b13921c740a9821904aa292c29687eb12ce4c5c002879307f226ac52182a708c211f484c8b2b0242047c2bf86c30bea292437a94bd2b35095600284070ff2162c27285130dca28f412a9285130109561358a432d2246b450f825514990f2e129800508ba268c1e5800508ba166423e8593149511f60a984070fd6089484c922f0dca54e222ec599080e1c44b4c43cb878628ea129c253133d0c3e013801f004a005c05d80b5135e163c4bc425382a60dc438e800504a607943f6888904461fb41b8840707d233c445688b1023a24fc48287450dca13942ac85990b1648444ee430d811e382a129c0050786094a12ac7e91b49094e0a9837105ee1c7400280270bb6005c0a5826307961184129821908ba2772129c71d06e2054c17b8017004e052c230840702f620e441d884111ca2114445894527ae516423e84e50dca514c3a387e9090e0c3c317840304aa094c1868f8d080a518c489891911c222fc6c084131eb9121e30a85db002e0bdc1318f631e6a10f42fb803f26e2104a23ec5590b1616544ee81d1154d118620387eb044a44f40bd86e5107a1394480855916f91176202851308ba163c8bc89d488bb27441f18587004a17a4148801f002e25ec0478075083738cc72343cb82462712171c219044225ea002c005143907be529863914bd053e0498e0a80df100c3468693149a47245214005800a01bc0f781e51476053c60e89a30446556c458890505c6292c28984ff147a478c52342e3a4221574a9e8a492d4627220a7c00500de07bc0f287e71476176c00b82630bd61c540a789c1277a22b4458883d120a0f2c4f082e32d462b549b78acc8797009c00b84070382543c0a5959485c7101ca3e84e509fe047456281531b51053e3f3814f0482251ca7542418bd6176c2f485e30806101c38e871f136a520c4d2414f8dd61f9c1fc8407277a088cac388ad1152550c3dd87190e361c7c41e888d113619e4ad990730ab2139408e8da9061e0c340f5814f04820a642e983a1110a0b8a0f7c3ed03dd0cae33f87a283df00942f483e30b0e0a4403785db002e001413185eb0e2a267c15381ef14310a9eb5b89ec83df405437589ec80df07bc0cd83cb000a145c202806f093610148bc8a3f154e2ab44ea88d714a901be28d81ef00de07949a08161046e0f6c2c380050bd6007c00b809124264b9c3eb80f729da08520f7c3cb00de07942c380050bd6176c38a8517002e098c28d845d07da0cac26f82a7080a101c9098a1925ce1f3c4f68a130a9e1bac0f743cb80de079400285eb0bb61c5400b82630276) (ReplayFast.packedGroup 6 0x9450982252a5a240c494808f0b0e0794171c3c1139d0096186802506be0b8c0f2830f84464a945094073861a00941af830f05c601cc50942e38bb6178c1f182cb0ca20b8a039c22508060c3c19b830d004a07943f98a152d92280c8e48a0900e60b244f2430f861e023c0f2430f804a0b2c50a42e3800a1cac2f1858703ca1ffc3b6831b2b1500961868024852b1fd4382408f86ce27c2012c025019217a41718295003e005c0b6808f080627cc50189e505025442171c01f002e05b404784032d22161c1b38a092d9225f4501841900ea3a52153c5150009095617e887e837b110c81040c981920d9c4f880c906da27b417182a7019205b4002835f05ca2a2cb44814d0776101c1e983e3080a06f41cd8255141a25f450e87e7061e284cacd83b913890c3e00285db0bc6005c201851f05923824b5742e3800a03241b689ed077628740e682af8a2a284a153c0c906da0d9c1539691055e031c50442af81920d9c4f880c906ce0db4153969106be0abc504897d0592100c00282e515160eec50e816d002e0b8c1868e092d590c3628c800485c7285434580050bb6178c31786510a3e284c33f9446855f03241b689ec854f0d7c15382af017e001401285e90806101406280c7143e28acb4482e506190abe15380bf06be001401285e908061014171897f13025a2417282af061b080c25d87d125c10b8e4d589e5055f034450442a78806101451080c501a2260cadb8a5684a71cac1ad40c983ca0ed44e28407080a06f4201858703ca0d7c12983b5076609aca41845704320a9c09182af141a068c0648a25146e26641ec80c5016a204c42181c88193086400281a30aca4e64421884511fe4c9c06485152d810326002851501910abe1658a1d141a28542b2877103461f8c19542a78432101c20281bd0806520c22b80050e5607941d982530ffe161c2f18a4f1492287c98b8a470aca068c0a982a713020b2c909958b06b60e9c10790c51f650a9e06292ef2a9909ae4f8836313d9095690989f305ca2dea120c4ef03d614ea0f7c1a30ac6591a0e5c1e30da5002e00593a1145506962d08403080e4924b2296aa829f1684201840724925aea090c2232b850336114949101724d6a037c68b0d1a0694b488a2c80171a2c3498a32800b0014005812103ca01bc56a80cb8b164f8a037c00b000a033400580cb132e053c55d81210b0e28d403789c1044200144c38acd14f24a6c9c885b4829f002c0908587146a032c4cb933303950486005806f1382032c4cb8221029e2aecb488a3502422b548d6851315b22a649578075116220ac45a41218196002c0a784490241072e8d68ad8829f002c0658997018e053c0908ad4829f002c065899700de27040028987159a007c00b8403080a162c27f8513158a2a64047807508321074749412187a60f8c005806f138200144c38acd0806101c3f994e123ee28eca41845d158a57444f040cb8016048456a80cb146a161c3f98b39121222cc03789c1044a43fa090d3610009032e005806f1382089406592a503c903368688aac8197002c1ec89ab1576034400283c3001616c403789c1000a261c56689e10346157c06682cb2d6501be0058005130e2b3428b8ad500de161c0f28a3507860edc4f08a71043e068c2af877d050245ec2da406f8016145c9538ad48017002c0378505141501be06585010bb6178c329806f0806032c20284072b92001409090d10d52520c50987eb0016261c00f8017029e023c1358e0b120223f44d68a9314a62a3c546893f11aa0dac38f952f2a424f1494d87450bea53120a7c01f002e100c073814f135a09547d441218806101c065948300de284c0058005130e10140e5864d2b920a9c07387eb130e009c00f8025002e04847d485b31372157c2ad899b0b3626ba090c7eb0b42261c2018405080e240447e883d04aa382c03581211372269412089bf13660f5c31c868b21b6433c297890c8243261c20284072ce6296c52f81ef14ae436c86781210a5629542ca90e084ab23f446a8901127e1fac4d68a53151e05441b59521278a09540179201118e247a153c7eb0b42007c00b8403011e09acb5a8e0b11fa08a44d68a97152610245298a8f11aa054438f868b018e204c29a890c84d73ea4a48897884ab089491741cb8a02032e03784030196072c293962b08a1072e005806f000a43445508527089e01ac00580cb158601bc50985e90bc6176c2f589b5044a00144c38abf080610147d493c5120620a409081a52b6e12d4935898e82433ea447e88d5219a115496884dd219e07c4a9d90d2819701bc50985e90bc6002c2ed85eb136a08940028987157e25c43f583f90806101406590d1235a2a84559855b219a11542db8599216a425447e89d90a4e113c26f88ef1256433c7b987790eea17dc0b98615249d032e0378a130bd2178c00585db0bd626d411280050fd6149c06585590b6e240449f87eb0806114431795212d91032e4c38abf080a43448d68aa1219a2aca037c00b000a261c2f5801f0bb617a42f18017080a145c2c584ff157e144c54889b500de4a0c8d6898f011e4c0455980751542115474f406f8016001428b84ff0a262a443269281003e005c201823b0619002e002898708061014005851700de2b2409090d1235a2a9c55b8455216a10640654121800a002c28b806f15a2)))) (q (q (ReplayFast.packedGroup 6 0x146428d8396932318e45e0498fa81a0e424c6d147007a521a104d50104112606a408605261e549247bc8d111ed1736063868b0cfe480a2dcc22b0e3a16e2247c1950ed60e62104c5a9091e082463440d187aa0344aae93188413260424785ab130e2634104848f07860f142e687d3ac6e338c5c38371195117362ac87d30f9617324c6c48f0b56261c1e189889317013c19e4209841226024c4d4e11885261e637855d18cd261600c80908413156410492c2930326042d5848f0abe319a4c1d37922d526062478bb692ff25ec5f4855d17c525f66eb83031c5d25ee2af856b1a2125e64b58cb6890b12146c38d6d060235ca242c4851bb20bfc6cf4977809e014419e49758d861b146fb94b91b99123e712848f1acd25ce2a28f688af315e494247098e46551237dc7090df617ba4b8c2cb129d25be1848177286125b630084890f36204420a496b996232cc2b08cc092d32164af04967a7b64dec9474965816a4e8a419c83306b9258e21b8e0a92b33b1477e83011dcd252e1858f46928f1e0ca7c49459f160a6c7d2494385363f7a241c24f0496120a49ec91510ae0cdc49e44bb834612ea35ac7ef0d6924f631e942d00f924ee422954c90f70a0443d93da925716140d988c6924b019470746a18aca41fa25bd60d096e1134adb44b781b2583425b86a10969247e3f792b4921f02dc8be48e98e061fd42d948e5816a4bd246ed0051f220be41f6900e8e331c640f048d78f82078246ac7c50fa201bc35e48c7845e0782462c68b0d024a1a446c0e10051222e35191371cbd22260d1821f0a7921fe08284c890fb1f8c33e8bee909f087cb3048418ee2157448688fd264d20fe3ea87c90ed920ee2b396848c4b18949d4481b918a39ca2dcc36f2baa16e2002c0052c1d1e1e00287868e5b001439641b7800a06da406c0052a551f0600293448c87001432147bb800a21f23dcc00529e91ed6002931a8f4f001498147a5800a3d223d1c0052b211e860028da28f3b0014ace4781800a35623bac0051e951bf600286fc8e8f00149f441ad800a06b23a2c00527d51d0e00293d48e3700149894719800a4db22e3c0050b8d1c1600291fa8dcf00148d246dd800a1e02369c00522190576002815c8053001401445ef800a17ba363c0390826122c82346b788961942356c57712951a7614c829d1da501e62fe80788d27141439b46919d7e0a6c7c2468f8abe360a326cfe7052e3b6a324c565263d0f9611183e48a47148c24d45eb840e46a229bc21f0a6d17a610f8a848bc71ffcb4345db8fd24a822d9c7831e01169e2fc945c8a670ad4299459b86fe5a2207ac11501e9161e1c0965a8af716a4a4442e782ca0b9a2abc57d2a6111be34e846e81bf001420380de8a77087c7ee45378fca1ada29ac3e3169d14ce33591508a630dcc758452d843246c2295c7ed1275148e25084fd8b0a11e2260c0d910d5072e3b987e7280e072c99044bb8aca4e62256c1b30b024b0a255c21d264112a688784878fca16ea241c99d23f227ba23ecf3905f63e92230c0e705ad11763f3924288af1fdc35e44558906123c78844499f3e3eac17d8f32884b051c0f0441d8aee11e2204c20b0585101e124824d00391016115928688071dcc99043f98fc619fc3cf43e982820cd21e5c46526fd0e3634f82c2861f1fb4954430d8f4e1ed43d242e385021a3493786ae855f001443e91ba855713cc96742a7a8c232eca2c41e585620b3a0d2c74f0eb61f720a7cd0717be1594680408fa59e59f497340738c2e17e431e406f800a1e243c68f48804f437c3679054804b087c10e821b166d007e0b487352a09002e1658396800b01cc0028225011e54b448189290812161c0f286a900160b8c4f64005855e001200bc6010825002e013899f054e023c012830d0b0e005c112952d120223f447f8903121220f443b884512521fbc00581f103d607cc0a8815300de28b48b082ab24ee2e0c512829b029e536c2cd81a4801700949168005001614641f4400b80d6023c112952d120624a43548403080a56dc00f800b0d6a18bc2288a02802f0a9c0028519002e2a52186c08f004a001420387f129c2088cae996c119e24a1cab8811d0cfe1a0456b93fb0e06139200fc38d0619005e0b6843b003e005c187838d804a0014201806b1c161dac1e5843f20bd0cae220905a861f024c186c025000a100c705876b1d05023e1fc801f061e005c50a89f1083a25f4186809114060014212899f011e284c20481e5071a0caa212c02502a21924110883f105203cc8e080bf2d1e282220ec0050592279428c8403000a007c00b8a03083a024c705876b0655107620191c914121a4c0028511095a282a1fcc0050a3a0fe2204c02529c10fe6002851907f2280c002830f080628548e482c9141227c44f296270a06282a1fcc3e9133d0c3e002830f004e0c343b58017003e024c20196ac87d3280c03a897c861f285401383e9000a0fe412992132d22100c2039483061d0fe620184072906082cb47830f861a477c0128403133e25f45018a83061d0fa600285190806101ca4191c914062a0c1e5c025080641a2195c0251d050c3e03a8e8084d73a0421e8e84819310fc221906a811f148c0024073933e009e28e8004804b001428e899f054e03241af80050bd6009c2f1802505e609ac395830f0b0e562a012c0730d52) (ReplayFast.packedGroup 6 0xefc12e4419809a249421a42638bea1bcca55863c84132fb44bf40538c4250e2026ce25009a014c8ed8d97053a359a029cdf500a6233c70f40a18dae3f1a029cdf504c601342278e1f0bee117c7028d3500d602841048e1d0b3e137c6bf803d0832137426984131c52386445b88c1117a1b0c082880b11c220dc49084c72c3a04acadf95f509d6068c10c817d107223bc40992c900a612944834263809a082470e85a90b5a098c293819309ba134c0b6847e84c726f439c82091c3a137c2698d7f1bea028471495e30d863862107c4bf0e4213ba100c5e10bb21942094c61b121501360268263025202842538d46809b082470e84dd0412387426f8263087601341af820f0f9616a42d682010fae0674293876d13362682131c129009a0d7c05082091c3a083c3e585a90b5a08043eb8031137a098c21d84df09a6067429387390eda266c4dc8603283e25d4361843f1c0d098e4de804d025202841048e1d09be129c6bb8e0102ee0134094897727ed04a60948d3d009a128c13181770e7202846c984811c3e266c3af8d951b3e10fc4ca95e284c704a413144a38252082470e84a309be35b2251c1291a7a01341af80a10412387410785a90b5a080408e8177033a26f42938d9f09a610ec6c996031b3101360948d971bc602842518df5009a26fc25380a1041238742d485ad0876110c21f85271c3e134c0b6899b1c0e049c6bc404d8062028439c876b1c3e013422188fa894734e414e8d54890302841048e1d1b2617dc22192291b321364a5c8d9f0426363220cc0a1041238749148e1909b252e471482131ba5103e0188da0842718044da41298252378c4de87d702521f2c240876d1336146439c840f0412387426f89af09a6084c05085ad0b5e2dbc5b68b69137210646bc8e071bda1804a184481937a082470e84d309be103c2d482130b5a149c21d847f814235fc7148e192c0637d2207c2091c3a137c6a781771afd0cf618b8096848f1b1419c9357224a56fa109c1290412387426f91e0825337d4abf8e1f0bee35bc05082091c3a137426981291a7252a46b58d69088647ac0b68323042504a6abf8e1f048e230441b812908a65304abf8e1f07f6082470e84dd09a6091c45b833d12ee22f449088c1106e17dc6b7803d081e0284082812b2c42070444983232bea0fb43c983d0867b01346ab8d511aaa35043618d70848f256c4ae8d54825355fc6b78e1f0412387426e840f020a0c8c2fb803d07f6013405085ad0b5e04ac09482190386091c6ab8d2b1aaa352c361895d0cba587c45b890b0f2e1e541218a45067a2902123c32312b600f408283fb12ee22dcb1080a1025205b409581c10412387426e82131c2a372404f83ed101252d41238dd88427110c05086c30426578a207c3230412387426984dd2afe387c6b780a11c5a35444ad88b7222e46741f694a50dda263c2ea800f066e215c9ab8daf291a375219ec4a30679084e39c912c8143028420782132afe387a109c62f081e02843ec82130f96080435e86d529fe03ea207c2091c3a137c6bf89bd1c520c2c6cb4263937e35b2050c0a1137a37ac1318d8f061626fc6ba4263936602844de8deb041238741318d8f0616137c6ba4263814216ac2d6840f1b96463c6f289bd1bd6376c6f4847f1c3e0134361840105ee357c4ae88b71ae236ec1d182630022004ca4d447f937a1f5c3e5876d014237ac2078dcb090218346f487930bae387c02685ab0b5a463c6f286c3080235bc6ed866108fe11ec8a388b71ae236ec1d1914b0a5f0084149447f820a17d402686c3080234c42d4859f0b5616bc2388ddf0cba11fc8a388b711762384485891d2c3a2a744e98aab154a1a14297873b2999198610485991c3912166c588b68903175c70f80a1041238742428d6f1bd2376c33085970142357c6ed8de9137a37ac70f85f5009a1f5c3e5876d0b5616b42078dcb231e379436184010b5e11c47788ddf0902197445f8855155e1bac5554661809a02842d585ad081e372c8c78de5137a37ac361840105ee082470e85a90b3a11ec8a388b71ae219846dd4485937a1832207c9c30606028420789bd1bd5103e4e1811d05b2082470e848529fe270c4a483031aae00bc4e28e1f06060b6412385ad0b5616bc7008d6b12fa0fec221848d294a1bb42ea85d70bb2003c008801308f2134421c8e151c5a383404f865d081d2716abf811d05b208242428e1c938726fc6bf448589ba12124e0c00f270926e66ab8e01087e3832050c9b9014226ce17b809687ff003c8c040a193720bdc70f91cf1ade0c244e080a1067a380421e81731182207c8df835f13660ffc6ab49c1937235bc1848e1f05ee26f470091bf1aae23444ad49b9841238744de84df137126fe10484df1c3926f610484dd1c3926e64dc8d9f061235b24dcc305060e361a4dac303243d262e22184a687ff00bc03e83ff131526ce6f589b31b0d26c68a388b7233a040c4d849b382ee355a4d8c6c526ae18048a3898d117a0daca0e49af935e00f40198d3a935f35dc0178d46935b0be472b49978c0a0c144cb49ab96d20db462049a787860b5a4d2c6230ca1268e28d8664934335246fa843f1a9d267e2ae8bba8ec3146c3b08664933716b42d7844b2bfd266630183012bed265636186c5132a36624b6c6c512d9265ea92930f29012656a5c8d8c9327)) (q (ReplayFast.packedGroup 6 0x143c56b4d2b859634964b883971a0114c66218b6b0a6231b2688c44f19e1342614e90649a033eac7798cf5853a41ea678c2c92caa033c16595970522558400c949d19e203ec11a8971072e126c8bc8c5320f628fc14e8e5a99e30b24acb828f052206e41ee95611983282ca734cbb98824a9c62d4cb1982a30245fa962718252fbe767829b1f292fb664692a718a12fa66138c6317fa589c6324a15809a285410a4be38126539c2d683a905192f761cc8a3a979314145d3c43108662e0e2ea9456837b299c0de829b29a92e065b08b6706de2dda5bdcc1f16f20dc46494b5b98d24a9c6214b4f985e31441b48c9296730a3c2ef866f09020a3c3ee85e702c61cda59bca9f0eee0f74312877707521062595c7b729aa0a745334b0196d631a463694dd18852bee18b958a95bb0c5c191835895b7003c96d4ad982d21cd4172835c95af187c39b413d846a04f48ff4777851e0a342ef8776943f519403f49c7a87e271c5c08b86938f271c99649ed943e27b456ac3071ef92b461108afa959f2b3c17e83091e992b3e7be8acd85f64152565c36b16011d2e3f0874a93af200c1ed92910f461ea44eb4ac98152537a563c1771d752b16587807518bd2b0e0918c1c94c31b44530420d83fe08340ce4aa987a22aa41e64ac1845e0f3255fc0a905252af661c877319192aee31f806f0b3e0f3255cc357129d2ade3f587e11a491e3630086052b663f7a3c4c3b10f121e323d1c6070da21c5209ec13d0f452ad60bb8126956705dc7bd49db93b6120238dc0d30e352ac633f933a94cb0f7424084a314c92abe339872c826f04dc0144aa78f9e2a9a3b4c7690fb92ab60c38a0b07521f72555d05f0e82428a554c31107612a7e3378a9e954f19cc52a4aa58f1e53da523c019148d2a8e0268438954345349674a9f87560a3a54ec3b107992a6e234886a95331b448de4a97816a2f3a4bbc7ff12ed2a5602684369527268413a45538aa6257a52ec7ab14b92a4652a8480951f1f3c1d38358951b0dfc37d876c950b0f3400a83c695073ec47cc83031e59299e5338e410886577253fc04d086529f61e083b714f7447412e8011298d0fc6516821487df0fbc1f84a7394e6114253cc35b06ba0c441cc4a4d9f5e29347ac4a738a1a56ea14ac72b06fe0a52538c7f50e41289e88e825d001e289a537d28b187529b65db93c3186929ae2d5827a94d3087c10d8b0a94cf3bfc78384411c7129963c485ee8e634cf439885ee94c715ac5e4407d9b5601f2530c6d909c91e363c685ee8ebb0a4c2ef875c94bf43ac3a090e694bb1ebc24049c7938e0dac6654a5b8d062e9a52cc6250869295e52b8f651ca210fc7b74a5794ae110c21e8e4a94af39242208f5a94ab1ccc39785ee94a7101c1f082870752057410a4a4f8cda1202526c2ff20711d762f387368ea31d443ae8480907308b441c4a4b9e163c0c21e8f1a949339ac72284431b89291e010816a948b0c047744a4382261392520c3a9078d1da61d482148eaf1d5c3b48480826307f41058131033928fe71b8eed087e3bba27dc06509f528f605280e494771c3c2934a398072284a51bd01f204928d601985f72a4506f672e8a35037a39b251ac43d087e39c2519c0b517ad28c60c1818f042928beaa08ef2945b13dc2284a2b902a45e2514c0192b51289e2ea827a8c5718acb264a2584f61f0436982149447140c9674a218f9e1f143b645c38066013c2e14a1f93da3cca2e1c07b231a20642e1946e943b05ac10a47b98f72167a50cc15d106d285627b8432942717dc9c04a0d809e185ca334a0b830e065c10a4a09845e06c40f0411b840a082c08d4a078dba1eca501c78713bd27ce1b48c1c93e30f44a83833493df1e1c2a749ed860a0c247ea403b8c0600ec9fa49e58d86506a4f1c66105e12786973964f0c3e194a212c3c9084a0f324e9c9d313c23c3c14b902293c30a6414e8ede93bf19b423c473ba8aa1cea4eec51d0129276e3c3847e80df0f74037848093b306dc23580ae93af0f6c40186f293ab275418282f91e9927567aa82ff2065274e7648fc505363e3a4e8cf931d9a0a6c7eb49cf8a3a19524e6c56b0aba2f724e5c1b9036a00a227dc4fb26c927260558476938f0d9c1b98ccc938b2d6c91249c38e8a03ea4dfc1fd261126f61ef816104290aa634682a88b5f08bc2d74131826204f406f49b9a3d2126a4dac6052a4926ce06f82c2935f0ac4b2a49a180c6017c10a499b8bea44524cac6012455263e181935691e723cc8db801692ff038c8fa43f187b60d2c1a483f112fb02a410a49778e563e8a4bad4fb19ea1a0c684455388ea11cc3368552924b43ec6048c1d06d23032026c04d124923ee026936a8c4b01343124719809a1c62157c04d055d069602681a4919f01347bf4893809a535a42ac04d2cd120e60269148906f0134b4143f1809a0fc2409c04d2271062602681888fbb0134ad247d9809a59223ebc04d21ed1f2e0268db68f6b01343da46d9809a1b62368c04d0da11d3602693b28e7701349364721809a3eca06ac04d01a91bce0268f828dcf01348dd46df809a456a330c04d0dbd16be02693b8822701340894389809a0e222d6c04d248d0b0602682c08b5701348ec45a9809a46822cfc04d0dcd1296026874c894701348b4410d809a0432240c04d0fb90856026821488ff013436c94ae88bf) (q (ReplayFast.packedGroup 6 0x472416582c90d52382c5ea87d501ce114430a86c91046354445d88f59ace582a45dc5f311763bfc76a8d6f1c7522ee2f9829b1cda22ec7f148239c16114430a86c901ce208c78d8f03146a38f2411c0e70536208a45dc02d1419208e737911b1ad64092364c27f2caa55849ae849b22f203ec00a823b11e918562288e0b0d9218544e946c99c16039c364841b148e28d454046c988a2382c30ad6551a79027e04f8511059201e435e86970faa0b2c30a83151a9e208c1af876d15f5185600e8511013e03dc03c86bd0d2a1f6c16486a90c2a10ec6604185807e512204fc09f0a2a027c28882c900f21af434b86950fb61f548e482cb030a2ab436494ff11751b2628880f70d7a1a543ed82c90d912ab600e8511059201e435e87db0d2a027c07b86c98a2633020c2cd7304a21b2204fc09f0a2201e435e8185155a00720c2c511059201e435e8695013e2c040c291c9059609fcb2a849b22f2146447a4b018fb635cc556c31529fe20fa523cbef13ff0a6414e8ee4813f144416482cb239201e435e81850d2e027ca7f87db0faa2ab407b80f913fe22ee69988bb237d27fe8df87db0faa09fcb2a95a9093645e4054821511ea022c18b958b0a02291a47accf3160233b204fc6a90a220b2416591c900f21af43ed81850faa2ab46ac8ce71ad24f64073849b013d061628882c900f21af434a801501ee03e416586a9030a46fc3ea906d003a1f6cad480110a322f8a0c2c7db002a46fc6b988f50faa061469d93d91935061647a80f701f21f541cc8391011606144de89ff06ba06b41d28a84993735d4b2a8279269e326a6bac49b193634026b9c0f70876330400e4d71946a3eea00fc01f0a4d35be0198a0c953b0c5c54e4d6d8da605741cb43eb98aa2fec6208c5b07d63182092c31b024935ae2f9952295830e8c56087dc97c71da40c28be29a63272c1e640798a220b2416591c90f8e1f343fb87fd10022ab43548d5900f234c47e984fd88a22f546b5912309fa34f26b5c4511ada581c83d4d6795ba0ffa698caad0c2a05c42ea882315f746fc1af88bb95f622ea411d4ff20f501e628882c9059647243e387cd0fee1ff44008aad0d52208c5ea84511ace59546b580791ae234c46b78eee9a630a6c6b7900a80f3359cb2a845117aa039c03c8d711ade34c477c8a351dd935c61af96071adb0d6c1ac831707fd01e6b2a845117aa039c6b680791adf448c27ec3230dda52949d783c90022175c50484fd08e901e614d8e6920223bec69a80510be6250403c88b702da202ca8e942a9adb0a6c1af960706b20c7c6b643ff84ba44742ea83fe9adb39bc8c890252236548a6b5c51105920b2c8e487fd10021f1c3e68aad1046359c6b4d6550039359e2288d3c99370d7c45d92e72c01208e28882c9059647243e687fd10021f1c55688229603326c66a8cf907d74cd48c383ea9047208cb2a801d237e05c4a7f83170baa562c69988bbac0e022c4a74823893645e4231cb010116314a04fcecb1f6a3f2401c84110cba027c45b88c1117644bc411891d08c602f43428529038215942ce8fce9abf57f4a8d90bf1d4e548c8734d599a76094430ac01d1e3a42fc85090e72caa45fc30a8a389aaf11e42a384a09a770a74128801d1a763c0c78d96550c2a00fc8bf8a12955b2ab43644d55815606dc23c4d4fa17e428421e90e68d93382c07b8e0302e217542eb92e30d92353a6a8cf0d05364082364c249008610eca7f86c92ab2253c50581870f0259e26a7c043237e126c8bc832308761b2474e4cc196560a42556c251003a59545564b2b81523302556c2511656126c8bc80f901ee0944595801d08762ab4a738be30a4e5804148800f2ab2177c8c08d4baa960e624b7c02f12dd352630294f09a8300ec7bd4d2b85b629d255dc3d1079a0c4455245318f520f32288c2cb0d721aec298864b0c7e191469591850a2227fc6a09121002235243a98813140634fc55d4d498a62192c69e85119a56461428885310c8a192c35d86b9059635041249121001e1d4c55d8d3f293a545ca88829b1e06294471e4d478cda1e426a0c511003934f624d917918a534ae28885310c8a05c400e451185921ae435d85312caa033c28891851a5534ee7df829d1e1534ae12686450c7e1d4c4098a6517d319bc1474511acaa192c35d86b9093645e4629965522f2126c325863f049a19143a98a65051e0a3433794e70e4214445f44531859234ac04b9121001e004496d8d3b0a6255fc8ed8bd5012e0c5c1aa4d3ba3b62f54124957f027914c62988d39859625c41cb8d329a6b3c4c8324d33a01e3bcc14d907a9a6339a4743829b1c6d34ae298801c99e30f7c2f78a550cc2562a59cc971072e09e2298c2c90a6250cc35d912100220a4425185e7012e476c5ea800f1cb233c459c959699e30b941dd83b9275e0d5259cc50115ad14c66788531046a03ec90e851b2b2d2b666598799195114c66788bd516720f7c1649655019e093435d86b9059618bc56c86410c8e126c8bc8d2b04761f7453287170a6134aeb2a849b22f2580413f8bdc9a231b147ea4bdd988631a463190f317f92b66acb828f0522558400c80fb1cb208ec5ee8ad90a4d33c659c82c901f203dc678808b137a565c9a64cf18592113cacb94e8967333c46888d2b230a191c320824d0d761ae41648235167203ec532921d0bce) (ReplayFast.packedGroup 6 0x15a45f04d259a4a31326abc7bd26412a461ef8a909aa34edc5154d47a152595c240426f80aa186c88b826e9a7b1cac3a149b98bbe175c2f389b89a632dd46988c4c9a77177c2eb865093df4edc40a441d883a1282266c4cd13dd34e63b88b70932326445df4d3186e6323a692c639189d347e8da85aa80df1ff403742478612091a4d8c303136122262af888881470ff405147b5845a1ed2479c03d11e525ee2b4897a90fb158443e4ab78ada3dda3fcc7e9156d15e63fc85789a170c5c1d185d90bae56c414945ab84ca16aa682c2431ac12136300962487af0f5c4264743aafa1d0a51ad56f146933de00891f281cb4e4c0724a2b88f628aa20ec41d093533be1be92e699db27b4a024ccd9aae126a665c49b08f232be2be84a0930b00444c24a6d94da31a2655c35b0ed629e25bfc363184d1d2e60e8b7f196e32b4657874b195533066088c4306de31b2654c3731765328e2ef80192301326e6258c8b06e62dca610cd0b19be557c5cb49ab9356303a5eed4e117b91e9eabe87a693e72fbc6108ca313e632a2610cc21199a55ac6714c2186de0d946654bef9a2a32cc1b78cde97c741ec82f848920ed2f769168b86931326246344bc9822a08524e2cbfd18d231bc63189c5176d29b65368c6e975f1ff43b64369986230841b48c3c971f1c343824a43836e00a42ce8a42970708945c34b398ace1f9492b956696031f949fc47318e62120257dc7bb0b510c76022831d223909d613b8b8304e92b0619a83bb05e92abe0558472955b26848c04aa38a4e135ca4145af87a216bc1e44a8d845e03ea543c4950d791a5e3e78aae836b06d43a340058d7a1a5434b8004950328a49734a47937a53b48fc4a1f907e1af22e3c22f0b8d287626e84a0939b1f0469846fb8ffa1af434a86970df620fa2d5cdad0b55128e2ef85e70e6e128a4e4c625152923d650483c88db3120436c89731a8d053e0a789cd17c2157c68248d5847603ea411c203015e1b4a307c0210156183a3edc373299d06ee0dd81b90f211dde1ef86d30052085408a835c8e3706dc4e446c997aa47fa06ac22f230a2f5496580fb01aa1c6a1f2c15107c919365b98c4b06ce30a230ad2cb230a465c551460f8b5a2872175c73502d24534abe85ef150e0bac1e44511803210e2287cef52b423b9a27eccef19ee2e3c66a811f82a6047a1f5d0e708864282165c70327810b2628d9606819f2f045d78369176501e63e687db0d79002e03c851100161ff435e860f0a22002c3fe86bd0d2e1a548ea8a29059201e4067801d0c2a1db450f8a731c2104f63268f88819f56a400c95bb0a1a3842005c00b019e04f48cc851b179201e209ec0cf001601e40b880430116175468f40cf8016007411a807905925954067813d230a1b2428788d4827b0b24b2a80cf00f2022c27e83dd0eed002e2888a29059201e435182cb07d604f400583990626208c1ae413d87d604f42888a29059201e435182cb20f6253c1ad882397aa019441148bb80ba208e226925c87d7007428882cb07d60e5c51482c900f21a8c4118bd514f1208e16583eb072e0f7c45d807887d7144451482c900f21a8c47a870f06b62f5403284950d7a20042268526827b1444514807907d604f441187fd23aa1af434a86970c2a1db45238519174d291e2868435143f003c37646158492182c37d825c827b18541f58079233204f428d8ba6827b08d430a8bd507d601e49659185009a03ec069813d2332143c21a85d5294904f612491ff027a36ca411c61517aa0fac2888a29059201e435182cb143e208a514c7c72929287e1ad835d06260e62411cd3907d601e41649655019e25c42ee88230871177600780190bba097a4b8c5d50bbe567c12f48d5a596461454680fa904714041f58511059259548bc849b019e50cc13f8615230a092403c82cb0d9208ec11a88230ffa235435e8a2914b1208eb008bdc8c2b0fac03c817100861754ad643eb803a0fac34c8079059256a400c8e112b76143430a82c907d61a54ab080fb046a01e4acc8bd50faa1a8c165882291eb25c4680461587d601e4307c44d15a50fae28880790d52039c35e87c70f9a1ff430a88f517aa4b2c1f58e33148e17cc540816d233208d450f804d0c1e569c20c4a81859201e435182cb14f22ce21f5c8f50c2a144435e88010ffa1fdc3e687c7059201e41659655019e0facb2a827f25962f54351849b22f22a04560835d072e08d40c4850f151b013490e85df08712a061ad961b17b90fae13f83ea946b0f341e882e5076123d600e80790a221af43e688bb889a13f230ac5110d7a185400e8bd50876144435e87fd0f9a1f1c16480790d460b2cb2a80cf0eee1b2411a88239a4a0d6cb3f835c8d934b2c07d84190bbe487230ac43b0f9a007427ec07900ba03dc07c82c92caa033c9c784330bbe027e14880a92256539a03cc51100f21af434b86950faa472416582c90d52039c04f8bd50c2a535436484fd21923c3c74d9091005a17dc50688f51ff513f6a6a82490faa039c411960b07fe005454684fc9047439c4118f09146a390a411cea7104617dc2fa81072165208e0168a0d1ffd1b26288809f0c2a535403c86bd05921aa407386c921923c3c74d8fc513a600b42fc95a9141a0064afd8ffa8d93144404f86150d52039ca6a8d5f1fb635c47324615813e144403c86bd0d2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d2c5af8ab715c1119e0058dbb08ce114c4e28de5158e45ca233c00b22f2119c553c3571bad119e35c800b080e45e45538dd681a31404323825d0896190435d86b90876002c20384a109364d3c657855908a633fc068897f08ce0a9c67883b307c212147988b091782322c9128c9296130dac5be8c28890b2de45a5922516e5034624d845309421564657934f0c8e097418b912100220b3432086bb0d72002c2038d15199612142f382c7076637dc1aa814d1b763cc406883e116fa4c9c64943e191fa0f844778c8725d630fa1f0c8fd11fe23bc42283e1259230dcaa68b0895d7086c5754adf8452087c56f4ae996aa2e745748b972d522e42536c9ef22f23764b0046f7882a112c35d86b900161bdc5c0894f19360a9c4bf8a6d2c0237349538b671b26313a55ec6830ee62ce2536c4070c82191c1448a6d0586473424d4a6d841632ac97487cf295a0f3237bc6f7003903466008abd18722ef463881a101a11bde35c844b058e595425984151456126c5b59639078209fc1df83b314d910563238d0104ba448401580110896041c18b8e45054e25fc20a8d32890b4ba44ef86f6882b3bec68a881520f6417c7f6919320d241f4819906f082a0fec121861b0d8a1212722c6471a0209746ec8d329c87263cad08f569c7738ec82f4e4188120d5271dce571f55267e2b5899e8c77474c31d4bc995160d825b1cb63179138de6208c0f06de317a1b0c361281d2d4600d8b509c671c2c9af4e2fa2f2584a716c70b079d38a658280b517693896a1983b326b9387e33787909c3b0b1c6ec935c9c33317433f8c609c2b16ac5564e119f361bca707d1cd22f1383606b88d48c53397c3144e0990024b72671cce32065381e0a0813f14a60f3a702c271054d38061fa8a9f0901309662f8c2506ca303a6fbc5ef15ae293a29cc539161d2a563108a949beb0c64a5a428b85160b0a6f7c6a5226a038c9a14ded818a494a6f5c4b901c24b6a6f4c29d1de518a638784311d1218a41ad4de5817602e45774de391be4f4443480b9284d377e3528dd28e531ca421b4ddb86ae13ec1aa4dd9858e0ecca194dc99b922da26ebcdbb1bab31b41b58c269b8f371c1614dd381c60b0a6e6cae1161e0dcc5814dcb976a2c1462d8c61274e31526e4cc2506d6317a6c9cd931889371e387820b23121ccc1ad4dc5967602d45ef4ab785022ada651c2b1054e0ecc1478ca3051936ee5b98ae116962de4b548b6c9b6f0ac49a94b51803206fc4d04b4d96a24af45a64daf8c120c5c6d6ca5506ad36ae15382d701ae0b0a6d4d58b0c31250e76889431f2d33962fb85fd210d2e665cc867f17392ea633f8ba8953b339467046f7953a0a9c10282c285eb27dc17a46f1875a06fa2e2c6f70b8a1bc26d2c60923e1368e33f87e30d4105264578929259904de0a481369b43043c46c4d9f858e1a8a6c9cfa901725a6a6bac3b71815359e33f82250fd615ac296954924b2240c3a087bd28812d8e6b38b7706ca2d8a6b3c3711acd0d86b3a83609a970ad4ad44ce3a0fa0c047d54cdd8f4213025ddc9a125b52e8696d801b2c75176e2ed8c0e859b0f6c1664b9b876a0b145b292bd16bd2e4e05a8d36970f35d462f44fd8ffe13f2328c6210ca1176e5b48363184913f63fe82d688c727dc17943e7a9e64efa1f0cbb117862eec5de855d25d5047ea7f811e859f33342d6411f823e0b361f082a79b260b320ccd1cd226d047e5d08399072e118c04a800b06be0c4408f87351b3e352a08fc09500160b3c07b94e700d6149c6c78da1276e44dc3528417286e4b3c16193e11f3606640a686250aea1f7c8948d6f023e13f41f38ce319ba0a9c5c343e79f3a0f9c5cd8b93115a24fc2ed4da19b4636848944da3812a002c32a8d989b430254005865529ce15d423991791b3335bc6ca4d6da09240fc21e90509a2b26e46654cf7875200724efc4a1093615144ef4cd59e0e3ee414e90ae9743118c04a800b059e539c00e8f9b056a1d5a2bdccf30f323352231c501089e118a144c2e514ca1f3c52a828928da0e32231c4630af60b3251ac6bd23aa42a22bdcd6d25ba1fdc3ef9059145215ec22693b70a320e5c2318cf706be34545d09179145611cc51a858122512e860358ba1254e4cfc5ee4d15893611342318cf7276e332c338801c974334545d08c209adb0b5c231cd9908c6002c22682cf276e35b440a801c9adb002c1678519072e0c44044808501f203dc25092e90b2a35b2231c519093645e42314d9f83ca0072231c43b0a26118a6cacfd11e360a748734d6d880e36541e689cd050e35b410a4d119a223e7a6ccc5190731365e1d583c89b2b101c1e689cd076208543e883490585361e6c382d69b27002c1674d8f8b1212826c6c6a52b75362e0cc91369b0f4b7416642a181760a82215c42b08ce17ba6c1c1dd03b208526c0c3df13ee4e526bfc7d5154d35e62ea922697933074604836b16c11a9e17986a70f9527de0888bc8933b285c4ce837313ed34362269482823f34646708b99023e34326bbd63916d50d865b1836116cd35d6607837116d135ce52784709ae33034a708c189adf314c635863918d935ae52784769acf0d8c61646698cd219b42d4962c9ac33ed4b188eca9abf1fd43b64a4f8cd2293a6acc9df1c261c825c0cb811ab20dccac64d59ace2313a538ca71071d27be4f7965497c3) (ReplayFast.packedGroup 6 0x1ca426f912903fd1ca60ce91e7263a26fc1068163152a12e400e8d01145627ca299c005051e10540c78329028214ca34ac0a512f914ce35c819d23ce44cc4df820d02c62a5425c801d1a0228acb0d4329800a1ae420a85330c12448419486530022565c4df86210972332a299c49b003a063c00294452caa19c48e682b30a232b245298a31008d04c609882c283ff27cc68041d385323d0a0c7c005045a07f420a828f0d720a9cb2582c3031e0f1c1e894b50dbe47e42828ad6831f1ae40fe828f054e0b0c002818f082a08b40ff86bb0a22074c30491210ca6004470841d383a6473424d8531a2f22d6a288d2910de60eac298428f800a0b1c20a9597051e47e44f0955308df182400e428f882a565c2378005046e0b1c1ed86b9051e025c4eb85330306144400e4533812e08dc1ed819d23ce26fc0b18a95097230946768cb0851f1054b259597000a08dc16383db0d720f041df83b3051e14140a08ad723ce26fc3738a950f2212e4657800b003a041c4b991790a651446ab0876888df001416384152b2e11bc8fc89e12aa6182413c446f882a592c00282c707b61ae42828ad71c0234ca20ec13b2712067220ac51b00090fc608787ca87c310ec82c91d500f21d3470540058e960012195c3dd27da35ca002c00507c20fc420a843b10d620048ea807914b2382c00c8629146a45e419544158876200424d91d5145201e452c8a4f003210721f8c86b07c20014400800b1c121af45148d870d2a08f41f8835706b6554c1018415170e0c5c00e43f1800a20041f0800b1b0e08f403c872910d60cac1f88dc8865737545b5426b88de1442064c32b019209aa20ac8010a0e01e420a486b938a0f861f0874b8a2a00121f0c00507c21ca428984ff2b2e1ae416682a70e9645e48948d5d1b7e16fc54a8d508e9731b46218b6b18a6504c63247299b1e00121f0c0050a2a00141f08801047a170426e84df012e1ae4163851309fe4ae4940801d2b2e025c3179655243a554c8bc886b1aee373c3a543e1800a145400283b310020f0411e85c1058e0f6c203851309fe15d4acb964b051e1e443738ad71b5e0072068c7270e51001606883e10ffa287c06883e10ffa101c002481b94662cd23d2c3af1c3d1bee20386fa8e6337945db80b5160d167e3fe840700de1f2a242c07516cd0f8606887530d721ff420382cd09020f8415384851516094c330820303f6082c3d2866f0711121606883e1054e1ae43fe8753059a120420386450c7e12142cf912100223e6c6e989df140638ba2cfc3e101a212143a98645080e1ae431f82cd0b3e01bc1e692e9003a383cb0944858ffa1ae43a982cd0902340489080111f3634ca1f0c0d10d72101c3a9806f0ffa0b3424082c717d20f8404b801c87c31cc406886b9080e1d4c03787fd059a1204322863f0f0e167c3af83bf12e24484b11831700260f842ce881a87c31d7c325800b08f6128424d855908a628fc1f084851e622a9c03a8a6c954f2c2c9938b1094db39347458ea914c326c473c4a3f80160f845828c5b18c228ee114932692e3034435c84070ea601bc3fe82cd09020b1c5f4801c9037140c530938c8e630b1c06886b90ffa1d4c1668481153e34ca396ca2b2c011bde5818535a9c22c2a213c81b084d117e05a853517a62d4c1b58bda81a3117c39880d11476253a22fc0d114da1cc451f82c70a4e1c3c553845f10062d8c1df83db001628a452c86bd23aa006434a847522f21bda22fc527080e1ae4acb964b0c12448439685ef002218844b8845f08ee11d4a8f929888bf002c8bc8b6b2a2e544414d845f1c792a9e068852710060f6c51f8a6d154e2ade52c849b0d7a475465780191c252a9e20386b92b2e592c30491210e5a17bc0088621154d28fe06887310a4e1c3c6e4432ba0c60cac73f4731938a29b406895970c12101cb2585ef0c42149c3968efb0d761ae416691210e6200445538c5320f628fc14d8f9b201d2a9e2508ccb09a64a62536c0d11a0229b4293870f129e200c5538dc888bf01d422f4aa7859a1af452c80191a96007252cd0591c16475452c4a6d9a020344acb85270e1e2d8c4a782c707660a3c00e49c58d5257b477d89c49047137c78c47c98b2e38aa24ac20b1045034624a8aa714da034400587c908a1125677d8494954f29b424a80d11df628a4553917894db125406883db07ea0fcc1f8c47b145244a48bc91d51ae6351c2a383f088cf08a42334495892a03440058451156e29b43e4cd87054e253c3e48dc6956f0344514849514da580424d8aa7a39a0e8c55c4a6d81a210ec516c6a9138b41e482f8fed2af63bca299cc63160e31a45db96a918dd12561f983f5058e0f6c068800b1452475407284950a6600746bb83bf0def0f045749639062e2a9a299c6bd0d2a2b242998a2d082912566998e1d1a01119e2da916d11fa336c5c48c9687e3105405383f081cb1af434a849b01ca02ac66640e588a201e40058415009a28b4072821488bf2b2c58744158d7a1144026849481a3191c37b825d062e105422586b901a2117c9748a6d1389034632386f704ba0c5c20a844b0d7203445368467138b253c72082a688cf112c20a86f70c8e097453683172c46002c16383c10766119c8fa80bf04160d544e28ab7178231b46458b0f274a324a55bc36b1596309c61480cd17ed27165b58b7916ca)) (q (ReplayFast.packedGroup 6 0x26cc1a8854a8233050428283e9023213923ced2cb078e101c0da46f183361bc23c5c547155d1dde96782c31bbe56ba3bac60110211bc611a960914691b8e16682148c830fb415282a68a9f2f442b48cc6899f02a43784349a7da4734149878b0a9d0a8607d80d7054d0a2634182a083733f444ff90e682330464127918f046a133c4b08746836b06e40da423f84322baa03cc5190a3644b411f851306be4ba414480790896264c35d86b9054e25fc1a4912913110d261af85810c820f7c6b9847308e20d2c06d40798a360a2428c897108a201e4514823f25d2051c289850113260a9c34d83491c560c8c53c84b1abb200721a4c35f0b02190437184b113520d246c146e3a42e11cc06d84708c8345e44c44289877e08fe14486bb064a146c14488030a3225c422887f70f8a1f1c2808407047e1284657849b09a60c8c3068311079a1b8c2159217297e56044c9423f8a360a24401851912e21144289823f0fee1f343e287c7080e0c8c18883cd008e1904153877507520acc6518287009a1dda3bac3cd1552560410281b900ce28b2320c2891006264a2cec117037e151c2724289864a167451f86470c82101c9a784a109a60fb44c98775054e0a241e647758e0a0ba43ba459d947e191c22595890a260d7c20383ed13260c8c18880470b3a2622144ca6506960a222cec3df225245e4269879d13de0a9c2ce811b0696297251fd2dd146b0fb415349e3a03a0274784430b9d963c7c1858eba87bb0f744f1459d957616724b5c9d51e660bec7cf43e192d60f824bccbe7146a347213ec5ab04f925ae4bc896b0ab63312108c21104122f945f8856117d528f693c8c42946b2f9c5f985691a4d28ce2b3856d179925ee15d8a3c82370b0c08d89b291331144351800486ef22641bb43eb8c120faa2e6c7e30b9908464bd82108dff0dfc69e428b8b621bfa06dc0db05150afe33582be945b07e4521409faac2027a512c24b144909a618182688aa711ec2a94a1f8436497a420c5a310811a5e3ea869687cb0294595436786ce0f9250acc850abe322a501cd4b0199037635280dd106510b649085c481bb10b406e49f3933216ea4f0c0111a59275e6a58480826b051409a8028938b0f0416b49bf892a0d62066c0cd090126a66c58dde9333089456f42bf857e55824bec74113351cbe2f0872f2b151ede555909e8423343c3db41fd83fa08424b8c28f072d02be0d780ae92cb2bcc2b48b2481c344dc35180e0924b076c0ea85ac911b451c7c644b9840a12e46aa486b868e0e9c24040dd81ba12e21eec3dd05d920ce01480dd1535206e6d88a7e882b013420a47f9887a39da3eccf5f1ef2110c72647b79a2e158c69047b592e646d23a6cc93191615ac5e040e1896a12cc07095fa8e9751c442b47298d1a244237fc7f90fca1fbc69440dd81ba22322bdd0e92146110c754454b93ee1f6229cc833072114be346868b17fd06060c082148947005c30093b4886724844cc440187f6100484d4121a46e048220ecd1f2301105628f850908650f864b58cc6875f06cc2a84117822e152a1bdc0b701dd0da601c8eca85934edc8828dde851f0df41bd811e83af04ec8eb416384e205843da91d682730c2474890cb2126110485840cd8cde0ebc29787d8800b033428e8004825f1ae403740cd819a04bc1e1841c825f0014066813b000a0334116931d094604e44928005019a058c09791d7087608340af880314b104e600280cd045a0efc1dc84a3263a145c09c8005019a0efc116828f263a586a097c0cd000a04ec0974139abbe04e45a7412f825e0014066822d23ce0782097c41507c20014066822d054e0b34097931d059104e655e8368825f04bc09c81d701be28c220ac41507c215640b180050016361c77d88010a3615ea20ac005051e03321f0c005019a077c2c383bf0e96128a108c20504222722066c6ff0a72058c0028a81082a0334b0383e0819b0f84066800507821ca43a5c51b18491ca68fc92e70e5e36842c3463b809e185c31d46ff819a107615387f702c64b721f0c1631df628b2066c163000a033420e850b10020f8220ec6ff09460014153869b07a20f3409883a323f2107237fc0cd0a7310ec0b180051006475429c40cd800a145c06640e5968602d45f240cd819a105465d40cd81ca002c1638415160a316c62f8c53019a2fea072cd8f01c914e611b82c707b614e470e825b037a479c4df8a148a7314e43948b371b22106c22189a90dfd1ca6a6a829d0f6d14e65338b371b22106c2218ecf1dca0a64792453384522592288c81b22da3712072c4a302c6001451492e701ca144420ec00b019e14e45a780b50839144603c851081cb00140b18a2925ce128c07284152c0d0396005823710060b1c8ea80e51c52372a288c43b10062ada251c1631389119e19683d0883b033c29c95df004a25940f685e8865331046308c5b039a2c12147c22d083907fe52a92e6831f4bec6234163800a145c35d86b9000a0a3c20a81630c12448404b8011054e0b34acb865302621bcc1d5829282c70ca40c78415051e001429981ff0276002c35c86bb033a479c98e89bf041a07840b18a950ab2166425c83c909460074680851104fe28ac576846717dd07fe2998329031e105414786b9000a1ca40ff92e70f9e137c270915907a107fe00286b9051e10540c783290a66) (ReplayFast.packedGroup 6 0x4b1c2218a6327fd028e275814d0e3a1fac2da8901127e232c22284470c6e01ac0ab95f502f6075a038c71d0fd6083408284bd038205b40018759117a20c444b882f1822020c57f8229161216d4481882911fe234c480893f11ce24242d089eb13ce13c421081732216305c0b180b92222124c0788071014505ce0e0816d041a000c41788e102e645042644173983e30440418aff04522c242da890111ce1c74278841f08421fac1068105038205b40018759117a20c444b882f11fe234c49f89090b4227ac4f384bf02c61324374890b08b219dc2484163881605cc4048749018206a41ba885082af16d448088e711fa23bc12084bf0ee2232c0f581f309d614f4420844508b21844485408f838205b410680030eb221744178c1101062bfc28b8c1904522c242da890111ce04ec116843b011e055c26a84ef2149055e0408505182a147460e81c102da000c3ac885d105e467488b813b045a020c4f484e5215a12f401d870916b23edc6048a75131e3fd482083432736058c2a9408f8a0a305428e8c1d0e3a020c57f82290b6a240449f88e713d6279c2059481011e055c272408f8fd6305421d86e527fe23b421e835f25f6302498e808f11863f02106c13b01062bfc28b851d0a0a306460e8c150fd6524438e890111ce24fc106835f03361d243178a57082e4bec60483811ae10836608808315fe145c60c851d183a524448088e70a0a305438e87eb161208340359110841b04ec116843b03ae4c7410691e7029a13c420b8a570caa2aac00244ef8276304458484ef09ba3d8a277c6e5097a30440418aff04522c242da88ff11a6240449f88fd0b4205b40e089eb13ce000c082882f1062238444b84c90e06442c60e8c170fd613b426393ff11da1c74319863706ea242c3bc8459121a196c24844ed897e141460a44c9838205b4001882f020a30440418aff161208a460f84c90d9613b2264c8e109921dc4276c6831601055e25e84ef09da07c40ab8159087e5944a8a4b098ace307c1e192a718190e561cb83c107292bb6087824f0106270c0ed8b9495d700840088287136510b68a38309085a22f2189c3130686289a55ac30515692ba621d8e5495cf19548fe800495bf0c244c64acb8c0600c4a2e4ac78e56357a55ec383054d024e1bf8dfa8123024404180928ca318243284abb941651ca55cd1d128a12ade3e388030a712aae4d0910095531c3c35195ce954f30c4a708c38953b002c8fe8a9b812a0012542c075160d2a0656481e094ff28843d94a6d8c52520a0dfc3b3037d299e66f80bb17b1299611491088287050c02345eb840a06c42f541758bb217540ba4a63807a180490d4a5b8086453a52cc4070eaa2bec03783c894a73e6c9e04079801601e2523c08305ad290ea5393b682430dcc0904a3f844201d43f6837329624aa2519d51915cd28b651687ef1ccd28b664487e9191528566848eec87bf0f6c1ef894e9417020c005844f0caa539c3a9876523b62816166801d13af3e6c4eb436d98862dac1b68c1093ff0fb408f496997922e0248ecf411eb20a6c75c422b8456337c1118b96845708ac5c14883a22e25a2377c7110b651a162fd8883110a467448e85d312621a1431886ee919f443c07744898912260241bc481068e233a0aec24d02ba0a4c14880df106d27be181938293ab0ac4651935c80cb13dc03249938336047a4c8c0130036024210dc21b0b9925fe2b29320831f063c6114345953a1a0c1a24971a39a127a493d41318f5204603d91d129151f3673c9051088640fa3d2c7bf29f91e767ff8ea722be3f4a3c6c4350a0e10e20b5cfd521d60a7478f406580ca05aa3c0d0e31e320a747e743458d0233aa0d6c345035a08523a3d62f1a3a19fc68c47458106002c52d808300162e6238dc0512c7d1bc633087a509011b6e30b826c8c7b532c31e46c9853a3ffa0c0c1d5030117ae55f82c2819f033c3cc4553a63a479c549454f942a2f022a6c54d18a5095619c825487d302ac1f485ea8a9b31b46358c65124e318a164c991176906660cc82c88a97175c56444cf8f1a465225cc24b00ce00a2224d02905323f521f4c54d08ed0eb620d8d91088606e2123d2a717ad06b605483ad2932118a043d1291409020e04382cd01ee020c50584070359021e041813b010d08d61c091f925ce1b6c52341b5a1e206d485885fb215d06d62f985f52165060e21f8f6a82830504519854e828332dc5318cb2827f00cca2f41338afa11ac24f411593aa1122041c115010603dc08cc2cd141504560418235022a0b34043813f0266060c26f84d7146236c406987450aa6281208acd43010d022e184944e810f1bc436440838a2e1bc408c81410a0a002c965808b0a3a195408a8317065e0bdc1248087010605b412f85d50bae50dc56482470e3645e46b781b507d2133c82842478de21414045808704be1754a1b85d700160924041816d08f64d3c250849b0ab202ac25c87470d0e57e407e8246899f43a44d88f7887d3444c88f829b2035091e32a81b5048e427c874898d1ef1091e32a82471c3231746bd8c5a848f3e346b68dff048e26c47f941b5a0fa3d54aac905f042640ca08cd2cb237e045608a8207040a080c11a82c50ed2007208ac6f10f3a4b2c0438083040e08141018235054e101c0da8781139a2a1438883e9023204543d78a5d099e))) (q (q (ReplayFast.packedGroup 6 0x2c0a593e30ab20efc5df80af1755052e1df8bbc81e3002c058801502960f042898a2d058a0f6c07c80f7010a0224280839b06d60d7c0b18a1b192230bc6468c7f180e03c4945871d0d1a00a463795bd190e06dc4ec846b0afa2fa42aa41638ee606840b18c89180614b4452931882c7359c33f8c0118f21a342d2871d01d9052e2898083002a02c4162837117ea002cb358219183216446b38d77269e2dea058c083002a0b1400580b10382052c1cd81732cd63014346817b16f6144c645884f02c505ee3c983ce82e7052c058821903820054162800b0782323c6028c930d1a19fc0b987e303ea4ae43a641738cfe1f8c0e08173015e255405d8c9c82e715649f18978829702c4041801507b603e407b80850112052c60e8a17187a272c10a814d02e60edc5bd4173824608640358179107a240491281598a26322a0a5c015076630f206ed01701b903c601082e702ca354c3a187c708390376014883308d212549ba40b1802a02c461e83b5178102c600a82c50016285c6478c0517821a341e18c930fc602bc2ac93e319160efc112883b0aba58e42e38c84815f1a3433f81f4811f0efc00ac0830112021407b80f90a320054078899d1702002c698894f07be0d7c0478b67015e2dbc39a914d02d21d0c16c821512c2067c3e08b7116961df495993b1073d02be00580830a3234c40478b770fd22d9c044808501ee03e400a80f1133a253c1ef85a50e3a0a9c1588273015e00a43698a251aa62d2c5b892b30efa07bc45881592c0224142c7814b193502be5b38b7701622d2c057845301ba2de433f80ed0d162db423692c116e23514b0040dd878a2e02058c02116ee1fa45b3821d256622a40588b6d226e11b406e8b7103de5802058cb6716ee1fa41ea868b118a2434b00877d13b22dc2047c083054e14640478c4f0112021407b80f9002a03c40058d31016207a4112821919362ecc2c98c51089a141c33f93b7188e311438e868b01d902c600a80830016079428c8d31011e313c3f489f913ea022404280f701f203c41ea899d17020bdc4a7833702e605343698169092a311c22985a50e3a02c4b0089d908d2312462281ab0efa1a2c4ab8911113a23c447583a1073e14fca2c820f0506568421188850cae19ec2e940b18a32023c6278083129e05cc0b48c470e3a169400a800b03ca2674044849508a61b4c04280f701f203c4698868102f631242368c4501621a2c2bc80ed18a105ee62787e903561df42898c9b0ab614f20b9c083054e14640478089010a03dc07c801501e20e6c4ce83df042a067c0db87c118922ecc0b996010176158c0e7884311de11349db8a3c82e7020c044808501ee03e428c808f133a0f7c10a87c11766313c0058d310a26326c6b3934f18a1023e0418089010a03dc07c8519002a03c41ea899d001634c44a7835f06e61fc4047819f040606dc3e08c851782168c3be92b3115a22a4473889b073e0b648a6835918fa1c5c3998153121a4b8c3458a4318e9023e1b980830a32002c698808f0cfe1a046498163a69e31b2047c5190112021400a8083129e03e407b83df042a0d3c1a9899d0da6088c0058d310fe20dcc0788b8106be079487f89bf1162114c4538163192605cc2ac81a7078a023a0b9c37325d632142bc87da811f326c2a7808f08da31d20b1c22301f20e6c3c987732642156421240f1810603c461e8c3106e62d92078c083133a2e040058d31129e0f7c1af82e5139608541dd835303ca2a944df83b108a61dbc1dc815902c6313c6288c4901e22eca0b1c3732b82324c6428bc10cfe25fa0accb6716f22dc45a5867f0aca12aa0abc67f0c9103c63f4867f0aca4b12047c68b080900560418519129e2e04044835f05ce02144ce802902ae005421d808f192603c461e415782b20a9a078c08316ee313c111835f129e1c3c63e85a5001634c43f18b8105ee1dcc87f88ad115222ac47389350cfe0fe40ab81632bae1a1c3458dab01e231d20b1c7e304c61a24309933682af31f404186c116ed023e044835f010614644a78b8105ce02144ce8029002a023c628835f0106253c3878c470e3a16945c0800b1a620a9c33f815702b203b4618415995d60a1c17287d50fa256020abc00b0d0e1a2c6d58c4501e302b426040ed8ee61fa499b8923129a1abc3a0879e811f002c04185191a621fa4044835f129e2e041738085133a00a400a870f06e62de45b7871d054e19fc0478dab15d609fc0568b6503961564076408f8e1e2dbc2d283d30faa1a1c1ab82d905ca2d943b9933712ae22a444e92d703c60e7a00ac0830a322e040058015011e09346d5408f810614645c08015001636ac041851901120d7c4a78b8105ce021401480ad002a130404740ed8932257cb0040b1989a312c62282252d49028e174872e811f126c396407180e2145c60c407180e2307c2cc808e80e301c4608808315fe08a458485b511fa23bc48088e70a3a30742828c150e3a090460b8581011d01c6038851d183901c66088b09041a02c408281c102da000c41788e100e213b426340719822020c57f8b09041a02c44f589e7014601c2058c4bd038205b4001882f11c2020c57f8229182e450443f910b0d96495460f40a382b207ac0f887eb020a07040b68003106a24dc41782290b6a240c41488fd11de240449f80a308162024058845b01da) (ReplayFast.packedGroup 6 0x175caaa801105260c0c1cd91a713dd02f674789e3001a41140818f09006a55fc8578323294a555451a83030d8a0a9405e8ff7144e0cdc91840bd809e185c4f58d04801b3c2401a8dfd1bf255fc857832329fe097488e8e8f0bae176468581750022004c80e89e31fee0bc41798245009e185c19b839b04da21a4433882111f221bc51a83ed054a377c14285d10cc6471c333800d08ea11e407f8105020211ec29490a7017a150407480eb215607dc265857111624a7c62241518016020c5ba412b8886108204dc03d07f61b14081848d07fa25744c6812b0f2e1e5445b88bd0432070c8ce8921131e27bca0a8151264a1c7c44f88a3113a223c0fb89570682026c32d8268884300f4210404b8342501c4aa877b12a6588402581f688b3110ca2444498d8a48c2223c035005e00f471c4445802a0232212c43b25b1108e16b8083023d10863ba8016883f110402888108307060c72643fd8bf61bd4910895c82530ff4094441d802a024220bc04f0066110c50686812319102e0088cca880b16b492e41d39ef6074c79943df9ac619fc3f1925a87b745845fd43d3812e041c6af43a1863613a21bbc33706ed0e7e34195f4815f081405742e38bee571a11ac2370469079e2f082e280bf017c0f3423f843e08fa1cec05f12f50dd650580948687282c89d40db8d3e036a174cba10c310b9e1ed8e0085c7176426642e1843e15a405d928c852b0db4b0082952c2506fe1df81be859f08e41ed8015010605c492e94e70bae0b3a15fc22d11ad0aa6079882d0d690a0e22490ea84c750443e14241887e39cca388940843b18244d2421585f24152107c20f0ada159c5ef420f97c2341a106c5750a4d081e2c4852683eb4b3c6ef93050eed07ce96d800483d305c400241cf82ce0d520e5c8b7118222e488b881f127906de8f8962d1b5906a66548bc0834f2de4617836b192505ee26f85c082e71ce4039416393660b420a5c2d7054e1a6c161412b807a04ac8db9152825f0acc51a4113822632342b08c688227156c4c3407180e2303a078c4b3057e12d206ec753025d02be10182070ed102660418398810b0c645764015810627fc00a80851de502269db8cca810b005477d80dd015e282c21d808504f234d48df831504b60fec672803905ee58f420888b7117a46744908089202640e47f78f59013a27bc141826881130fec14d90111fc2400c12186170d8a03c44854085802a3bec06e80850112282c21d824d04fe044c82f8ce50072104445b88c1117a4674430892101320a7433f8fab237e0c5417b90332bee41f204cc0391416339404182cd01f203dc073903902960944a1e948121120bdc526810d1126138c01481c121060264363414b9f5e0a7c8df831504b621c417b90891eb2226c36289ef11e64c9437a4113802a41ec00a829d02260bdc09bd1bf1f55044e14e8113062a00547d541138016282c044808501ee03e400a80af01ba0b3409b843b19ca3bec01c8411116e4674126814b093602b48e68029073603f4089903305c2598c0a6c6cf2101052e0058c6a826f3bec832903120c63fac50a85f30c2e3e9c8df831504b60bdc09b849b18d504de7a9810320ce1b1412680ad239a00a41cd81132cc641848ce8659126203c633c86f481bb0054779907b01620a747d540b1862e46fa057c0af1b6e00549068278815f02c400581e5015e46fc00a8278815f02c415382730016079428c80852bf2092c0448a0b015e1f1c3e287430042037438887af026e080c0db80ab15ba0d6407886730e261b8468641378106002c28c80b1015e037407c940b269e144c3ef801501ee01ac10a814d02d23bec5ee8c2081e30054044827904be096c2ec938c81bb144c40340af81620a9c139800b03ca0cdc04280f92bf2502c12580150112282c21d80dd0f261c4437780af0e261b745038a91090219cc1a9835110aa04dcae240af85ee002c0f2940b01f203dc12f831704b63bec05785f108fe58f469a840d116e22f48ce89211c8657d481a40dd85ee02c415382730016079419b808501f257e4a05824b002a03dc0448a0b0876273410a8389092a0d4c0b48a4f0902037418a825f04b63bec2f8897308fe2474b1e8d35081a22dc8ce850f131e03b6801829b2071037638987890bde0f343808147066902c600a8089058a0fd497185ab0baa2a7c12f8278815f0c5c8a6920c811f1cacb2083ab0746178a00ac5190106005416283db06be03e407b80850112002c04780af07820f0c8df8b6311260edc19b848316be2dd45b08b4b16ca068414080b110f20aa499a826516da360480b80dd16d602ec75a83051d8102c61af889d073a0b6408a40af811e020c00a82c500162d7c5ba8b79015e4af45b240af81062de45bb82c516be002c5ba87e9015e2d84375867f076a2d2c058851316e502c610f856b294102be33f83bf07662d2c5b28281015e59bc2ac93e316e5023e00a800b01620dc404780ed01e20efc1d98bb1187630fc6b38513187103c600a80b106e2023c60583b50162002cb358083002a0dc404780ed16f62eb46b38513183103b61e08d74811f0054058837101e2023c1e083c31759023e07880b106e20054162800b02c6023cb3592bd17e9023e3f08773002a0b14005808f177e2eac33f814b0d1a0b8c2d0873d01d9058e0418b7b077e2f0a0a5c015058a)) (q (ReplayFast.packedGroup 6 0x454a15fc4c308ea008417784ee849f37bc168408d8dae1ec43d687a9049e18dc0468083250a0afc38682cb0e6a16843d084d51b4e29b42a194a50cd60072165c2cb0a4d0afe3d6808d00161ea415f860708b6178a15fc08d002a1eb43d886d7063653b43d482bf0642231c22884830a0217bc30a432b858a0f1a15fc4d50f621ea4165831b0f62023404187ad076e0e8c00a863708a2128489487d3057e0cac9af827886570d1c2aa84af06550afe0468083076e1b5c00a845107462f5431b824f0e1a14046bf8cdd242e29e2088c4b30232011a046c08d06364d7a046c2bf0c6e0c6c36b862506420bcc1e380130036023408885870a360242088c7b106360afc1e386d705e6044489484a129da1eb43d4835f1aee1cac12983f30581023618d82bf0c4a0f1c36b82f3003600840099175064218dc3d687a907021924149866b011a15842cf8de91f5519261e3863d87da09e21c0c021046e0e0427782ef04f118de18d86d705e2004ca1a831b285e18961d1801c8bdf0fcc1e3459fa1ba3f4c83d8f7b21422ad475342bf878a0ef43d687a907860afc2b082d70dae093c5c742ef85660a3215fc3bd06421b5c1e287b105e6004c00d824f057e0bbc0b283c30e1a167c1a882d723ba00122cfc6d7049e16841ad87050b3d1726203870489870ad4acc41f7898607da025c4c30095026e261809a87af130c1eb45a58986214a2d1c4c3121916863d687a907f1072e02786170395144602c939685830b0429e4301892609ea123d0851f5a0c0481b420f8f8a1fdc8ae4025804a14448b68cd9166a489429988ff03da4d8a0a7c00b041e053c1238d0716762f7c66b8cf3016a1f9c97a80bf018e48d467d4247829e083c00582470ad62cf466c8cf9016a1fcc97a80bf018e48d467e44db9a0e2cec5ef8cd70fce23940f6930a898b181c23685ee8987388c2d08d7d0986131426d8e16898b37cc6b2895d116e238426185a30b4a1314a3d80fd1ba2028414d8dc08b43130c2d084d51c2d16866b28df32b46238c45e895d1c4515be197927e898735947138e230986386c3cd856f1be5130e7138e230986134c70b44c39be600e424684c28adf168c2d092f7091615ba00bc601002e47bc45c85c9224d184e01c85fd290918467158adc868b344c95383448c1f406c14d90ae8be349d465a86831991178e3af864e8ba72aec57343efa0b24562110c75d0ac505f603a82211202240c41e882902fa07c41f745d18896056c22780048b8f1a2c97945ad892612aa2d5c67f24d116a61d185608b3f0ae4169445f88be2b922c8c58f05ad0bfe54185911efa0bfc82a45918602252a1e5c69907950b3667a8faa830f080c0c3849081d30b340744405859a101217ac2cd05e91626166860e8ae30b344924565859a1a5220ac2cd0829158e16689d68ac30b3441b41ad859a06b22adc2cd0de11556166886a8aa70b345564541859a280a066c2cd019914fe166881a87e30b341f8453d859a3852231c2cd08c514b61668a948a0f0b345a844f1859a35aa277c2cd13ed13b6166866889d70b3435344e9859a293a271c2cd1ae513361668afa87cb0b341f2409f859a027a265c2cd1391132616686d889830b3452e44bf859a1e8a25ec2cd153112d616689da89670b3451844ab859a29aa252c2cd0ea112661668a92892b0b343dc4493859a268220cc2cd08310136166804c89230b3447d4483859a1892240c2cd0e310abe16682ae834b0b340d2447f859a20e20c4c2cd031111e616687dc88eb0b343e5446d859a1b42235c2cd2255116e16686f288530b343734421859a19821fec2cd09490436166810c87f30b3424043db833627fa194c1a30d1d07ce926800f03e50b2619482c907b60ed461943db8592316c1ed8b0504520ca463084870ee6317c62e88ff126a0fe437583bf181d0b261ed8b0518ba318462d92ff05910f6e62d808316d208941948c5d18c20a2c2dd890312520b141ed432998b6310419480832bca53821fbcc55257e31621f7c2212629093604182d0831b5804677961a83033494620412f859a204a080c2cd07da0c940978101031a172c1cc8181148226f2080c2cd064a0fb4080824d0eaa1d9c2d48a5913ae0eac16b801100420f1c0ed89c2831b0fdc0c6839886cb0b3435c859e869740b431c87a485b71a2c66d41858876258a078d3b72caa03c20adc699276e37aa02ac61b00aa00fc12185fd07f6470c0c281751cae22dc33a82991016445c4858907085239cc53a933506ca0b6c0ad8891067d06de041800b036e253a15ec2b925b50aee16682b1153e0a9c1f983f5015e3852136c3ed1de509a605a8bbe83ef0f6439441c38886439a0c8c7411ef905d62fb9372823f013c01985f70c2e110c31e41018322047a07fc4f32bfd03a610281b308fd02f6a1d8bba8103188c6d4407b8ffa4b72006c00d29fe3a3c040957f215e0c8c891825d223a4d747b385d72aaa342c00882a515920a4c8228f9b073627bc440886511be3fdc15e8a2705761d5c1f781890731003600694ff1d1d0036784800d2afe42bc035802d016a529437680bd146a17540078ff7054a377c02788df10d2207403d843b086a535205ecf09001a0704040832322464ebc51a8a271ece0ae41a581c714ba42aa006c00d22463d9a006d4ff001a41140818f09006a0c8c05e825d223a) (q (ReplayFast.packedGroup 6 0xf2e05e8bc1016a087c9948827108a2e4a1d7c3b718790ca62c183ca83af2c3c05e8bc1016a313c1538329257e321205ec0bd189e12449978c92817b02f463683b5078630f464987730fca1a0c2b3940712a624140d98b0f01062ddc1128486836708a496f40bd83ae323c1e183b5187a08c41638c050b2e002c5878229192606cc05e81e083671dcc0cf81b32632321434a88a283af075c24c8c05058a2c3c9588b0f045219fc11885590aba32140d981e109ae5a941d7846518e9126695e83b5187912461e182ac890f1f949e642d5858e30120ebc3c3192502f60058b0f26aa322c0eb84e1028a2ddc9aa8c8b001608c41e181d5192612443f282d5058e001405e86a30932114455142d580162c3c1af807902fa317a0ebc1d7055b4a9c62741d7a7120b1c60282ad0c82075a156c22900d629941e188291926240c2434157a59e00120a4cc93189e2f0464785c70db2317c156808316ee055c0a442ad991e313c587923f055a4c444588c7518da229c6cd8c8525924d2c16a46d98a26171e2e38c4e82af313c5e081570b8f322c3a6916c82af313c6498c8f0446055c6b7856d0cfa355c9794157989e324c647815718ea19fc2e34157989e323c1118d9b02ae3212368c6d116e91b5e5bb8ac317811b465bb863916d11b3e5ba8b0d00ea3172366ce63181d16ae10f856b0cfe16ac3de967a80db01b406192a88293052491f4479851a11e40088019088a2f52365c5192c011b1e36688168d8301449fb46bd98d231bc089856b1e9e2eda0c6c18d19811ade20d827902ee074a301cb7f182117fe30185ff21d51ad67f98a7521191a9e791829720551a7e5508a8a8d3b17542ef82731b591a6617e8ec286b31f3c547835906320fc20bdc805047a05ea288ca0b13b9131635c84c486d30da401f80371e050da61b48fb482ff05fc2884637810627fa286c7f5128d112643b889b0c6d091e224824688734b6cafd86bc87af10d42868438838b1cac3d340ff889603fa0b7c443006617f44349117117e244c20886812c5103ae07583d682570a6c801860106061a62025c6c500720fec1818939020604ac4ca88f302b6084c45b81c50fc205bc8ce804b13dd1a6614d8db90136400a0bec17d27b91a5648293de8d1f279401d4679883a020c9cd46638c42198a33bc741002d19ce3a5895a8cd718249304445888a024220ec04323ca016c20e4669825e58b2333c08313fe035221ecf031e3654fc21e96771e1512fe0108aeb05e512d621d9559271e57b2224c35f042a3e82214d617054d053600d910081db19a425f80631266082c0fd82030c46092c33392db04f61a6c163833702d20d4c1a7866b0c12025c890802b1cb21aec2148789096a1b741978f55079a07040a680ed1dcd053691884490299199e333866b80c6396449982788cd3018c49996231cb209e2333c21d0c1214648f84663889653ba25fc933097e0bdc04b8faa897f188c031827b06a64b6c15c86630c0e0bdc3af91f10d7610a43d484be8cc70944311806304f60d3c4998ce28cc307540ed86e28047008c5578473137659b4371454998a62a145b5445b88b6194a1a4c4772cae15241a48dbe8cb3455401d45418aca1502174cc6d16d628fc62141138226319c1748c8687f30fe41d384748caf0c64a6c45a5818e1692323ca710731085618382148c7f00c47534611853643aa154c2290551154e34e813c8a8b3aec7af848d1ef5102624d9179176d0bae71282a684ef0e8c17f41dd8c421ada0adc6c50606578a0a1c3f90a8a46ca037c35f00de056a074c00b0c8e2a6a037c62300de1aec1af8277077e253c35c864f01d2194c30381430e6a553c1fc91b324a2555c0a389731115050e96a852681d30d0c280864700de1aec13b86b9077e03a40ee84a122525802074c147077e253c1538271080e03a426e81070286235a074c14706be0efc1538ca30c46017c4a780e90dc60e241a9833507f2097c30892e90022595c76340e983b203a213bc06f0d721aec327835f170212fc5b18231076a0b1c13b8d9f0c46154cae781d903aa03a213bc35f02b70d0c002406f8d761ae431f86570016101c037864502b6192c04a835f05d609dc00242eb8c9e0b1c1e4415b8cb20efc203863f0c8a1ae435d865707f21e1c327835f054e056c54582530ab610220adc64b06be19641df84070c7e191435c86bb0cae0fe43c3864f02b6196c196825f15ba00443e48d5922f214545ad415b8576017c15386bb2be2056c27482eb03e9196e15d801c8cb3196415d920900391966005835f0c962a6a32bc6b90f9e04ba327c35f0c9e1c0c1de800b0786195a1dec64f0a320d7c1e189a7045e0ef41e2865914160a9c69d820106c2025c4d580d708c625a48a68951259e326232cc3c50c9e1c0c1af83c3158e0d8232bc5990fea1ecc53f84070f760b5a327c3c507862e02324c00f003238143d3463783420a0495546278f7604ba30acd6323564c1a2f7cc0d0f3230622f1cbbf17722bbc5de82292d49167e5d68aff1836307c6d18c168adf189c9538ce08ac330443408c1a8aab233ca4842e98ace3202074c0e909c909de13b82e919e1150e13886fe84c71fac13144f187f21e1c27844b393e20072257c30515a90f1e1a986e28703113c948856f0c3e10a4005898506433e6c00e431b845237b4a4842cb8c02) (ReplayFast.packedGroup 6 0x353caf0885f106a10ec011809503263e340b680ab017a01643db80031e06071c26e909c80b3380c04f955906d2353caf0885b122a122402c86390e820b8c6ff84dd217501667018e0b1a9e10ec011809503263e340b6812706d2578442f88bf2c66436c26a80588157382c21d802313b9016604f8058814f182c092409f8046109470540578046382c21d80430cf20f6caac8095062a02c40cb8171237e26144c880910e7637fc6b68d4f0bae015c564814b07820fd41d983bf013e4b748ea8ccd031e2edc4d881591e05027e168824f136633349e7818f0e8e26c43db40599bfe22343db40239c1618dc04f80230936128402c857d297d016600e8e0b0046128424d843b001618dc04f80f90106107420282cf0156151ca5f8e131b55008e705843b0c6e027c0118d4f00b2556407c8083037e029c20e8043080a49740e2818f2c260b143ff83150bba1db451b829b0879063e894878b22f1029e70586370046380c0df8d4f00b21ce4aac818f039e365414e80a6839f0c1c6ff874f0eb6158a0dfce0b0876020ca7340a7814e3c0a011ce0b0c6e027c28a8022831f380c51b82971495029e9988f0a813f57bc078801d1c16027c18a883e804701649b08d8f0046002c3a38d4e8047363c27f823b0106002c21d854d1b1e13fc705843b225258cc8bc85bd041a1374271847108e637fc2ef85d7014e1d04011834d1df5027e0418e0b0876107404f925d0162073a04fc0592ab2382c21d823b01062284a73894f16c610149f183c1037e15dc10a81fe80b3020caac8e0b0876149c04f841d24ba1c3c4a7805906ce0f040f895050faa57bc167818f1a9d07c60059129094235bc0ff409faab214d41b38e0b01f203dc041843b0a4e002ca73894f058a0f0400e809f26ce28ac4dc81f08a6b020c21d800b003e44a42508d988a6701042228571138114ae3ff8f2e8a230a4c4d944e98cc227021b3c08316c50bfe2b6890e85a70fcc16942e185fe0b84183836689332ea45d24491800a226456d912087df46fc1ff8004870f101c37e85a086fb0dc405e434189c2078219fc51501790c6e0058151124e3132187c57d25c90b7628e80bc84d71d7c9488d790c3e18742d042278e0645643dd83ee842b002c6b79129017a1d0426e963483ff063c005865521cd07c66378c6b17fa4af41d98c34831f002c1f341558bbe09aa060d59723fa581c0ff95e48167378c800406d87720d7c28b8083031e14d40c7821506fa0e1c1af822728ea22b449f888f11ce53843f6851700da0b742958633154e28440aa80b308824bec2828c7881671c7c1139475116220ac456888f061e22d407781f1018202cc682834085bb5384614418f842a0df41c3835f05ba308c0418b030e3e145c62587eb27ba572c480844111ce14140c742dd870e145c625821506fa0e1c0418b030fd60c6c2b98bf90332311210ac38b0179055616e8155067d075e10a81d712860bf44a2445993a21a9c14c829d1dc50fa63248742830f07ec0c3424380661162094c24302510ef627483e88707179434e42ef8c961442052c0a505dd0496046812483f3002c1de40af83f202ba0f3c5ed03cd023e1c1808e89032a7432a40a7814e1622230c35f12d111263fa8a7e87bb0d7c4b543af85ca0d521bdc3dd06a20fe21b3c2fd06123caa170cf7d20aa0bec17f42ad81060e5a0abd43702ad08ce1f681d792b2085434c8ed082b302d458a8b2f169221ec59f4149816a2d1433f8b48817b02f46458149100a08f41568c6d05c22f0405d8159191e1a041198b770432075c64987e31cfa32142ba85c083af02f464580cb0291056611982e11782002c1568c6d017605640eb8b7685c302f46458a7702910ab605e8c8b25720522119c0bd0a2e322a0a4c0bd1916144c15680bd19160524119859118d908ce62782ad191e02f4645859317824acc458882b0a2e2ddc9b08b0f158a0dea0a4cc4f055a323c3f880bd1916052428b8b77044643fc454889b0b1a08cc6498a170b8213fc3e2846118fa2c3c1b38c6d01aa0b84a7388a103aa12021b3c0bd1916145c5bb8153189e0ab464787f1044643fc4558935115a239c33e887d250e32143df95ab1e9d0b8605e8c8b046616342e087c70a2e2ddc50b80d51256199c0358a091c5632141b38c3d130630b20acc0bd02b10ab605e8c8b055a2f042c98c9326aa31b4627800b161e089c34193bb1ee23212156c00b161e02d405e8c8b0a2e2ddc28981d7812a2b1471e40bd817a16c40eb874d19262f041568c8f00162c3c299922503da24ec47f42ad83ae324c05e85ab1781075e15685b103ae28b464780bd1782087c2dd82e112110ca605a929724ca4d42170c8b325660edc62742ad987a075c64780bd17820ab41708c6c85ab54d48c1891e855b0ab43fd8595017a2f0461e81d7191e16c4194854f0f060f049c39267183a09741d78b0f261a301416a81d7191e02f45e083cb816a2a221d7cc3d058a301414682810c823e4480788dd060e02348144329817a2f040d085b103ae28b464792390a762c3c04183c10dad0b5695f8c7483af002c58781d718da02f45e0856922da313c05a82d5143e06841d742d5817a2f040f68d2e83af002c58780bd178202d40eb8c7526a220a44578825018e4a7c62783b7187a112416a41d780162c3c0eb82c7180a0f2c64287830651))))) (q (q (q (ReplayFast.packedGroup 6 0x7e00f843b2b2e1ae4076811b12a210ec23791fc82371fdc3c286df07760aec1d88351029a0dea076c01f087647f43048cf7003e10ec8fe86092b2e2afc00e40e98c463ef403780ec803f101c35c8627001610ec00f81c7000a264407486b90236101c0e287f7039216cc28284d08393007c0028abb08761ae408d84e5003e071c002843b0016565c304898503920eec149801c83931ae4260801f038e03a421d86b9080e07142ea8609000a002c21d89910392189417941c9a3f21a4a0e3c7f70876116c3d584a108761fdc22d87ab0f9e1ae408d801f0016101c0e28005225212042e9899123b64b9c5608ced1821046e3fb86070236071a0c4c3810009046e20387bb07f9007e0e6858b039a137c21d800b25b21ae420384cd0982187c9a3804707da07249a781cf07760c44153857f09be565c26989a9023643f41498ac900320624a4e801f0729073e21d86b9080e1334260861f268e137c1f6855906be172c1a38dcf0bdd07360e4934f0d72101c26687f723da0fb40e683ed22520d7c4c441cd8a2e17041ca81fb1955072621d86b9080e13343fb8607038f1ea422d41c58bc2179c2ec84952c9506fe78f8a451d95067e88b8193a13e3fcc46f8e8a80d30064034856303e9063e35d84c482fb08fc4cc8ad0829f053c4d3414b88ea36740108f9b0295053e2038599044d04de09b8e82814747f430c87fd014617243904025829e136c012879917ad05e60bc87f91cf505e621f84432095056634b8d7f15ad032e774965920a502fe063868b055102de1a1844f139d023e0658c89011e2c3405b8c91248202dc64880cb1912023c58680bf039a313205fc0bf077e2efa05fcbbf017e02f40658c89016e32443f2808f161a306c0ac817906e22dd49ee88ff076a12b449a8cd3190615748e54179816e324460d80bf017a1bac0658c890fca023c5868229031e2dd40be8c5d213205e20c7c0bf017a02dc6488c1b0dd6023c58680cb191208a4282909918f5056605b8c91183602fc05e80cb191231340ac85b916ea141463d4159817e02f462680cb29ba322205fc0cb191202dc64887e5011e2c3411480bf18d60f9c8b88487248223fc4848bbf126a22cc22e9407189a0ed461d40bf817e07b40ac40bf817e056628c80b71922023c58680cb191208a40ac84a901e50566047851d0d9d02fe05b808f161a032c6448c91017e03140638c0318e61a940c9808f161a031c63980c518061a9405f81592206320a0acc0cb191202dc64887e5011e2c3411485b711fa23bc0638c73018a300c0a8d34b258d02de04782d70786054438183b718762efc05b80cb191205642af850d190505660478b0d04d2333c5df40b7816e023c5868c6b017245c478c40b7819632240478b0d0b2a16642bf8c6b177e320c05b81a32be505460a88b750a3605445ba80cb017a32240cf8c1b031e0f0c62681592019063e0a88b75011e032c05e8c8918ba063c635819f183616545868a2d27ba240c41488ff108a19541148bbf2d02313411b87fb04d22e4c131855526a2320c05f81ed00d631cc3c184650aae072495b926729260474231825d09aa29220cfc08f1389063e04789c5019632240a88b75145a306c0c78159189a0f0c1db8a6f177d063e065808f22e232245168b0d031e2efc05b8f190afe4f4c641418f819645c42cc907707da58420bcc50118f505460b681511a620f04b35415182a2032c64480bd011e2c3451983c118990546047816d02a2269c586826901963224b0c81791eaa48cc0df417981963224047816d134e2efcb0c8a2d161a08a41cc83b7187606840e4918327b905460658c89145a31740b6808f161a05f493d864f04d1032e0a8858d01962efa0a8d3e302a1032e0658151811e0b5a065c1c1011e2c341348515017a032c64887e1257231ac1f391710d423c8c2ba8c82811f07145df808f1922063c62681c702a215642b593e3191105460c78c4d039e05e442288ff02a255b4644415182a207145df8219011e4c9c6484179810607140c78c4d0766586460d82c502a22efc10c808f192208e49cc84bb03d6067c64186ad0f1e32241f683f52b6a14f405e92252a1a24041b1883d185605e4395835b00d62f520e7c18f189a0b14601808f192207145df8151043230ec9ed88a3120a55b48dc8c88838f063c62682c5180605440e28bbf0432023c6488c6b07ce45c405d81c70766259c61d41c7a2e2023c64881c5177e063c626815118360744423884910ea254c1449643061a09fc12883070c7907160c78c4d076a30ec1628c030502023c11c808308f207141f39026838b020c0c78c4d076a0b1411c8479011e0fd41df8c91080e55cc64480d50b2e14cc8df892b1906157422c408f831e313404783c3177d023e0a8818f189a0f0460d812303820edc16281c5031e31341db8c3b18060a041f683c1183605447aa966b06c61c0c61584af0e56023c1e98f28838b020c4f0825b051a00720dfc5190a0202f4b3593f318f5063e1f181bf0a2a144c0c741bfa54e32220c9d1030aba320a0c7c0bd18ba13fc18d415986de0b72055c00f003209c43d3409f8d161fbc46d40598562007202bc43b1c16008c04a819300ae3e32001c0231c1610ec04f9559012a064c7c68003060a0c2470181071bfd000e705843b004602540c98f8d00ae380c04f83691c16) (ReplayFast.packedGroup 6 0xf246cb83d103621294961866482af14140ab40c1ac0e57940b08e37080e0d7c0d6801d15ba28a430480c0835b05840058ca325ce0ebc514959705262614002419f85ee0f420c9d1710d79061e7858e3d1e362ae41714155862e52ea0a5ca97164d051e1f383c10ac104f689484df0a8a11ec04194e72cae282cb19800b011e008c04386392446134c0d296350b8a1a3c33e90dc826b464c2fe85f70062439a045d17918a6002c0458e550116002c05b81352a261884af38d00826b45e40458135001602dc5ea862f010608ac0058c692c2658042b78253254e038416d8ce0826b08ec00580b70541022e0458530821b070c753410b9be2110c6ca408b821645e404584ff096d022e11d8003021a000c3148083138e57b425a94a301ee57a42ef84f701161b8a086c509082a528c965410b8006002c298842304764b2c5ea84ff0a7d04161438562820700cc20940eb970a1ac206fc67f1919034e047867f17d9032e2948f37133e157c5e140c5876e0eec32340b38e2a079c10840a796d6048c5db409d91ea0f42043c63901790196267803119cd018609e85530d2101368268065045e0a84032804d00c2034c26f813525d2021a032c13b028e019404e83ed054e0e64247807a813b101c16b82d1101a0132032c407013a0b5c1688231101a019204ec407209a0014351880d03b6019602682d7209a019408686e3035e051425c800480cb41345ea82d7021604ec03280052bb20d3c8268bd505ae198c0a3820f1b0d01361fa813b0462043402686610cc601942708976809b08c412d904d01f6101c086813b07da0efc1da81df03aa1984270804d0cc6019427b813502aa101c09d9129094218345438d7714aa0b446c683f106ae576413c40939d4a1d04741408b95920072044c325225902160e68e3c81030fb40878df50746076c05281ad05d900d621083110746052c2d4402180423ed401a90a080ef52ec29c4035853a3c0a010c08b010a40fc010808301ce02cc82f8107214600d47f98339131e221c440881d10ca01dc74588bb0d6900d6059905f010a40fc17d8f03006a04740108083018a10745ea8081011202746d28093241102760108083083a2f5474581072146021407380b3213e1edc2fa80bd083e024c882908c811300840418b60810b008405980b1062e2f5404b909f010a3d7c044809d07fe289c15b8107058a2b1c2d7409d862e025c84f8021016202147af80891d16446c5ea80e71e0602cc82f8ff3009e01dc40c825322ca505c200909b07460414b109018810b011404240218042022e12d8f5e81130c5c059905f0116029c85140219e06031416b82d10042448404b80110766428414d9019056a0a4c7cd8668804302cc82f810721460c2406282d1054a0b5c1f18f03006a047484f87b70bea00847458081017a45bc1bc8977211a2254882819e8043041c05987b7018a0b5c1f982d11e0605c48df80432142175c1d983c1030e027401091dd1322149422680890e8d027606f86e3157e0272059c0b31e05031678180c50167428414d901907da02ca062c107018a45e424d90a120be3c0c14d901913aa00148ed82eb14522ebc163818c818b428482f8f0300160314163829b2032473405689d505660ea400291db237e010c5148baf07720fa408c845e818b42847819655013b0a6c80c404b96061214620400d86be3884006902721ce3dec87583eb048a02740628fff0626012c82940c5932a22e448a88b7222e0fec016804f11be19cc4cd963f1012031407540b3854e0a94191911d002209742eb935f2326448cabf81cd005a27546858293073602cc0c980cb0206388400690e707d6012a0c9cf5f1ef2378c79d4103805a01ac06583030205032e035903f0f9a41447f480cb0396599a059d0e90166428a081c1032cc6221c44088bf10ca064c2469146839b0d7c0e694ff0646448c7458d4d1d4e4d7c12e8e4d0bfa0a6c7548e6f1a1639e404dc303013507364c98de6839311f47d741c7860a0be47a841c58ce20e320c7c01d076e0a320c4d5970521056600c8011088905365c685ab16a504b634680c5055104a63018b6a82371b247c3410986460e62018ca1d00621d7c13583270caa00c49488623031103b65598ea681033a2c0bb8f5e806300c426e91288063112c01893b70ebe181c04095792bde0b42040c7610ba100c6076875f0876181c09281070062428482989ad1fa500c608380ed0ebe113c2258607010200c413291f118c604b45fe82c716b61484b004031824a10ec01885fd0212395c27083dc821339847df8f871f3e250430d8339273e22da040c1070ebe181c09280ed089e112c317845301020424018ce8b1f6a3fcc81f803106720be444186b482130d7c00281250876046c28d87b106be193c5b58bb70212086427087d3022a4f8c65a8cad252632ca08dc12506be10ec28d8b6b0212138408a92751969042617b83311cae55da040c75f0c0e04941af824b0c4647c415d818f0bce056404082c70a361b2a076c75f089e112c21d860702121d84741905f20d200cc2fe8051082203b445b88c120de218432e81252066041c08d82bb04f1046e7d591171fda04a4695948082131d7c4d1907a81db417c01983fb102a403c21d875f0c0e17f44a088b709aa41d4779962102120494819401f803e101c3dd86b9025d)) (q (ReplayFast.packedGroup 6 0x1ce00e82bb000a0074159869b08ae002c04a8073031605fc3308e0680e728a4163807b1c12007415d800b012a4b9c159869b08ae01cc04081d9023102063c0847f2ad217ac08981c5093901ce00580170e625404037c06f016a2ecc0678bbc80ab0b1c02a91710016005c05c806f960645b4585405588f6005c00592d50e61014e20382ef00a61a6c06e812f0f760154034c05900090156163805506fe0f2202ac2c70016005c0cc83c90716073400e91cd1456126c2a4405385de014c30c8a350009014e55e872b0c8a0bbc018800500aa4b6c00d836505de001496d80190062191402a80a305ca4cac00e403b8076014c8ed957f03e61824018831700ab001457386190ffa4862029d57f0076476c248403b858e55fc01d864b0c1207a44ea80171a66146c005806f1b9a02d40d48b4a807755fc30481e90c46482404b84070ca603743a982af15ba03a41e6401780763b2c78180551c7a014c78f8f1d002e0f6c2708ebb1de60c1409384891e2e136478c405580a63c7c035803d0d523c0c01d8ecb0c0a0da400b801d00623c6ca9f863b030e576476b405380761b9402980810615014e78e8f0300763b2c302805310be217445f8921136a44a4269839f1e2d014e781803b1d9618141b48256807b00f401d8017003a59548bc849b049a2daa01ec03b007a1ce402a805300d21dac0c94069807a1ce402a80531c7a3c0c01d8ecb0c0a3bcc08e8f1f060e2b2c039885d087654fc49086630ea61d940e180ff09e60aaca1280e300d10476779873900a638f401d8ecb006254fc03984e1060a3aea039c03b1d963c0c3028369002e103c12b8ed710ba0ddc882405380763b2c00b8f03209a3aec1ed8ef3060a014c26a81271e2d014e01d8ecb060a3c0c3028369002e3c7c0ad94311e36014c78b40559e1600f439c803b1d96005c781805500621dac78f8ef300e638f428e834280e710fc36040559e160a940018055056200ec00e40559e3600ec7658ed71ce6218c039403d807a00ec76580171e06015432a811d209a3aec1ed8ef3060a02f409381cb145d047601e80550caa3c6c01d80171c7a54fc04786d1023a3bcc0ca81bf0dca0fb40418b05017a0604af590c10a16315a08ec655023a3c6a02ac08f0896113471e8f1b00aa3bcc08ecf1d00763c0c00e8681057623dc76b40559e3a00ec1af805509ba06b202ac43b007602040df403d80763b2c00b8f0b00aa10ec01e8031089e3c7c71e805127ee3bcc0df81950111015632a803d9e3a3c0c0018f1b1e1600ec765801d0576354402a8ed6807700ec01e843b2a7e000c0d780832bd100f6781811d007a096c75d411d839e3c7c0e8803b023a3bcc78d86771e05074608e8ef305ee0c246d98eba839f3c0c01d8f1b0bee005c130935f1d760bdc91481cb89aa3c5a0d7c03b087654fc52d8002823b0c8c01d8f1b002e3c0c891935f29fe097488e8ebb1e3e38f4a9f85d9002606bc109833705e23ba201dd57f23b638f40188f1f00763c5c78196231d76182400b825f04ba003ca128f0b087e084c18b8ee880773bccb118ebb06123c0c300801712de48a439c843b0395005e01d811d2246005c08e803b04c2588c51741cb8cd6294208ecebb03963bcc0bb811d1c79072e01d80170e7205b41af832304da0e620d7cf03132a19cc45b8ed7233a0c4c4c78ee8823b00ec0b68343023a53fc779411d8076005c18a954080773c0c00b8ecb0c0a00ec779837102da26048b88f19023a04f40d7411d9e06005c765803b1de60dc44c091711e3238f40bb81ae8077005c39c816d0cca047478e835f1e3e072c21d953f1caa007c01d41cb802e1ce40b68089037f3b2c781830b094d04760b689fe802f005c1ed80018002005c18a8ef31e0600040188f1b0bee005c0b68ecb023a04f64668305132e21742539179124210ec09e80948003005c0b68343002e0f6c78d8f031e3e180400b816d1de6056c765841d1dae06c44be89131232245c88b88bf1242265475d84d70386104c1b180010db506c621d95e90005056e7818f1f0c0200fc18385a710be217445f89210386135c75d914709a644a200bce3d02b63b2c0df8ef302ee3aec0e58f1b2a7e3c0c01981b1060e005a0e5cecb1de63c0c30280311e3e0c1c565885d1242135c0e1cf1f1b123c5a0dfc15b03261dac05e41939d963c0c71e8f1b032606fc185898a837f1d8c05e4193832606c62708f1e83271b94040c0810039056e7818e3d006606c478f81931e3a06fc78d953f02b63aec26b8f170d86128c3cd882282b73c0c4ca815b11723ba448a899b06263b5a0dfd57f032706c471e8ef302ee3aecb1180bd1442137c26b85151e3212842248192836338f44a48ef302ee04762708eba8103096c7658f1f01023bcc18380212902217c45f836909be44a4165408180420da408e8f1f064a020478e81af1dd206fc4b68f18835f137c75d403b835a3b2c1368ee11de606bc17b832506223aec7748f030076260442e8683086506be1e483d129760e6c0ef8ee91d7627bc442885d007506b6770826d054e0ad477982bb1e3206b478f879b036206bca5d81bf183d06c678f8ecb05ee0c941888ebb1dd21b1432c41af9e3206bc3c2877f1f36473425f8455093a06fc60841afa2b206ba0d6c2a7056a00c419381ad0f52115c0d7ca470c8d06b619382a7056a) (q (ReplayFast.packedGroup 6 0x544c58d8980802b18dc03a8073002a282c04188a124e603dc038967700ba22ec222804100ca01dc03d860d0eda357c3ff808500f21784a7785ae810b0a9c19a808b292e020628181f480f30a9c03c809d0b5e0f242ac84f715b209dc0fa407b81060054039815900e259dc45d806500ee228493986f90e161c1c03c807b0e060174222804109ba027203dc3f50ac609e203cc08306da04a41fa869f0c521e841fc407780e200540398a23010601c445d807700e2005424d9223010601742228041117601ccb3b815900f20b146b44079801636ac8e680830ac60e8c3ad833508c10196041807100ba111402088bb0106019477d8d61004204f42a24071941601c203ac51500e501c6035807080e701a4505808300e606c40438d9480e701ac0064071800600360068079004201a40418ea700f63a0c03883610d0201d2038c00d00f201cc73082c51d4e0084034868100ea4d740384073801a01e4039407b87da003403c802101060e3c17b8323094e398203cc0830016005407c8637007a01e403b8171080a152c031407980d2020c2ed8081241d01de00582cd00790036006807700f2005414782f700d201ec040c2c507660f045fd8c33257a318203dc01508f6002c03d934f1c3101ee034801518821fc40418b69044643fc45588730042395c005803d00724a1c075829f0d0e1a2413f8dab02ea10741b98e3a80f3002c00a803d004201a40418c5316d202ec340848b176a0efc1dc83c5188230cc6308223080501de006802100d201d43408ea680eb0bdc72b8e6106460cbc19683171d063aa45308e4c80e709446f8400d801a01cc15380d700e201d454694b480eb002c0f2808308c20214741407384720fd41f6807117aa00d415d835480e33a9c737829b002d00360418015237e18dc03882c50a66303c450800d022a028400e4071802a18dc8df80830a66303c45089ab19da0454050827880df4f2c42b406d81ce1e72034c00b011d018e76e907a804b020c13c828307320224156831103a60cdc012899480ab05dc56f405385c20694a26404b99ca599a01dd02f0c223c9a01bcf451d7a0a6c7c0403587460afa016c037005a3982012c8b7233a263c802905305323e7a00fcfd31a8243aa006ca3519d9001600f800d000a009432d400d806a0bbc01d843b2b2e002c4c28025001a0a4400e403b803e00ec010800d004a012c02983071cae35a48bf4053806a00c4012816a80970094680403b806a0bbc012800d0016005c7e9829b1f22113c4c28188806b003401a800308762b4c2144035806a0094006801d2caa45e201ac0250d52005c01a8d950576046c30b8a39004100d600e8025801a005c00f8025006a0084246829b05d6403c18a80b104b640a480289b11e8500d600f800d07de007c01d800d14520a9c002880304ea10e40318adc804b007c01d800d002e41ec1f782a70df60efc012831514be02f2012c02121ce002c44c8ea7088638a200fca35001b0b1c00f803b25ba0094191800d06262754107400d802e007c01d8021054a00d401294ff22462524191825d001a1234163807b07320e440b0869b08ae28a4354835d0096090c042404b853605547f2400d804204d43548ea708860034a6289d51ffd009600f803b0042005c0129129091a3bec02584dd14bd009601a801f0076005c03d802513aa014c14d900f020e40a43a080bc80a7007c01d907b0096041c52f404b803e00ec03d80bc804b007c01d8021026a005c01c8035004a10ec20888b9122a07a4305804b21d641ec4be8ffe8097007c01d8005237e07a43058021026a005c01c8035004a10ec20888b9122a382403d8a29058e002c14d804b031a128424d855900a640a44be8fe480a746fc02184070566473405683e9129e2864037404b9bc241f418b832d2066026c7aa40258d36115c704807b058e002c02580c1004a41ec14d900f13aa07a400285d7008626144c8815d0129012e010800b0886000c52d80051d4e275414d8e34806b007c01d802100f60b1c005801721ce58cc01a804b20f203040018a5b000a2754596404b8646448c4a4825d07223de48748337228e22dc8ce829b131e40946859050806b439c010843b0c2622dc88b829b204a27547fe82a51ce642f44ea869b08ae4b7403d82c7089a001419194bb156d007e02580350062007c00e82b100f20012025c035089e007a01ac035003a3654158801f08761aa42268d51234600841b48a12806b01a416382a5003a0ac400b80211b2a02146f1811a803f01cc029803500d201cc05e80352b2e0154163800b002e261404a801f18861cc400e82cd06de01c41dc8292803f01cc00580170096007cb2f8e28809701cc01a800b012a2614acb8031058e2aec02593b70c42055a025c523096500d602a800b002e00d40258e2926aa314a025c0350a2e00d44008073003e0b1c02a804b0016005c398801d072e0f34acb82b3159204141a686e30b7e1282025c00b26aa145c1748b06806b01cc05e835f00621a6c163800b002e1aec00e81cd0566040401a8dcf00ea57ac1af800b003e40345f686f71ae2012c920806d176501d65858c5b183201d405a8b7300da2ef2039c69b058e002c00b8a2900f6382422b8073003a36540e682bb01022c2c62d8075016a2dcc5de806d00ed020600b835f039a538462084430041) (ReplayFast.packedGroup 6 0xc62d8b05059204b405f90bd084e3ff201fc197002a010c39d899123b6066c33c8005286a097c41f85d71592058a01ec01505ad00ce2038626805b05e4821903b088239d2012c007160a2ed49208c5a8047001c04a400d800e0b5a005c5191445002609282532b71001e00383ed001a001c3b182a7000e00240118fd3002a002c7ea85fb004a10ec72a9526804b002401180151cc2039c0108d6129e201647c34023801a001c1af801501060c8cabf8bd5223a097400785d507da0a9c15080d71c1a08bc2d7832b0f0a031413383d714e6015caf5400d800e00341f68022801b001c1f680210106003405e8069000e00247e98681188619fc628858f18960d7c00a82a701ae2a34425834b054a398407395830b8601247c382b10c560e1c012400d800e0d7ca70800c8047001c0418108801b0f8c003808302120034004806901063f4c03b8b72801b0f8c004800700d2020c08480bd072e0e647e9833705ee1a0433f8675001a2844507832701120c447ea8f331f3e34444c78685024100361f182a7002a3832004c009001600f414e800d010a0082006c015001600f412880071bce007415d811b009e00246ca85f9053a0fb4016808301ce01b4037944305ee0cdc40f8393123605ca004c00908f6008400380150c5e0d7c034800b007a45c48bc848d09da1ac4b32892d125e235407d89051166085c11782390666570c5334009804200fc00380310bfe0944005800908222304430803d001a0c9414e801e801b001c1f6876b01310026003800b15d1001e0108009007e003402e806909be135c270800722e2439486c8307070a370a003c009000e008402e8981060e05aa004c00700e2008402e801501ce398401980092a4e3f4402880231f0d014600684d7002a014435182c5001a013400380091fa2549c67380211cc200cc02e8fcd0206138445e8fd5124219dc36190f50f26067a028c00700123f4401080151cc2039c38d8fbe8013001c00a8e610042039c0188fd50c02002402892db0d460124464945a80a3003426b8007002a39847c3804f004200c47ea8601001a017400580e71f9a516c21d88c904021954331873904a6095432b8f9e8013001c0188fd5001a008402e800b054a01447c3805f0896198c32a84d70e721d943a982531f9a002412a82b5019a3e7a02fc007002a398402780210066039c4648db51f7d014615880098042001c00a80311faa18047308033001a002c07384df09ae3f3c7e69171059622dc4708009231a10ec46480810ca900260188fd50d86002402884c71f7e139c22581f4801b01740388073000f01c402e800b000e096c02f825b00e20174032800d00ba020c03a8007052a1a04034407584b60054003807100ba002c11c82c500ea0f041db87fb223a4d7c009919700ca13ac567814680eb096c003807100ba002c02fc3e700c9008e037836b023d0036003824900e2017400596232242003c006821d1b4a4b6c15e812f058a147c03286430689003600a8031001618240ee96230042039c0068e4d1efa060c7fc860128b5003600a803100ba01c40bb8ea9004245cc4d8833d1cf1001e9a7802308f601c4010805d002a039c09a800d02ee250445b886d04b601948c694f1000e014479d8f6b13aa18b43518f4300be0a94162865f151a594c142400d801a008e011807508f61e4c038802100ba005412d81070fb215ec0bb80930859008e02e8021087601d4011847b00f2027405194ef00f6036403f85ae8147027400a8239232d027621d805d004201d4011807900f611ec03480830c5210c421a800f013a50d4042852b0cfe069a03fc015014501ee00a822f1a7e4b2c20c4079804201d40058085002a01e48cb960d0472034a03cc5d50bbe102c12f40758876020c00591210c121204b02812f00220774af789de80e3008402e801500e201d403d807f07c60a9c06b80b108f62a3403c809c816310ec010801500161d14a8b86510109027600a846707a20c5c04e40a3862e119c04ec32f01171f343ec89b10af5021600a810c80ff01ec03a807100420054005807f0e8a545c753844307d60774873407f80e2092400a80d500fe55b403d80690106022c042409b8b562d32045cb790b562d2a042c08316e501fe0418b6680f701ec041800b007a02ec9a78b6a80f7017404181f9169501d6010813500e901e600a807117aa0cf43048097049201740348083054e0f340db8e0d0b361934953814c80eb0084073800d027e01fa038c05d010601e403d8b7900ea0b141e08b6100e227840c7407180e227b203ac083169601a45b380750fe2163c2bc8b6b03de2dc203dc08300f22d2c04180690b562dcc11d8015001600f415091971c1a02ec9f1852f16d615642bb8d3907bd01e600a808300ba01a4117864f16f22e6c15040778d0219fc5b5858f16f101d65b392a716e501ce0328015001600f46f8829d2ae901c6046811480cb0054076405d802a3a0c03480e700e210ec83d805d1f561a0413c82bb1fda3524010405d80e241ec03290790be610ec00a8e8301ce017401094b31fd901c600a8e8300d2002c073907b0cfe19ec680805d00e200847f6841720f200c432a9623012e41f439c8f5505ee340a038c015001657b4328951280cb00547418021089641a4028907b087601a407386812b0501764ea8d328083)))) (q (q (ReplayFast.packedGroup 6 0xcc077924126a203b44138829108a240c09a8c19043e23a4aa88c1c806701c40e08007183201fc18780c30346203c2f4803280ff01c40e0800700f6003460c80cb248257cc07681a1076e03ca019c0ed00663072038c00d183201fc038807b02060f0c1da80ed01e61dcc0d980cb02aa4afc0aa807100f630640068103078603b41da80f300fe030c2ae81ab147623f4477815080e301c40068bad0786307a038c09d00fe30643c9867f267601c49588559013e2f2c1e792b70281027e038807f18324ac42b387930ab2027c97483e0813f4b946084071813a306433f933b00fe00340388057076a033c06080890ee61a9407192df220601ca04ecc190452025203fc00d07da306404f807b00fe01c43f7868b07860ed405f80c11ac60f543b9892d1246168c482889b0e2e54b40f1822527ca027405182d925f21c8c058409f824a2eb46098c19011e00341e182290d16027c0b895da813f30642c2849f08a6027a092cc19045200340ac8bad0786049407980ef018603b43b981ab018e1f949ef855d267623f44fd829b2759049660c8161197e049465c41618d16058449681751ac633120b0c161183105d63458c190fde228c4968d630d66329c976829b02e905863f7950a82b30ed41db810317962ac45e840a3813a14140514135800e040c69b80c2823f01ac74140cfa57a030203ec8df009e01f200ac06b002902368fc92e7011a47b204cc58b27c60032035c15900420f6c04c847b089e01ac21d81350a32144c20680bd117a24840bf84df0b2a1374269811f019e156404780df0cfe0584037417f894202620b0c08f0fde361405a85731772597c63b4159acba055204cc3db01320032067d07b21d6437452f83091b1102662268155276e033c894851927c601ac04c40cf889a05549db851b02b21464074858108e645e4067409982c231a404c857318c5033e00b817f019e0b320bfc3bf1aed05f61b8911882f718fc7e9417582ea03b20bcd239178505d605f8cc7151232fa002c0051c31001e0028006811f00140474113800a044a084c005021105ce00284988177001405d4101800a040207dc00501f505c600285f082db0014164416b800a36920b4c0052bcd058e002821c82c30014516415d800a0a2a0adc0051add055e0028200829f001469d414b800a33a208dc0052c09033e00280ce821f001432a4103800a2f3a079c005194903be0028cbc80f7001403d40ed800a332206bc0051a45032e0028cb4818b001468d40c3800a330a05bc0cb06a902ae095903880cf030c079403d81da124c1e3827c803f19fc9f1907b0ab2185418484df1ef5002e002801f00ce008401e8587001636f407483c3016d002e00583c301d1002e00280c50c5244dc352801f01561cac3ff876d0e421a7c210800b0e1612fc08140b792ea3dec83d8ea702ee2da2055c0d7000a02ac1648087800a021c04740ab800a007c1f390e6807b035c00280c5003e008c28e803d0a0a03ba01ec00301d20f0c4ba82c921cd007e00280670062035c06280b70caa080469d85870e5602ac1f9801f0576087415e82b719da04bc3eb8033007a0cd408d85f11d4d00f63ff837b071206ec0238542803f035c06286550e5602ac03380b70b0e0a941008031066e1c3c01e8a8b2846059419e88d907ce007c7ff90bf04de216206bca7701d1019e06b873502d24534387810f0296201411e806706320b040a383a51551052e06b850301ae1c3c8a6831d029612c4551414b827603a6074801681af00140bd814b0a3a008c26f84e112ee588c89480d71be1052e32a814b0006137c8948c5282970554077d2cf0c5207d415991370a4e08d41d991cc806700cc28c8005183202540868bad0452052405a814b120620a4077851d0235052e38187f52a5a16d4661855922ad052605a81488067052c1e082a70d3600cc22b41038fa2040a033c7c5029d010e033804282ab0014062411582da0452081c66d069102ee05d8102829f1f441ac400d800a00320a6d6950f85052e1e0800c8293068c2af8d2e828f0fd409e413f86121f6209ec2b906f504b627a80028117022caf641299e0e3bac77c89b11e4d049e71f8ed91e423c1447b8ef6824b15749584025804a3182090c005016d047e7bc811d83223d52066c0050199001e003814a8237001c3664115800e05f2089c007134d0436003814e8213001c1694103800e0522080c0070b3d03fe20384f081f7001c2f140f9800e13f207bc00713e503b6003839c81d7001c4b240e9800e1cc2073c0071c510396003899881bb001c07240d9880e10aa06bc0070a910356003898481a7001c53440cf800e173a066c0070da9032e20386d2818b001c16840c1800e2c6205fc007165102c60038b168147001c590409d800e2b8a014c407005102660038b06812b001c57f4093800e2bc2044c007162502160038b308107001c5824081800e2d1a03fc007163d01ee0038b2680f3001c5854077800e2b8203ac007168101ce0038b1c80e3001c579406f800e2c42036c00715e901a60038afc80cb001c57c405f800e2bda02ec007165d01660038b4880af001c5914051800e2cca024c0cb190e267c6404043a42e397c217878c807f29340e381c8802b0054011403d8e1e094c293401580864474002851723b6005452d803d011e0f0401f867900d6) (ReplayFast.packedGroup 6 0x24a0c88fd120620a47418029009e0cec36385a2804b0f041df802480832e1c11a8c24807703340008739021e0a9400b8099000a00ec00490e71d4e05ec7ff907b00fa05dc52f809f06623dea014c8df00ce3772011c739010d00760b788de80130f941ed801500021ce4004801d0526008c09d822d022600341fa83bf000e00d4a2682e0803b00241da800c80130acc01181190752473424d80e88003003405e80430ffe0fb40008009065a0984b11876d144214ac00180d109f607f428e84e88013007400084e1017a0fb400487ff0eda1c94393860d23d2010c41f852b22ce000a004c00107e60fb405e87ff008604843a985630aca02b433184df12be23240208020800300a40048001017a1ffc06a874f140900a60008031001202f438187ff0086005c0aa874f075a158c08282b5015202b406d81a508da13543c884dd0aa10066047867f01be05e40374009800200c41f680bd0ffe010c00b80150c160cbca1a8013003202841d08009037a0e9c24194ee803300041978007002a00c41f680430fb21f3417d95ec80030fb405e8043002e006402d83b300520054890811b02d205540a78011025e18846f7829313be04c401995172a220a6c0004029817a016c1d983f3078200641f687ff0086005c025807b00c6593c38782530e5605941ba852d02ce011c64c80290986002c099855a80c70fb4025805b076600641f9807f0416018a03fc0bd00320fb43a9804b07e61ffc2a0801c80f70fb402580bd00b60ecc1f98019002e080c102825300c7055c17a405b8032025c1f68ced000d00661f983ed017a1ffc0218a210a561db44bb87250032012c07a84cb000501561848acc803704fc2bd4019802a02f41f687ff0eda1c9c295883f0086055400783b3030a006400d9457002e175c12c8510801f0054003911d001e10dc03f80c8805b295c06482fb0059011618b83a3282d010e19f80bd008604346308155000a023c0418c5b04524ac42b3933b2d4a0fdc6294043817a0034012870307820fb402183d323da16540744043801a00941f683c10e06001c07c851d19da0f0400383ed0e060edc26f89e11ab6294c1f881d704f100f618b800680770014128808f002e0554041803b18b6506411488ff2d4a21cc62a8ddf04fe0a7a01dc083001a023c63087e3000a145408380bd0076009c5da86a118b2015c6cd8c528077145428b83bf000e2e1ca5b402781ce01ea00bc65b002e14540b589d5002a009c0838043007a00ea021c027002e03348bc800d0a2a05ac083880502aa08f4022825b13aa010c01b809102520154095908680ab26c482b829b200d010e00b851502d60054013803da2f2126c070815b0086114200bc017004e126a00bc03d2bb2005a01ec03d002f009c00e8017020e033412d8063001a05548bc83f507e60114567800707820efc1d9840901ba02d405d80590a6e017201ec2b101e22a7c05782a70212052c1fa803d05cd012e19a82e1000d011615b831709de04f2013c00d019a0fd40448155057226bc013800726be44746d9801306f601147aa8d352c7a0c0c0558ee6808b2b3c0034027801a0efc02284a107e60ecc01384930a8e141a013c089001a0f041d9831704b6041c00a804509420554269809d066e161c139914d004e14640b18976804f022418b825b020e0bdc00a8045094211ec4d7816b040e11440da8185242e11a40258095005203f402a8f7d20aa111c01382df110e51ac0104055862e015436186c5209d015618b82f7002a016c010884d1362015473d409588f60bdc083825b062e012c0da802b04b2036435f805b0042454c45b88bd233a248439f905526924142048c60f0251016e12d8107006e047405e404b9eaa34d4b1e804b116e46742878e43015501160068045012a055415b82b9135e016c2708031020e00341f683ad03720fd41f986b70066161c8f385ad0f52145c28d816c80b70fd41f6810700b601ac0058091004612ac08887cf0779025604a800d0a2a03e4022870302aa0ae44d781a50e9e13741de83f308b20d04108878f1c59025671980458112055415b82b9001a0254022911d04be17542eb83f304b60fd41e083b3014613946ae86e306020d4c0a140a3822e132437183530601027e1be8006808b0254044800d07ea0fb41f980130022055415b82b9135e011412e81470bae11dc55285b3079d011602280130022003c1e083b3062e096404e838301fe0d4c2ce86e2813b09ec3da84aa812b0224006823104b60efc12e911d0bae004487c84770b020782044c9af003900ce0198b6a80ff04e452b407b976a023c62a8c610436020a038c08f00e22d2a039cf67061242ca038cb5700ee48e45d18da3173d015e3f1856d05fe24b44a992ac806701dc05c8016800f003400393e30b1a003400393e30aea001c04c8100800f306403881c1000e16ac01980bf079e48e42ac81410abe331495b919f197e114c19440338066015c03d807f00e611942c1849680ff00341db807b0182001c03881c1183203ac16a407b82aa015c60c8071000e48e42b48033257e304202bc033001a0edc60c80070fde01c402b92390abe305a02bc0c100ae06843be89b7111223f4229889b263244dc044403380e200cc05a80948067025460c8033120620a49a88c1280673064a0c8007983201c40e0807b000e)) (q (ReplayFast.packedGroup 5 0x146428d8501000201ac005809b178e2f14a699458802b004c000851b01ca006c33f96a50a320574280806b00ee0074005801f00da01a403280930ee6005200fc67f0a6e462c99d805d061e014200ec0850a6e017a00dc06f00261464047801d28324ccc05a88fd029a21dc0638c7700163254005815d2516052400d830f194100760008bc28037334464f8059235e031200ac71d0d1a0f640fb85a311d6248ca2c93f10d5d004e289801b0026146406b40138036004c28981550a0202f403c8c7901a6005429280b5191a2dcc0a983b7001630e463883d50342169200dc01b0a26146c5b9401b8e72004c28985010002045400d808f0fd201e463c8c8d016a1c740a987fb0782001c091809f227a49f437281a30b66320200dc08f002b19fc0aa8079016a015c6d185cd18d2320495f8c708027144c5de8001801e0efc1da800114f6130c1fa8231057e001c1f68113002619bc02983f50002005c0aa801301b6158c2f385df077e0ed40528231057e0fb433084f90a32051405b873680270ed41df800114f60fd411882bf239a001c1f680130276077c4b8895f0a3213846bb82cd0465004e15f800705c213745404001877e001c1da83ed002a000412d825d223a176400982f3003634ca000c155000201ac1528015077e001c00b863d00c20a0c20d830903a6133c02681df13a611646c891710481006e02a8f7d05fa3adc79f829b1ea100560aa803107da0efc1528001087601ac9af81b909c2005c030841b1c621adc03e400f80020552005c01727390026047923900ed001600b802120f63fb400e90788007000408f843b054a005c8328fef210e17dc9b48412800300341f680030016000400280230e72043c00481b88017000c000800500461ce4087810b19a9000e005825b020e005400080050e72043c00b95ed0006006c00383b3062e376c0cc84ff174d002e000800500461ce4087800b0372439c83c8015020e096c04786810042006c01e808a80170fcc1fa80010e72002c29380010e72043c002800f0aca04b42b1400f89ee000a005c2b307e60fd40008739021e0014004800b020e096c8f3819d0b0e11ac0af8045003e0ecc1d58007001e120c016401f80021ce40878221030a0044905400b80021ce4087800500463652002c00d002e00946ef800507820efc0134005801a03340128d33011e005c6ef8c550d16000439c810f000e2e1c612800b0052001463090e7003e05b2014c0170b2a0232012c00d07e60fd406680010e72005c159803b18b6009401a80412066000439c810f019a41e4047907b0d5619d431886351bc2005c7f68083045227f450087e9054a) (q (ReplayFast.packedGroup 4 0xbc001401782ba03942ac85b711fe21cc0038019012e094400b801b088e000a00dcf7d006e1d0404f8172802f06d400b8073054600e420990eb061200dc79e88d11ca500261f68009000d006614181d3061209e2008c005002a0e8c1db80130002137c26b8b8b27da004422c4015801600141d98007076e0fb40098001002a137c26b93ed0022096c1234015801600141d98007076e0fb4009851900020b8404b911d0056000c2ac80098012027c7aa8be3024612845db4009894200ca001c00300ee023c00492b116b9000e0aa85b1013e0064001401189420822005c0050766001c1db83f507da140400985b10a32000400b806b0062138426e84d527da002c00a84bd0c1650d4008923b094202cc4af8033176e049c05a801a802b00fc024801880170e8c18f86b700e1001628c801507820fb428d80150016001c0aa801d054a007c2ca803319da027c1288097000a04da00fc00723da356c00f8a7d19d9007e00b8d3305864ddc5b1401d802a1fec005851b000236cc4f084df06421eca00dc0a700ea5ac4040400b802a146c00987030e22001c372808f0fde00040aa800b070e02f438b80f7120224fc0be807716960f2c5b64015811e006c00980010b6219fc00a92ff01f6006c00980152832240c49492cd0c5e240447392ff2666) (ReplayFast.packedGroup 1 0x34007851b00261464002800100d610ec1f683b3076e001c00580150746004400c80970012156400b8e831eaa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33302 : (runProg 6 (evenMask 217) (s33302,get4 s33302 0) p33302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h40 h70 h84 h86 h88 h94 h98 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33302 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3298 127),(R (R Z7382 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z746 79),(R (R Z4215 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5218 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6568 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3555,Z7677,(R Z167 u20 20)⟩,⟨(R u22 Z1025 22),Z4538,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1931,(R (R Z5303 u20 20) u84 84),Z1931,Z1931⟩,⟨(R u22 Z2769 22),Z6820,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u1 Z411 1),Z3760,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1297,(R (R Z4771 u20 20) u84 84),Z1297,Z1297⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5779,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u106 Z3001 106),(R (R Z6993 u70 70) u98 98),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z594,Z3996,Z594,Z594⟩,⟨Z1426,Z4982,Z1426,Z1426⟩,⟨(R u106 Z2381 106),Z6148,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3152 127),(R Z7170 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3378,Z7458,(R u65 Z28 65)⟩,⟨(R u15 Z763 15),Z4320,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1774,(R (R Z5235 u20 20) u84 84),Z1774,Z1774⟩,⟨(R u113 Z2623 113),(R (R (R Z6645 u40 40) u104 104) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3594,(R (R (R (R Z7752 u40 40) u98 98) u104 104) u118 118),(R u1 Z206 1)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z4600,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),Z5502,(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u127 Z2849 127),Z6859,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z470,Z3823,Z470,Z470⟩,⟨Z1324,Z4820,Z1324,Z1324⟩,⟨(R u108 Z2286 108),Z5865,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u63 Z3030 63),(R Z7031 u70 70),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4064,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1471 u30 30),Z5050,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6236,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3200 u30 30),Z7223,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,(R Z7593 u98 98),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4389,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1828,(R (R Z5258 u20 20) u84 84),Z1828,Z1828⟩,⟨Z2679,(R Z6728 u70 70),Z2679,Z2679⟩⟩,⟨⟨(R u15 Z302 15),Z3641,(R (R Z7781 u40 40) u104 104),(R u15 Z302 15)⟩,⟨Z1174,Z4680,Z1174,Z1174⟩,⟨Z2096,Z5577,Z2096,Z2096⟩,⟨(R u49 Z2914 49),(R Z6902 u70 70),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u106 Z501 106),Z3861,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1366,Z4870,Z1366,Z1366⟩,⟨Z2326,Z5972,Z2326,Z2326⟩,⟨Z3086,Z7070,Z3086,Z3086⟩⟩,⟨⟨Z671,Z4116,Z671,Z671⟩,⟨(R u94 Z1539 94),(R (R Z5071 u20 20) u84 84),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2504 u104 104),(R (R Z6323 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3243 63),Z7261,(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,(R Z7646 u98 98),(R u65 Z127 65)⟩,⟨(R Z914 u84 84),Z4464,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1894,(R (R Z5276 u20 20) u84 84),Z1894,Z1894⟩,⟨(R u49 Z2712 49),(R (R Z6757 u40 40) u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3697,(R (R Z7827 u40 40) u104 104),(R u79 Z344 79)⟩,⟨Z1260,(R (R Z4734 u20 20) u84 84),Z1260,Z1260⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5722,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u113 Z2958 113),(R (R (R Z6939 u40 40) u70 70) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z544 79),Z3886,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1395,(R (R Z4923 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2356,(R (R Z6062 u70 70) u98 98),Z2356,Z2356⟩,⟨Z3112,(R Z7131 u98 98),Z3112,Z3112⟩⟩,⟨⟨(R Z719 u70 70),Z4184,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5156,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),(R (R Z6465 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),Z7295,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3317,(R Z7424 u98 98),(R u1 Z9 1)⟩,⟨(R u79 Z750 79),(R (R Z4224 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1724,(R (R Z5222 u20 20) u84 84),Z1724,Z1724⟩,⟨(R u113 Z2571 113),Z6588,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z180,Z3561,(R Z7687 u118 118),Z180⟩,⟨Z1064,Z4548,Z1064,Z1064⟩,⟨Z1941,(R (R Z5307 u20 20) u84 84),Z1941,Z1941⟩,⟨(R u63 Z2811 63),(R Z6839 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3764,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1304,(R (R Z4779 u20 20) u84 84),Z1304,Z1304⟩,⟨(R u108 Z2274 108),Z5787,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3006,(R (R (R Z6999 u70 70) u98 98) u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u108 Z601 108),Z4012,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1433,Z5007,Z1433,Z1433⟩,⟨(R u106 Z2385 106),Z6172,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3163 127),(R Z7186 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3395,(R (R Z7473 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u15 Z767 15),Z4336,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1789,(R (R Z5243 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2634 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3614,(R Z7763 u98 98),(R u65 Z237 65)⟩,⟨(R Z1151 u24 24),Z4612,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z1999 u40 40),Z5533,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2859,(R (R Z6868 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z483 u42 42),Z3829,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1328,Z4825,Z1328,Z1328⟩,⟨Z2295,Z5872,Z2295,Z2295⟩,⟨(R u127 Z3050 127),Z7038,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4078,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u94 Z1481 94),Z5056,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6260,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3210 94),Z7229,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩,⟨⟨⟨Z88,Z3456,(R (R Z7598 u40 40) u104 104),Z88⟩,⟨(R u113 (R u65 Z847 65) 113),Z4404,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5263 u20 20) u84 84),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2687,(R Z6738 u98 98),Z2687,Z2687⟩⟩,⟨⟨(R u15 Z314 15),Z3652,(R Z7794 u118 118),(R u15 Z314 15)⟩,⟨(R u88 Z1218 88),Z4696,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2108 u42 42),Z5585,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2927 49),(R Z6908 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u106 Z505 106),Z3866,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1375,Z4875,Z1375,Z1375⟩,⟨Z2338,Z5996,Z2338,Z2338⟩,⟨(R Z3096 u44 44),(R Z7097 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z692 u30 30),Z4136,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z5106,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u49 Z2515 49),Z6348,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),(R (R Z7265 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z139,Z3505,(R (R Z7653 u40 40) u104 104),Z139⟩,⟨Z937,Z4484,Z937,Z937⟩,⟨Z1901,(R (R Z5281 u20 20) u84 84),Z1901,Z1901⟩,⟨(R u113 Z2738 113),Z6781,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z354,Z3721,(R (R Z7831 u40 40) u104 104),Z354⟩,⟨Z1265,Z4742,Z1265,Z1265⟩,⟨Z2203,Z5749,Z2203,Z2203⟩,⟨Z2976,(R (R (R Z6964 u40 40) u70 70) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z557 79),Z3922,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1401,(R (R Z4927 u20 20) u84 84),Z1401,Z1401⟩,⟨Z2363,(R Z6080 u70 70),Z2363,Z2363⟩,⟨(R u108 Z3116 108),(R Z7136 u98 98),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4198 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1629 u30 30),Z5164,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2535 113),(R Z6488 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),(R (R Z7325 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3324,Z7431,(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R (R Z4239 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1735,(R (R Z5226 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u49 Z2595 49),Z6608,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3577,(R (R Z7739 u98 98) u118 118),(R Z190 u84 84)⟩,⟨(R Z1072 u86 86),Z4568,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1945 u40 40),(R (R Z5311 u20 20) u84 84),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2821 63),(R Z6847 u98 98),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3774,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1315 94),(R (R Z4783 u20 20) u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u108 Z2278 108),Z5810,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u106 Z3010 106),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z605,Z4032,Z605,Z605⟩,⟨(R Z1442 u84 84),Z5021,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2389,(R Z6194 u98 98),Z2389,Z2389⟩,⟨Z3175,(R (R Z7195 u40 40) u104 104),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,(R Z7568 u98 98),(R u1 Z38 1)⟩,⟨(R u79 Z787 79),Z4356,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1812,(R (R Z5247 u20 20) u84 84),Z1812,Z1812⟩,⟨Z2652,(R Z6713 u70 70),Z2652,Z2652⟩⟩,⟨⟨Z251,Z3618,(R Z7767 u98 98),Z251⟩,⟨(R u88 Z1156 88),Z4620,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2016,Z5554,Z2016,Z2016⟩,⟨(R (R Z2882 u24 24) u40 40),Z6882,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z488,Z3842,Z488,Z488⟩,⟨(R u94 Z1333 94),Z4841,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2313,Z5906,Z2313,Z2313⟩,⟨(R u127 Z3061 127),Z7044,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4088,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,(R (R Z5061 u20 20) u84 84),Z1499,Z1499⟩,⟨Z2454,Z6272,Z2454,Z2454⟩,⟨(R u94 Z3222 94),Z7237,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3463,(R (R Z7615 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z864,Z4428,Z864,Z864⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5267 u20 20) u84 84),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R Z2696 u84 84),Z6745,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u15 Z320 15),Z3668,(R (R (R Z7801 u40 40) u104 104) u118 118),(R u15 Z320 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4712,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2135,Z5679,Z2135,Z2135⟩,⟨(R u113 Z2940 113),(R Z6916 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3875,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1382,Z4909,Z1382,Z1382⟩,⟨Z2343,Z6008,Z2343,Z2343⟩,⟨Z3101,(R Z7105 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R Z696 u30 30),Z4152,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z5114,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u49 Z2519 49),(R (R Z6423 u40 40) u104 104),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3254 127),(R (R Z7275 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z154,Z3527,Z7663,Z154⟩,⟨Z960,Z4508,Z960,Z960⟩,⟨Z1918,(R (R Z5288 u20 20) u84 84),Z1918,Z1918⟩,⟨(R u113 Z2745 113),Z6790,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3735,(R Z7852 u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨Z1285,Z4753,Z1285,Z1285⟩,⟨(R Z2214 u44 44),Z5756,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2988 u42 42),(R Z6974 u70 70),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z568,Z3950,Z568,Z568⟩,⟨Z1410,(R (R Z4932 u20 20) u84 84),Z1410,Z1410⟩,⟨(R Z2370 u42 42),Z6112,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3127 63),Z7144,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4204 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u94 Z1645 94),Z5189,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2541,(R Z6540 u98 98),Z2541,Z2541⟩,⟨(R u63 Z3273 63),(R Z7354 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,(R (R (R Z7446 u40 40) u98 98) u104 104),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),(R (R Z4248 u20 20) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1770,(R (R Z5231 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u49 Z2609 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z194,Z3585,(R (R Z7746 u98 98) u118 118),Z194⟩,⟨(R u22 Z1083 22),Z4584,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z5460,(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R u127 Z2840 127),Z6852,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3799,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1320 94),Z4814,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5814,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3019 63),(R (R (R Z7018 u40 40) u70 70) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4048,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1446 u84 84),Z5026,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u106 Z2393 106),Z6212,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3189,Z7215,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3432,(R Z7576 u118 118),(R u1 Z42 1)⟩,⟨(R u79 Z792 79),Z4376,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1817,(R (R Z5254 u20 20) u84 84),Z1817,Z1817⟩,⟨Z2664,(R (R Z6721 u70 70) u98 98),Z2664,Z2664⟩⟩,⟨⟨(R u22 Z263 22),Z3633,Z7773,(R u22 Z263 22)⟩,⟨(R u88 Z1162 88),Z4640,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2028 u104 104),Z5561,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u88 Z2892 88),(R Z6889 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z496,Z3854,Z496,Z496⟩,⟨Z1343,Z4857,Z1343,Z1343⟩,⟨Z2317,(R Z5956 u70 70),Z2317,Z2317⟩,⟨Z3071,(R Z7051 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z658 79),Z4104,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 Z1532 94),(R (R Z5065 u20 20) u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R Z2478 u40 40),Z6301,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3234 63),(R Z7254 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,Z7631,(R u65 Z116 65)⟩,⟨Z910,Z4448,Z910,Z910⟩,⟨Z1879,(R (R Z5272 u20 20) u84 84),Z1879,Z1879⟩,⟨Z2700,Z6751,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z335 79),Z3683,(R (R Z7819 u40 40) u104 104),(R u79 Z335 79)⟩,⟨Z1235,Z4724,Z1235,Z1235⟩,⟨(R u106 Z2168 106),Z5716,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2952 113),(R Z6928 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3881,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1390,Z4917,Z1390,Z1390⟩,⟨Z2348,(R Z6036 u70 70),Z2348,Z2348⟩,⟨Z3108,(R Z7116 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u94 Z707 94),Z4168,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5144,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),Z6448,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),Z7289,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z163,Z3538,(R (R Z7670 u40 40) u104 104),Z163⟩,⟨(R Z966 u84 84),Z4520,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1923,(R (R Z5299 u20 20) u84 84),Z1923,Z1923⟩,⟨(R u22 Z2762 22),(R (R Z6811 u40 40) u104 104),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u88 Z396 88),Z3747,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1290,Z4762,Z1290,Z1290⟩,⟨(R u108 Z2225 108),Z5760,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u106 Z2994 106),(R Z6979 u70 70),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z587 u44 44),Z3976,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1420 u20 20),(R (R Z4936 u20 20) u84 84),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2377,Z6136,Z2377,Z2377⟩,⟨(R u63 Z3138 63),(R (R Z7155 u40 40) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4211 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,(R (R Z5211 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u49 Z2545 49),(R (R Z6561 u98 98) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3293 127),(R (R Z7363 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3299 127),Z7411,(R u1 Z5 1)⟩,⟨(R u79 Z747 79),(R (R Z4216 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5219 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),Z6572,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z172,Z3557,(R Z7683 u118 118),Z172⟩,⟨(R u22 Z1032 22),Z4540,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1932,(R (R Z5304 u20 20) u84 84),Z1932,Z1932⟩,⟨(R u22 Z2773 22),(R (R Z6822 u40 40) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3761,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1298,(R (R Z4773 u20 20) u84 84),Z1298,Z1298⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5781,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u106 Z3003 106),(R (R (R (R Z6994 u40 40) u70 70) u98 98) u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u108 Z595 108),Z4000,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1427,Z4991,Z1427,Z1427⟩,⟨Z2382,Z6156,Z2382,Z2382⟩,⟨(R u127 Z3153 127),Z7171,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3380,(R Z7459 u118 118),(R u65 Z29 65)⟩,⟨(R u15 Z764 15),Z4324,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1782,(R (R Z5236 u20 20) u84 84),Z1782,Z1782⟩,⟨(R u113 Z2624 113),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3595,(R (R (R Z7753 u40 40) u98 98) u104 104),(R u1 Z207 1)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),Z4604,(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z1989,Z5512,Z1989,Z1989⟩,⟨(R u127 Z2850 127),Z6860,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z471,Z3826,Z471,Z471⟩,⟨(R u94 Z1325 94),Z4821,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u108 Z2287 108),Z5869,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3037 63),(R (R Z7032 u70 70) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4068,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1478 94),Z5053,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6244,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3201 u30 30),Z7224,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3451,(R Z7594 u98 98),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4392,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1834,(R (R Z5259 u20 20) u84 84),Z1834,Z1834⟩,⟨Z2681,(R (R Z6729 u70 70) u118 118),Z2681,Z2681⟩⟩,⟨⟨(R u15 Z305 15),Z3642,Z7784,(R u15 Z305 15)⟩,⟨Z1181,Z4684,Z1181,Z1181⟩,⟨(R Z2104 u42 42),Z5578,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2920 49),(R Z6904 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z502,Z3862,Z502,Z502⟩,⟨Z1369,Z4872,Z1369,Z1369⟩,⟨Z2328,Z5980,Z2328,Z2328⟩,⟨(R Z3092 u44 44),(R (R Z7075 u40 40) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z676,Z4120,Z676,Z676⟩,⟨(R u94 Z1542 94),(R (R Z5072 u20 20) u84 84),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2509 49),Z6328,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),Z7262,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,(R Z7649 u98 98),(R u65 Z128 65)⟩,⟨(R Z915 u86 86),Z4468,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1896,(R (R Z5277 u20 20) u84 84),Z1896,Z1896⟩,⟨(R u49 Z2713 49),Z6761,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3703,(R (R (R Z7828 u40 40) u104 104) u118 118),(R u79 Z346 79)⟩,⟨Z1261,Z4737,Z1261,Z1261⟩,⟨(R u106 Z2181 106),Z5723,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2961,(R Z6942 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z545 79),Z3898,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1397,(R (R Z4924 u20 20) u84 84),Z1397,Z1397⟩,⟨Z2357,(R Z6068 u70 70),Z2357,Z2357⟩,⟨(R u108 Z3113 108),(R Z7133 u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z726 15),Z4188,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1606,Z5160,Z1606,Z1606⟩,⟨(R u113 Z2532 113),(R (R Z6468 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),Z7298,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3318,Z7425,(R u1 Z15 1)⟩,⟨(R u79 Z751 79),(R (R Z4232 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1725,(R (R Z5223 u20 20) u84 84),Z1725,Z1725⟩,⟨(R u113 Z2576 113),(R Z6596 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z185,Z3564,(R Z7733 u98 98),Z185⟩,⟨Z1065,Z4552,Z1065,Z1065⟩,⟨Z1942,(R (R Z5308 u20 20) u84 84),Z1942,Z1942⟩,⟨(R u63 Z2814 63),(R (R (R Z6841 u40 40) u98 98) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3765,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1308,(R (R Z4780 u20 20) u84 84),Z1308,Z1308⟩,⟨(R u108 Z2275 108),Z5803,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u106 Z3007 106),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z602,Z4016,Z602,Z602⟩,⟨Z1436,Z5008,Z1436,Z1436⟩,⟨(R u106 Z2386 106),Z6176,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3164 127),Z7189,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z35,Z3397,(R Z7484 u118 118),Z35⟩,⟨(R u15 Z768 15),Z4340,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1797,(R (R Z5244 u20 20) u84 84),Z1797,Z1797⟩,⟨(R u113 Z2635 113),(R Z6668 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3615,(R (R Z7764 u98 98) u118 118),(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),Z4613,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2001 u40 40),Z5542,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2860,Z6870,Z2860,Z2860⟩⟩,⟨⟨(R Z484 u42 42),Z3830,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1329,Z4827,Z1329,Z1329⟩,⟨Z2300,Z5874,Z2300,Z2300⟩,⟨(R u127 Z3051 127),Z7040,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4080,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1482 94),(R (R Z5058 u20 20) u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6264,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3213 94),(R (R Z7231 u40 40) u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3458,Z7602,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4408,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z1852 108),(R (R Z5264 u20 20) u84 84),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2690,Z6739,Z2690,Z2690⟩⟩,⟨⟨(R u15 Z315 15),Z3654,Z7795,(R u15 Z315 15)⟩,⟨(R u88 Z1228 88),Z4700,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2110 106),Z5599,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2929 49),(R (R (R Z6910 u40 40) u70 70) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z506,Z3868,Z506,Z506⟩,⟨Z1376,(R (R Z4904 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2339,Z6000,Z2339,Z2339⟩,⟨(R Z3097 u44 44),Z7098,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z693,Z4140,Z693,Z693⟩,⟨(R u94 Z1549 94),Z5110,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2516 49),Z6404,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3251 127),Z7268,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z141,Z3506,Z7657,Z141⟩,⟨(R Z940 u20 20),Z4496,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1906,(R (R Z5282 u20 20) u84 84),Z1906,Z1906⟩,⟨(R u113 Z2739 113),(R Z6783 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z364,Z3722,(R (R (R Z7832 u40 40) u104 104) u118 118),Z364⟩,⟨Z1274,Z4747,Z1274,Z1274⟩,⟨Z2204,Z5751,Z2204,Z2204⟩,⟨Z2978,(R Z6968 u70 70),Z2978,Z2978⟩⟩,⟨⟨Z562,Z3934,Z562,Z562⟩,⟨Z1404,(R (R Z4928 u20 20) u84 84),Z1404,Z1404⟩,⟨Z2364,(R Z6100 u70 70),Z2364,Z2364⟩,⟨(R u108 Z3117 108),(R (R Z7138 u40 40) u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4199 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5183,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2537 113),Z6492,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3270 63),(R Z7333 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R Z7432 u118 118),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),(R (R Z4240 u20 20) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1736 u42 42),(R (R Z5227 u20 20) u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2596 49),(R Z6624 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3578,(R Z7740 u98 98),(R Z191 u84 84)⟩,⟨(R Z1074 u86 86),Z4572,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1946 u40 40),(R (R Z5312 u20 20) u84 84),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2826 63),Z6848,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3793,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1316,Z4799,Z1316,Z1316⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5811,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u106 Z3011 106),(R Z7012 u70 70),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u108 Z606 108),Z4036,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1443,Z5023,Z1443,Z1443⟩,⟨Z2390,(R Z6196 u98 98),Z2390,Z2390⟩,⟨Z3177,Z7198,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R (R Z7571 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z788 79),Z4360,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1813,(R (R Z5248 u20 20) u84 84),Z1813,Z1813⟩,⟨Z2655,(R Z6714 u70 70),Z2655,Z2655⟩⟩,⟨⟨(R u22 Z259 22),Z3619,(R (R Z7768 u98 98) u118 118),(R u22 Z259 22)⟩,⟨(R u88 Z1158 88),Z4628,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2024 u104 104),Z5555,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6884 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z489 106),Z3843,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1334,Z4844,Z1334,Z1334⟩,⟨Z2314,Z5918,Z2314,Z2314⟩,⟨(R u127 Z3062 127),(R (R Z7046 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4092,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 Z1527 94),(R (R Z5062 u20 20) u84 84),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6280,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R Z3224 u118 118),(R Z7248 u98 98),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3464,(R (R (R Z7616 u40 40) u104 104) u118 118),(R u1 Z101 1)⟩,⟨(R u22 Z881 22),Z4432,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1871,(R (R Z5268 u20 20) u84 84),Z1871,Z1871⟩,⟨(R Z2697 u84 84),(R Z6746 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u79 Z328 79),Z3672,(R (R Z7802 u40 40) u104 104),(R u79 Z328 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4714,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5699,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u113 Z2943 113),(R Z6917 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3878,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1387,Z4910,Z1387,Z1387⟩,⟨Z2344,Z6016,Z2344,Z2344⟩,⟨(R u108 Z3105 108),(R Z7108 u98 98),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z697 u30 30),Z4153,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5116,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),(R (R Z6424 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),(R (R (R Z7276 u40 40) u104 104) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z156,Z3528,(R Z7665 u118 118),Z156⟩,⟨Z961,Z4512,Z961,Z961⟩,⟨Z1919,(R (R Z5289 u20 20) u84 84),Z1919,Z1919⟩,⟨(R Z2750 u118 118),(R Z6791 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3739,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1286,Z4754,Z1286,Z1286⟩,⟨(R u108 Z2217 108),Z5757,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2989 u42 42),(R (R (R Z6975 u40 40) u70 70) u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z576,Z3954,Z576,Z576⟩,⟨Z1413,(R (R Z4933 u20 20) u84 84),Z1413,Z1413⟩,⟨(R Z2373 u42 42),Z6120,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3128 63),(R (R Z7145 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4208 u20 20) u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5192,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2542 49),(R (R (R Z6543 u40 40) u98 98) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),(R (R (R Z7355 u40 40) u98 98) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R Z7450 u98 98),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),(R (R Z4250 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1771,(R (R Z5232 u20 20) u84 84),Z1771,Z1771⟩,⟨(R u49 Z2610 49),(R (R Z6639 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,(R (R (R Z7748 u40 40) u98 98) u104 104),(R u1 Z195 1)⟩,⟨(R u22 Z1086 22),Z4588,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),Z5464,(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u127 Z2841 127),(R Z6854 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z455,Z3800,Z455,Z455⟩,⟨(R u94 Z1321 94),Z4815,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5815,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3023 63),(R (R (R Z7019 u40 40) u70 70) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4052,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1447,Z5027,Z1447,Z1447⟩,⟨Z2394,Z6220,Z2394,Z2394⟩,⟨Z3194,(R Z7217 u98 98),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3433,(R Z7588 u98 98),(R u1 Z43 1)⟩,⟨(R u79 Z793 79),Z4380,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1818,(R (R Z5255 u20 20) u84 84),Z1818,Z1818⟩,⟨(R Z2670 u20 20),(R Z6722 u70 70),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u22 Z267 22),Z3635,(R (R Z7778 u40 40) u104 104),(R u22 Z267 22)⟩,⟨Z1167,Z4644,Z1167,Z1167⟩,⟨Z2029,Z5562,Z2029,Z2029⟩,⟨(R u88 Z2903 88),(R (R (R Z6894 u40 40) u70 70) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u106 Z498 106),Z3858,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1356,Z4864,Z1356,Z1356⟩,⟨Z2318,Z5960,Z2318,Z2318⟩,⟨Z3073,(R (R Z7061 u40 40) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z659 79),Z4106,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 Z1533 94),(R (R Z5068 u20 20) u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6304,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3237 63),(R (R Z7255 u98 98) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R Z7643 u98 98),(R u65 Z117 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4452,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1880,(R (R Z5273 u20 20) u84 84),Z1880,Z1880⟩,⟨(R u49 Z2701 49),Z6752,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3684,(R (R Z7820 u40 40) u104 104),(R u79 Z340 79)⟩,⟨Z1239,Z4728,Z1239,Z1239⟩,⟨(R u106 Z2172 106),Z5717,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2953 113),(R (R Z6930 u70 70) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3882,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1392,Z4919,Z1392,Z1392⟩,⟨Z2350,(R Z6040 u70 70),Z2350,Z2350⟩,⟨(R u108 Z3109 108),(R Z7128 u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u94 Z709 94),Z4172,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5146,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6456 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),(R Z7290 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3540,(R (R (R Z7671 u40 40) u104 104) u118 118),(R Z164 u20 20)⟩,⟨(R Z967 u84 84),Z4524,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,(R (R Z5300 u20 20) u84 84),Z1924,Z1924⟩,⟨(R u22 Z2766 22),Z6815,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3756,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1291,Z4764,Z1291,Z1291⟩,⟨Z2235,Z5764,Z2235,Z2235⟩,⟨Z2995,(R (R Z6980 u70 70) u118 118),Z2995,Z2995⟩⟩,⟨⟨(R Z588 u44 44),Z3980,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1421,Z4955,Z1421,Z1421⟩,⟨Z2378,Z6140,Z2378,Z2378⟩,⟨(R u63 Z3139 63),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4212 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5212 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),(R (R Z6562 u98 98) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),(R Z7368 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3300 127),(R (R Z7416 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z748 79),(R (R Z4218 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5220 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),(R (R Z6576 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z174,Z3559,Z7684,Z174⟩,⟨Z1049,Z4544,Z1049,Z1049⟩,⟨Z1933,(R (R Z5305 u20 20) u84 84),Z1933,Z1933⟩,⟨Z2774,Z6826,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z415 1),Z3762,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1302,(R (R Z4774 u20 20) u84 84),Z1302,Z1302⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5782,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3004,(R (R Z6997 u70 70) u98 98),Z3004,Z3004⟩⟩,⟨⟨Z599,Z4004,Z599,Z599⟩,⟨Z1430,Z4998,Z1430,Z1430⟩,⟨Z2383,(R Z6164 u118 118),Z2383,Z2383⟩,⟨(R u127 Z3154 127),Z7173,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3392,(R (R Z7471 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),Z4328,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1783,(R (R Z5237 u20 20) u84 84),Z1783,Z1783⟩,⟨(R u113 Z2632 113),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3596,(R Z7755 u98 98),(R u65 Z232 65)⟩,⟨Z1129,Z4605,Z1129,Z1129⟩,⟨Z1990,Z5529,Z1990,Z1990⟩,⟨(R u127 Z2852 127),(R (R Z6866 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z481 u42 42),Z3827,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u94 Z1326 94),Z4822,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u108 Z2288 108),Z5870,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u127 Z3045 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4072,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u94 Z1479 94),Z5054,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6248,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3202 u30 30),(R Z7225 u118 118),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,(R (R Z7595 u98 98) u118 118),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4397,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5260 u20 20) u84 84),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2684,Z6731,Z2684,Z2684⟩⟩,⟨⟨(R u15 Z308 15),Z3649,Z7791,(R u15 Z308 15)⟩,⟨(R u88 Z1216 88),Z4688,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2105 u42 42),Z5580,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2921 49),(R Z6905 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z503 106),Z3863,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1370,Z4873,Z1370,Z1370⟩,⟨Z2329,Z5984,Z2329,Z2329⟩,⟨(R Z3094 u44 44),Z7079,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z682,(R (R Z4124 u20 20) u84 84),Z682,Z682⟩,⟨(R u94 Z1545 94),Z5096,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2511 49),Z6336,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),(R Z7263 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,(R (R Z7650 u98 98) u118 118),(R u65 Z129 65)⟩,⟨Z917,Z4472,Z917,Z917⟩,⟨Z1899,(R (R Z5279 u20 20) u84 84),Z1899,Z1899⟩,⟨(R u49 Z2717 49),(R Z6762 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z349,Z3716,(R (R Z7829 u40 40) u104 104),Z349⟩,⟨Z1262,Z4738,Z1262,Z1262⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5724,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z2965,(R Z6943 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z550 79),Z3902,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1398,(R (R Z4925 u20 20) u84 84),Z1398,Z1398⟩,⟨Z2358,(R (R (R Z6075 u40 40) u70 70) u104 104),Z2358,Z2358⟩,⟨(R u108 Z3114 108),(R Z7134 u98 98),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4196 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5161,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2533 113),Z6472,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),(R (R Z7300 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,Z7426,(R u1 Z18 1)⟩,⟨(R u79 Z752 79),(R (R Z4236 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1733 u42 42),(R (R Z5224 u20 20) u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R Z2593 u98 98) u118 118),Z6600,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩⟩,⟨⟨(R Z188 u84 84),Z3566,(R (R (R Z7734 u40 40) u98 98) u104 104),(R Z188 u84 84)⟩,⟨(R Z1070 u86 86),Z4556,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1943,(R (R Z5309 u20 20) u84 84),Z1943,Z1943⟩,⟨(R u63 Z2815 63),(R Z6844 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3771,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1311 u30 30),(R (R Z4781 u20 20) u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u108 Z2276 108),Z5804,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u106 Z3008 106),(R Z7006 u70 70),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z603,Z4020,Z603,Z603⟩,⟨Z1439,Z5011,Z1439,Z1439⟩,⟨(R u106 Z2387 106),Z6184,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3165 127),(R Z7192 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3399,(R Z7486 u118 118),(R u1 Z36 1)⟩,⟨(R u79 Z785 79),Z4348,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1798,(R (R Z5245 u20 20) u84 84),Z1798,Z1798⟩,⟨(R u113 Z2636 113),Z6672,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3616,(R Z7765 u98 98),(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),Z4616,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2002 u40 40),Z5551,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2880 u40 40),Z6871,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z485 u42 42),Z3831,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u94 Z1331 94),Z4836,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2302,Z5886,Z2302,Z2302⟩,⟨(R u127 Z3056 127),Z7041,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4084,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1490,(R (R Z5059 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6266 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3216 94),Z7234,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3460,Z7604,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4412,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z1853 108),(R (R Z5265 u20 20) u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2694,(R (R Z6741 u40 40) u104 104),Z2694,Z2694⟩⟩,⟨⟨(R u15 Z317 15),Z3661,(R (R Z7799 u40 40) u104 104),(R u15 Z317 15)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4704,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u106 Z2115 106),Z5623,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2930 49),(R Z6913 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z512,Z3873,Z512,Z512⟩,⟨Z1377,Z4906,Z1377,Z1377⟩,⟨Z2341,(R (R Z6001 u40 40) u104 104),Z2341,Z2341⟩,⟨Z3099,(R (R Z7100 u40 40) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R Z694 u30 30),Z4144,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5111,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2517 49),(R Z6412 u98 98),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3252 127),(R (R Z7272 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z148,Z3517,(R Z7658 u118 118),Z148⟩,⟨(R Z941 u20 20),Z4500,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1912,(R (R Z5283 u20 20) u84 84),Z1912,Z1912⟩,⟨(R u113 Z2743 113),Z6784,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3724,(R Z7838 u118 118),(R Z375 u40 40)⟩,⟨Z1282,Z4749,Z1282,Z1282⟩,⟨(R Z2210 u44 44),Z5753,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2986 u42 42),(R (R Z6972 u70 70) u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z565,Z3938,Z565,Z565⟩,⟨Z1406,(R (R Z4929 u20 20) u84 84),Z1406,Z1406⟩,⟨Z2368,Z6104,Z2368,Z2368⟩,⟨Z3119,Z7139,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4200 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5186,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2538 113),(R Z6536 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3271 63),(R (R Z7336 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,Z7433,(R u65 Z22 65)⟩,⟨(R u79 Z757 79),(R (R Z4244 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1737 u42 42),(R (R Z5229 u20 20) u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2597 49),Z6628,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3581,(R (R (R Z7741 u40 40) u98 98) u104 104),(R Z192 u84 84)⟩,⟨Z1075,Z4576,Z1075,Z1075⟩,⟨(R Z1948 u40 40),Z5453,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2834 127),(R (R Z6849 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3794,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1318,Z4804,Z1318,Z1318⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5812,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3013,(R (R Z7014 u70 70) u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u108 Z607 108),Z4040,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1444 u84 84),Z5024,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u106 Z2391 106),Z6200,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3182,Z7199,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3418,Z7572,(R u1 Z40 1)⟩,⟨(R u79 Z789 79),Z4364,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1814,(R (R Z5249 u20 20) u84 84),Z1814,Z1814⟩,⟨Z2658,(R Z6716 u70 70),Z2658,Z2658⟩⟩,⟨⟨(R u22 Z261 22),Z3620,(R (R Z7769 u40 40) u104 104),(R u22 Z261 22)⟩,⟨(R u88 Z1159 88),Z4632,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2025 u104 104),Z5556,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6886 u70 70),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z492 106),Z3847,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1338,Z4849,Z1338,Z1338⟩,⟨Z2315,(R (R Z5926 u40 40) u104 104),Z2315,Z2315⟩,⟨(R u127 Z3063 127),Z7049,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4098,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 Z1529 94),(R (R Z5063 u20 20) u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6288 u118 118),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3232 63),(R (R (R Z7250 u40 40) u98 98) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,(R (R Z7617 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u22 Z882 22),Z4436,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1873,(R (R Z5269 u20 20) u84 84),Z1873,Z1873⟩,⟨(R Z2698 u84 84),Z6747,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u79 Z331 79),Z3680,(R Z7813 u118 118),(R u79 Z331 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4716,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5708,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u113 Z2946 113),(R Z6923 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3879,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1388,Z4912,Z1388,Z1388⟩,⟨Z2345,(R Z6024 u118 118),Z2345,Z2345⟩,⟨Z3106,(R (R Z7111 u40 40) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u94 Z703 94),Z4156,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5125,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),Z6428,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R (R Z7277 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z159,Z3531,(R (R Z7667 u40 40) u104 104),Z159⟩,⟨(R Z964 u84 84),Z4516,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1920,(R (R Z5290 u20 20) u84 84),Z1920,Z1920⟩,⟨(R u22 Z2757 22),(R Z6808 u98 98),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3745,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1287,Z4756,Z1287,Z1287⟩,⟨(R u108 Z2223 108),Z5758,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2990 u42 42),(R Z6976 u70 70),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z577,Z3966,Z577,Z577⟩,⟨(R Z1415 u20 20),(R (R Z4934 u20 20) u84 84),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u106 Z2375 106),Z6124,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3136 63),Z7148,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4209 u20 20) u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5208 u20 20) u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2543 49),(R (R (R Z6544 u40 40) u98 98) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),(R Z7358 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,(R (R Z7451 u98 98) u118 118),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),(R (R Z4252 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1772,(R (R Z5233 u20 20) u84 84),Z1772,Z1772⟩,⟨(R u113 Z2621 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3591,(R (R (R Z7750 u40 40) u98 98) u104 104),(R u1 Z200 1)⟩,⟨(R u22 Z1095 22),Z4589,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5479,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2846 127),Z6855,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z459,Z3813,Z459,Z459⟩,⟨Z1322,Z4817,Z1322,Z1322⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5816,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3024 63),(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z612,(R (R Z4054 u20 20) u84 84),Z612,Z612⟩,⟨(R Z1468 u30 30),Z5028,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2398,(R Z6228 u118 118),Z2398,Z2398⟩,⟨Z3198,Z7218,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,(R Z7589 u98 98),(R u1 Z44 1)⟩,⟨(R u79 Z794 79),Z4384,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1821,(R (R Z5256 u20 20) u84 84),Z1821,Z1821⟩,⟨(R Z2671 u20 20),(R (R (R Z6724 u40 40) u70 70) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z269,Z3637,(R (R Z7779 u40 40) u104 104),Z269⟩,⟨Z1168,Z4648,Z1168,Z1168⟩,⟨Z2083,Z5563,Z2083,Z2083⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6898 u70 70),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z499,Z3859,Z499,Z499⟩,⟨Z1363,Z4867,Z1363,Z1363⟩,⟨Z2319,Z5964,Z2319,Z2319⟩,⟨Z3080,(R Z7066 u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z660 79),Z4108,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 Z1536 94),(R (R Z5069 u20 20) u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u108 Z2492 108),(R Z6312 u98 98),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3238 63),(R Z7256 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3493,(R Z7644 u98 98),(R u65 Z118 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4456,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1886,(R (R Z5274 u20 20) u84 84),Z1886,Z1886⟩,⟨(R u49 Z2706 49),(R Z6754 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3686,(R (R (R Z7821 u40 40) u104 104) u118 118),(R u79 Z341 79)⟩,⟨Z1247,Z4732,Z1247,Z1247⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5719,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u113 Z2955 113),(R (R Z6936 u70 70) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3883,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1393,Z4920,Z1393,Z1393⟩,⟨Z2351,(R Z6052 u70 70),Z2351,Z2351⟩,⟨Z3110,(R Z7129 u98 98),Z3110,Z3110⟩⟩,⟨⟨(R u94 Z713 94),Z4176,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5152,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),Z6460,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3263 127),Z7291,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3542,(R (R Z7672 u40 40) u104 104),(R Z165 u20 20)⟩,⟨Z969,Z4532,Z969,Z969⟩,⟨Z1929,(R (R Z5301 u20 20) u84 84),Z1929,Z1929⟩,⟨Z2767,Z6817,Z2767,Z2767⟩⟩,⟨⟨Z406,Z3758,Z406,Z406⟩,⟨Z1292,Z4766,Z1292,Z1292⟩,⟨Z2241,Z5767,Z2241,Z2241⟩,⟨(R u106 Z2997 106),(R Z6981 u70 70),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z3984 u20 20) u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1423,Z4962,Z1423,Z1423⟩,⟨(R u106 Z2379 106),(R (R Z6143 u40 40) u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3140 63),(R (R Z7157 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4213 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5213 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),(R (R Z6563 u98 98) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3295 127),(R (R Z7380 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3316,Z7420,(R u1 Z8 1)⟩,⟨(R u79 Z749 79),(R (R Z4220 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5221 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),Z6580,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z178,Z3560,(R Z7685 u118 118),Z178⟩,⟨Z1063,Z4546,Z1063,Z1063⟩,⟨Z1934,(R (R Z5306 u20 20) u84 84),Z1934,Z1934⟩,⟨Z2806,(R Z6827 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z424 1),Z3763,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1303,(R (R Z4775 u20 20) u84 84),Z1303,Z1303⟩,⟨(R u108 Z2273 108),Z5785,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u106 Z3005 106),(R (R Z6998 u70 70) u98 98),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u108 Z600 108),Z4008,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1432,Z5003,Z1432,Z1432⟩,⟨Z2384,Z6168,Z2384,Z2384⟩,⟨(R u127 Z3162 127),(R (R Z7181 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3393,(R (R (R Z7472 u40 40) u104 104) u118 118),(R u65 Z32 65)⟩,⟨(R u15 Z766 15),Z4332,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1788,(R (R Z5238 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u113 Z2633 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3613,(R (R Z7757 u98 98) u118 118),(R u65 Z233 65)⟩,⟨Z1148,Z4608,Z1148,Z1148⟩,⟨(R Z1998 u40 40),Z5531,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2855,(R (R (R Z6867 u40 40) u104 104) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R Z482 u42 42),Z3828,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u94 Z1327 94),Z4823,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u108 Z2293 108),Z5871,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3049 127),(R Z7035 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4076,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 Z1480 94),Z5055,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6256 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3203 u30 30),(R Z7228 u98 98),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3455,(R Z7596 u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4400,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5262 u20 20) u84 84),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2685,Z6735,Z2685,Z2685⟩⟩,⟨⟨(R u15 Z309 15),Z3651,(R Z7792 u118 118),(R u15 Z309 15)⟩,⟨(R u88 Z1217 88),Z4692,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2107 u42 42),Z5583,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2926 49),(R (R Z6907 u70 70) u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u106 Z504 106),Z3864,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1371,Z4874,Z1371,Z1371⟩,⟨Z2330,(R Z5992 u98 98),Z2330,Z2330⟩,⟨(R Z3095 u44 44),Z7095,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z689,Z4132,Z689,Z689⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5100,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u49 Z2514 49),(R Z6344 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),Z7264,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3501,(R Z7651 u98 98),(R u65 Z130 65)⟩,⟨Z935,Z4480,Z935,Z935⟩,⟨Z1900,(R (R Z5280 u20 20) u84 84),Z1900,Z1900⟩,⟨(R u49 Z2719 49),Z6763,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z353,Z3719,(R (R (R Z7830 u40 40) u104 104) u118 118),Z353⟩,⟨Z1264,Z4740,Z1264,Z1264⟩,⟨Z2189,Z5743,Z2189,Z2189⟩,⟨Z2966,(R Z6959 u70 70),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z555 79),Z3918,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1400,(R (R Z4926 u20 20) u84 84),Z1400,Z1400⟩,⟨Z2362,(R (R (R Z6076 u40 40) u70 70) u104 104),Z2362,Z2362⟩,⟨Z3115,(R (R Z7135 u98 98) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4197 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5163,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2534 113),Z6480,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),(R Z7305 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,(R (R Z7427 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),(R (R Z4237 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1734 u42 42),(R (R Z5225 u20 20) u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2594,(R (R Z6604 u40 40) u104 104),Z2594,Z2594⟩⟩,⟨⟨Z189,Z3575,(R Z7735 u98 98),Z189⟩,⟨(R Z1071 u86 86),Z4560,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1944,(R (R Z5310 u20 20) u84 84),Z1944,Z1944⟩,⟨(R u63 Z2820 63),(R (R Z6846 u98 98) u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3773,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1314 u30 30),(R (R Z4782 u20 20) u84 84),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u108 Z2277 108),Z5807,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3009,(R (R Z7007 u70 70) u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u108 Z604 108),Z4028,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1441 u84 84),Z5012,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨Z2388,Z6188,Z2388,Z2388⟩,⟨(R u127 Z3166 127),Z7193,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,Z7487,(R u1 Z37 1)⟩,⟨(R u79 Z786 79),Z4352,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1799,(R (R Z5246 u20 20) u84 84),Z1799,Z1799⟩,⟨Z2647,(R Z6712 u118 118),Z2647,Z2647⟩⟩,⟨⟨(R Z244 u70 70),Z3617,(R (R Z7766 u98 98) u118 118),(R Z244 u70 70)⟩,⟨Z1155,Z4617,Z1155,Z1155⟩,⟨Z2015,Z5553,Z2015,Z2015⟩,⟨(R Z2881 u24 24),Z6878,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z486,Z3832,Z486,Z486⟩,⟨(R u94 Z1332 94),Z4840,(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2312,Z5890,Z2312,Z2312⟩,⟨(R u127 Z3057 127),(R Z7043 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4086,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1491,(R (R Z5060 u20 20) u84 84),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6268 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3219 94),(R Z7236 u118 118),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,(R (R Z7612 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4420,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z1864 108),(R (R Z5266 u20 20) u84 84),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2695 u84 84),Z6744,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u15 Z318 15),Z3666,(R (R Z7800 u40 40) u104 104),(R u15 Z318 15)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4708,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u106 Z2116 106),Z5659,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2932 49),(R Z6914 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z513 15),Z3874,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1381,Z4908,Z1381,Z1381⟩,⟨Z2342,(R (R Z6004 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u108 Z3100 108),Z7104,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z695 u30 30),Z4148,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5112,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 Z2518 49),Z6416,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),(R (R Z7274 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z150,Z3521,(R (R Z7660 u40 40) u104 104),Z150⟩,⟨Z943,Z4504,Z943,Z943⟩,⟨Z1913,(R (R Z5284 u20 20) u84 84),Z1913,Z1913⟩,⟨(R u113 Z2744 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3733,(R Z7849 u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨Z1283,(R (R Z4751 u20 20) u84 84),Z1283,Z1283⟩,⟨(R Z2212 u44 44),Z5755,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2987,(R Z6973 u70 70),Z2987,Z2987⟩⟩,⟨⟨Z567,Z3942,Z567,Z567⟩,⟨Z1407,(R (R Z4931 u20 20) u84 84),Z1407,Z1407⟩,⟨(R Z2369 u42 42),Z6108,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3124,Z7142,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4202 u20 20) u84 84),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u94 Z1644 94),Z5188,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2540 113),(R Z6537 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3272 63),(R Z7341 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R Z7444 u98 98),(R u65 Z23 65)⟩,⟨Z758,(R (R Z4246 u20 20) u84 84),Z758,Z758⟩,⟨Z1765,(R (R Z5230 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2598 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3582,(R Z7744 u98 98),(R Z193 u84 84)⟩,⟨(R u22 Z1082 22),Z4580,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z5455,(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u127 Z2837 127),Z6850,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3797,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1319 94),Z4813,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5813,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3018,(R (R (R Z7016 u40 40) u70 70) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u108 Z609 108),Z4044,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1445 u84 84),Z5025,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u106 Z2392 106),(R (R Z6208 u40 40) u104 104),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3188,Z7201,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3420,Z7574,(R u1 Z41 1)⟩,⟨(R u79 Z790 79),Z4368,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1815,(R (R Z5253 u20 20) u84 84),Z1815,Z1815⟩,⟨Z2661,(R Z6719 u70 70),Z2661,Z2661⟩⟩,⟨⟨Z262,Z3632,Z7772,Z262⟩,⟨(R u88 Z1161 88),Z4636,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2027 u104 104),Z5558,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6888 u70 70),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z495 106),Z3848,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1341,Z4855,Z1341,Z1341⟩,⟨Z2316,(R Z5946 u118 118),Z2316,Z2316⟩,⟨Z3068,Z7050,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z657 79),Z4100,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 Z1530 94),(R (R Z5064 u20 20) u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2477 u44 44),Z6292,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3233 63),(R Z7253 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,(R Z7630 u118 118),(R u65 Z115 65)⟩,⟨(R Z888 u20 20),Z4440,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1874,(R (R Z5271 u20 20) u84 84),Z1874,Z1874⟩,⟨(R Z2699 u84 84),Z6749,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u79 Z334 79),Z3682,(R Z7815 u118 118),(R u79 Z334 79)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z4720,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5713,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u113 Z2947 113),(R (R (R Z6925 u40 40) u70 70) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3880,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1389,Z4916,Z1389,Z1389⟩,⟨Z2347,Z6028,Z2347,Z2347⟩,⟨(R u108 Z3107 108),Z7112,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z704,Z4160,Z704,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5138,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6444 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),(R Z7288 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3536,(R (R Z7669 u40 40) u104 104),(R Z162 u20 20)⟩,⟨(R Z965 u84 84),Z4518,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1922,(R (R Z5291 u20 20) u84 84),Z1922,Z1922⟩,⟨Z2761,Z6809,Z2761,Z2761⟩⟩,⟨⟨(R u88 Z385 88),Z3746,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1288,Z4760,Z1288,Z1288⟩,⟨(R u108 Z2224 108),Z5759,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z2991 u42 42),(R Z6978 u70 70),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z579,Z3970,Z579,Z579⟩,⟨(R Z1418 u20 20),(R (R Z4935 u20 20) u84 84),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2376,(R Z6132 u98 98),Z2376,Z2376⟩,⟨(R u63 Z3137 63),(R Z7150 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4210 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u88 Z1649 88),(R (R Z5209 u20 20) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2544 49),(R Z6548 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3292 127),(R (R Z7360 u98 98) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3359,(R (R Z7454 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z762 15),Z4316,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1773,(R (R Z5234 u20 20) u84 84),Z1773,Z1773⟩,⟨(R u113 Z2622 113),(R (R Z6644 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3593,(R (R (R Z7751 u40 40) u98 98) u104 104),(R u1 Z201 1)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),Z4592,(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),Z5480,(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,⟨(R u127 Z2847 127),(R (R Z6856 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z460,Z3816,Z460,Z460⟩,⟨Z1323,Z4818,Z1323,Z1323⟩,⟨(R u108 Z2285 108),Z5853,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3025 63),(R (R (R Z7021 u40 40) u70 70) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z618,(R (R Z4056 u20 20) u84 84),Z618,Z618⟩,⟨(R Z1470 u30 30),Z5047,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2401,Z6232,Z2401,Z2401⟩,⟨(R Z3199 u30 30),(R (R Z7220 u40 40) u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3436,(R (R (R Z7590 u40 40) u98 98) u104 104),(R u1 Z45 1)⟩,⟨Z810,Z4388,Z810,Z810⟩,⟨Z1822,(R (R Z5257 u20 20) u84 84),Z1822,Z1822⟩,⟨Z2678,(R Z6727 u70 70),Z2678,Z2678⟩⟩,⟨⟨Z300,Z3639,(R (R (R Z7780 u40 40) u104 104) u118 118),Z300⟩,⟨Z1171,Z4676,Z1171,Z1171⟩,⟨Z2095,Z5565,Z2095,Z2095⟩,⟨Z2912,(R Z6901 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R u106 Z500 106),Z3860,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1364,Z4868,Z1364,Z1364⟩,⟨Z2321,Z5968,Z2321,Z2321⟩,⟨Z3082,Z7069,Z3082,Z3082⟩⟩,⟨⟨Z669,Z4112,Z669,Z669⟩,⟨(R u94 Z1538 94),(R (R Z5070 u20 20) u84 84),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u108 Z2493 108),Z6316,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3241 63),(R (R Z7258 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R (R (R Z7645 u40 40) u98 98) u104 104),(R u65 Z126 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4460,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1893,(R (R Z5275 u20 20) u84 84),Z1893,Z1893⟩,⟨(R u49 Z2707 49),Z6755,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3688,(R (R Z7822 u40 40) u104 104),(R u79 Z343 79)⟩,⟨Z1259,Z4733,Z1259,Z1259⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5721,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u113 Z2956 113),(R Z6937 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3885,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1394,(R (R Z4922 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2352,(R Z6056 u70 70),Z2352,Z2352⟩,⟨(R u108 Z3111 108),(R (R (R Z7130 u40 40) u98 98) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u94 Z716 94),Z4180,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5153,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),Z6464,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,(R Z7292 u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3553,(R Z7676 u118 118),(R Z166 u20 20)⟩,⟨Z1023,Z4536,Z1023,Z1023⟩,⟨Z1930,(R (R Z5302 u20 20) u84 84),Z1930,Z1930⟩,⟨(R u22 Z2768 22),(R Z6819 u98 98),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u1 Z408 1),Z3759,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1296,(R (R Z4770 u20 20) u84 84),Z1296,Z1296⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5774,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z2998,(R (R Z6992 u70 70) u98 98),Z2998,Z2998⟩⟩,⟨⟨Z593,Z3992,Z593,Z593⟩,⟨Z1424,Z4970,Z1424,Z1424⟩,⟨(R u106 Z2380 106),(R (R Z6144 u40 40) u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3151 127),(R Z7168 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4214 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5214 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),(R (R Z6564 u98 98) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3297 127),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33302 ok33302)
