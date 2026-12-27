import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s35524 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 846758101591228436) (lf 57349)) (node (lf 1318945) (lf 136352864952392) (lf 1062957271984472132) (lf 1318945)) (node (lf 127008023060679) (lf 8265006135112823734324) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960349040712) (lf 778296) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9740205143287027277828) (lf 3260777) (lf 107759924707364) (lf 9740205143287027277828)) (node (lf 2885984269) (lf 1116992772810129424) (lf 2885984269) (lf 2885984269)) (node (lf 51132458639373) (lf 8265069192104676802624) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200723052) (lf 1826932) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10035172900632860393480) (lf 819738699561877528) (lf 7231970447087142141994) (lf 10035172900632860393480)) (node (lf 64324987412517) (lf 8855301930079440338968) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 105012487716872) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248788669) (lf 9127526408) (lf 17248788669) (lf 17248788669))) (node (node (lf 48929945329673) (lf 878304193998700596) (lf 1062957271447273528) (lf 48929945329673)) (node (lf 35738222026781) (lf 963882476215304220) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709958095008) (lf 122608700391460) (lf 123709958095008) (lf 123709958095008)) (node (lf 3244301) (lf 7748479264659274694668) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3342663) (lf 765703198936973348) (lf 1597575)) (node (lf 15101075617) (lf 136353267867726) (lf 129755928952906) (lf 15101075617)) (node (lf 57730333745221) (lf 8855419039062914973748) (lf 57730333745221) (lf 57730333745221)) (node (lf 9150666052579048063176) (lf 1004411581708681284) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9597722763) (lf 3228021) (lf 115454627168292) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 8855446040869469945872) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 990904631520952460) (lf 1117005970707955784) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7718199347) (lf 6272523563778688778248) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 136352529317912) (lf 11409457194) (lf 5570207763)) (node (lf 103366241173652) (lf 8855401009271242670104) (lf 103366241173652) (lf 103366241173652)) (node (lf 67626206978123) (lf 1062954524547579912) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105595) (lf 765688905285795852) (lf 2105595) (lf 2105595))) (node (node (lf 3959644179) (lf 864791194952532022) (lf 127550328864824) (lf 3959644179)) (node (lf 516151) (lf 6862999539014284247086) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 14966226980) (lf 1876131) (lf 1876131)) (node (lf 3440925) (lf 891789697939456012) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 1062942977795899428) (lf 4630683653)) (node (lf 10847144912193109418018) (lf 136355549569136) (lf 15570206824) (lf 10847144912193109418018)) (node (lf 50033081294923) (lf 1117004869988352054) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722712141) (lf 1004418178912763974) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5167489029) (lf 878285499884830736) (lf 990883183661088806) (lf 5167489029)) (node (lf 1974417) (lf 7527055291976643887128) (lf 1974417) (lf 1974417)) (node (lf 8781650092016033906830) (lf 8855446073854818779212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 882780298319003656) (lf 16712130791) (lf 16712130791))) (node (node (lf 83417800140907063963435012) (lf 119857706909724) (lf 846774594265645106) (lf 83417800140907063963435012)) (node (lf 855784546461073558) (lf 864790088797028380) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 51133398229021) (lf 909832137485139980) (lf 51133398229021) (lf 51133398229021)) (node (lf 8657969249) (lf 8707610877302113878028) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569877) (lf 927848738104918074) (lf 115461338054716) (lf 51131384569877)) (node (lf 565315) (lf 1116998272381616174) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 846770194809847850) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 1062926485121859596) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 129749620293668) (lf 11208302727)) (node (lf 1400875) (lf 1008885487810871312) (lf 1400875) (lf 1400875)) (node (lf 120410416439435) (lf 1117004870256787514) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 14093639762) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239499) (lf 927831143100301328) (lf 945847187119161382) (lf 3154239499)) (node (lf 102816485367955) (lf 7896026202248525037592) (lf 102816485367955) (lf 102816485367955)) (node (lf 14832672917) (lf 1117024663345430614) (lf 14832672917) (lf 14832672917)) (node (lf 8255332411) (lf 74774575775752) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838675991) (lf 900827139535339566) (lf 11946098738) (lf 5838675991)) (node (lf 94902964506261946789871642) (lf 1080966172666970140) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778331) (lf 12819005460) (lf 778331) (lf 778331)) (node (lf 3293443) (lf 801717707270930444) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 981891934036115520) (lf 111063828348996) (lf 86441664369572614215221262)) (node (lf 112713432342661) (lf 7379517383576880857140) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 1004411580500721714) (lf 6912794663) (lf 6912794663)) (node (lf 3195187) (lf 7231889370199221420052) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 548869) (lf 3522881) (lf 8707745989688981749780) (lf 548869)) (node (lf 6509830173) (lf 963882483530252364) (lf 13288276038) (lf 6509830173)) (node (lf 8486466157489772093634) (lf 7896107282434980642868) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175145191) (lf 14965997624) (lf 16175145191) (lf 16175145191))) (node (node (lf 13490004103) (lf 3195245) (lf 108857557303332) (lf 13490004103)) (node (lf 7315218445) (lf 8265006115321614434320) (lf 7315218445) (lf 7315218445)) (node (lf 12249124504285601103884) (lf 8265123235300205346880) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194349) (lf 115461539659858) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971768328) (lf 878307490654584856) (lf 107763548586026) (lf 1224996691971768328)) (node (lf 64325524332597) (lf 8265042148516679974936) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553853078) (lf 891817738707189768) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754267373756) (lf 9127755784) (lf 140754267373756) (lf 140754267373756))) (node (node (lf 84628054252200188107210760) (lf 918841538447507508) (lf 990900775847247928) (lf 84628054252200188107210760)) (node (lf 4362575925) (lf 136353132675100) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 516132) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 8707709956493916209164) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335443) (lf 3244363) (lf 11140382756) (lf 1335443)) (node (lf 319523) (lf 136353804476502) (lf 14093582418) (lf 319523)) (node (lf 12101532535098123534344) (lf 1117024661063729204) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7181262891) (lf 14966882372) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3252619) (lf 127550328864804) (lf 11476787339)) (node (lf 16040452267) (lf 810731499300290584) (lf 16040452267) (lf 16040452267)) (node (lf 1062970472097415308) (lf 1117010368754532424) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16846315731) (lf 630578720528236552) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 107214463729692) (lf 846774590507515954) (lf 10134659219)) (node (lf 1499191) (lf 8855446045267516456984) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 105012755988492) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 882782497342259212) (lf 2105535) (lf 2105535))) (node (node (lf 12550627467) (lf 963877534855512118) (lf 7305793462074738245692) (lf 12550627467)) (node (lf 1564855) (lf 7600869301964008489006) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 1004410480183771174) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 7748542315054057996300) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 882803388063301668) (lf 13221568645)) (node (lf 11745419399) (lf 6862873421732043227152) (lf 1062977063193772136) (lf 11745419399)) (node (lf 99740291233317385855918146) (lf 1117015865104793654) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315693645) (lf 1044943978019749958) (lf 7315693645) (lf 7315693645))) (node (node (lf 112709673787525) (lf 878297594512916496) (lf 107763280150566) (lf 112709673787525)) (node (lf 32439284441139) (lf 7084360455804573614104) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470512453668972421186) (lf 1117010369157185614) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880247) (lf 1062924286098178056) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182836931262867980292) (lf 131954482479132) (lf 7748515314347014651954) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 981883680853491740) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567303803656044572) (lf 945860934504169484) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 2105585) (lf 7231889365801174908940) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663781805736280084) (lf 1008908582051905594) (lf 129754989428796) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 8265060175009817395246) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 11409285162) (lf 7852564517) (lf 7852564517)) (node (lf 3195179) (lf 801722100888141844) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 12616957988) (lf 11208417415)) (node (lf 32438747488267) (lf 1116988374763552784) (lf 32438747488267) (lf 32438747488267)) (node (lf 8043708269824413548682) (lf 1117015865373229114) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194319) (lf 1826904) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301985295) (lf 981874338628845584) (lf 6936777505910978658346) (lf 5301985295)) (node (lf 8929061901273753084066) (lf 7084387477402337886232) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14094467220) (lf 1117024664016519264) (lf 14094467220) (lf 14094467220)) (node (lf 2056411) (lf 8707709954294892953608) (lf 2056411) (lf 2056411))) (node (node (lf 12282175639) (lf 927848737299611694) (lf 945853784188928050) (lf 12282175639)) (node (lf 103916399648923) (lf 927847081589604380) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 990896931314827284) (lf 1827035) (lf 1827035)) (node (lf 3416479) (lf 909804095509299212) (lf 3416479) (lf 3416479))) (node (node (lf 1564833) (lf 1080971125838446656) (lf 115461874925636) (lf 1564833)) (node (lf 13758931077) (lf 8855256909476329340980) (lf 13758931077) (lf 13758931077)) (node (lf 15638257831) (lf 105015306551346) (lf 15638257831) (lf 15638257831)) (node (lf 3506487) (lf 6936777493816350752788) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 115458653700116) (lf 1106053)) (node (lf 4362346513) (lf 1080976073842098252) (lf 13288505414) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 8043699249423435006004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145189) (lf 14966227000) (lf 16175145189) (lf 16175145189))) (node (node (lf 10268844169) (lf 3408241) (lf 945866977925742628) (lf 10268844169)) (node (lf 7315365901) (lf 1117002668414926864) (lf 7315365901) (lf 7315365901)) (node (lf 130306960629963) (lf 1117024661869035584) (lf 130306960629963) (lf 130306960629963)) (node (lf 17248952557) (lf 14966227032) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731940489) (lf 927848735823216664) (lf 8707755008982864412714) (lf 9731940489)) (node (lf 33538661720085) (lf 7896125281440327368728) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106505241) (lf 9127583752) (lf 48934106505241) (lf 48934106505241)) (node (lf 1056891) (lf 666609713080860684) (lf 1056891) (lf 1056891))) (node (node (lf 720660063086346376) (lf 981891933230809140) (lf 720952) (lf 720660063086346376)) (node (lf 106115557187765) (lf 1080981565829988380) (lf 106115557187765) (lf 106115557187765)) (node (lf 942183) (lf 115461539381284) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 107761535320076) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3391821) (lf 801734195516096548) (lf 872488965)) (node (lf 1400995) (lf 1080983768276009050) (lf 14764703832) (lf 1400995)) (node (lf 128106595131529) (lf 7527136373262611120182) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 1062972120760156228) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 3416479) (lf 127551134302244) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 918817891967795224) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879339946054) (lf 8855446071655795523656) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 204517015437412) (lf 7231790284410349322248) (lf 204517015437412) (lf 204517015437412))) (node (node (lf 12013723795) (lf 105564055535644) (lf 11945836594) (lf 12013723795)) (node (lf 30239992635415) (lf 837765192095219740) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675210) (lf 765688908842614796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056383) (lf 945832893064970252) (lf 2056383) (lf 2056383))) (node (node (lf 33537051025429) (lf 1080971125167358006) (lf 8707746011679214305340) (lf 33537051025429)) (node (lf 11806492703664705601592) (lf 1116991675311751214) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990851) (lf 1004418176765280294) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 120955675049996) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3359067) (lf 97862440861732) (lf 1105927)) (node (lf 15503515783) (lf 8264825971336519286800) (lf 15503515783) (lf 15503515783)) (node (lf 99740291233317385788735498) (lf 7600923351756606799930) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177957) (lf 13557555274) (lf 16175177957) (lf 16175177957))) (node (node (lf 112159850864778) (lf 878301992559493136) (lf 891803991590617126) (lf 112159850864778)) (node (lf 32439284424723) (lf 7896017195049270280216) (lf 32439284424723) (lf 32439284424723)) (node (lf 16309215443) (lf 8855446074954330406990) (lf 16309215443) (lf 16309215443)) (node (lf 9150697582724241866934) (lf 6936741458422261956616) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12147925139) (lf 878300895061114926) (lf 7453376416366379712562) (lf 12147925139)) (node (lf 35737953542169) (lf 864791188308672540) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810651) (lf 105012756643852) (lf 1810651) (lf 1810651)) (node (lf 17249018081) (lf 765688908372852748) (lf 17249018081) (lf 17249018081))) (node (node (lf 270363) (lf 900825489529700416) (lf 8560280145480326545468) (lf 270363)) (node (lf 1613893) (lf 1117010367009701934) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 105014769909802) (lf 15906676933) (lf 15906676933)) (node (lf 3391789) (lf 9932406804) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 3162467) (lf 103361878130724) (lf 1122313)) (node (lf 129204361715851) (lf 7527082309176361648144) (lf 129204361715851) (lf 129204361715851)) (node (lf 1679437) (lf 8265042170506912530496) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 15570821224) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 1080971122617221136) (lf 846770192461004842) (lf 13892722831)) (node (lf 1482805) (lf 8855274908481676066840) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 860264503768612872) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250203) (lf 8707745983091911983112) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 1008901984982138926) (lf 97864320221234) (lf 12282159239)) (node (lf 102816351084699) (lf 136352327270428) (lf 102816351084699) (lf 102816351084699)) (node (lf 70925010313305) (lf 122606686879780) (lf 70925010313305) (lf 70925010313305)) (node (lf 3178761) (lf 990868890009927692) (lf 3178761) (lf 3178761))) (node (node (lf 1564827) (lf 918844288233209928) (lf 129755526299716) (lf 1564827)) (node (lf 47834057990151) (lf 7600896326860307644468) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 122607492825138) (lf 16577781927) (lf 16577781927)) (node (lf 3309881) (lf 846758097833099284) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 129752305074196) (lf 1597573)) (node (lf 12953329817) (lf 1008919577168183374) (lf 1044943972986585158) (lf 12953329817)) (node (lf 40136939708425) (lf 8043708256622689763380) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803273) (lf 1004418178241675324) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7379382255801213173892) (lf 3539313) (lf 14764703780) (lf 7379382255801213173892)) (node (lf 1351139265865875468) (lf 1117005966949859344) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 121509793800333) (lf 8855355999663247949896) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679251) (lf 129755190820972) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 1080947480969109528) (lf 11409227818) (lf 1204243)) (node (lf 93091568025198314593222676) (lf 1117004867975086104) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1549287205854838808) (lf 105012487979016) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1007679) (lf 81373255860236) (lf 1007679) (lf 1007679))) (node (node (lf 87971199090824) (lf 1080971125033140276) (lf 950328) (lf 87971199090824)) (node (lf 105565801365684) (lf 136354072313884) (lf 105565801365684) (lf 105565801365684)) (node (lf 1892581) (lf 127556167467044) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 882782500563746828) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 891806189405683748) (lf 1409392645)) (node (lf 1368103) (lf 1080987068958376032) (lf 127558113624156) (lf 1368103)) (node (lf 1044945627757707400) (lf 8265042165009354391606) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846250155) (lf 1004413780866187334) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946296333) (lf 3506559) (lf 6936741474914936373286) (lf 1946296333)) (node (lf 12953444497) (lf 136349642620952) (lf 12953444497) (lf 12953444497)) (node (lf 1071978770998051014) (lf 8265105227498765598796) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 204517015322676) (lf 765686706262540296) (lf 204517015322676) (lf 204517015322676))) (node (node (lf 14161436819) (lf 112163272884252) (lf 1062947375842525234) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 1008901980485435420) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 860290892316508172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 76973598867468) (lf 1958111) (lf 1958111))) (node (node (lf 33537319477269) (lf 878307492936286266) (lf 891816088097570876) (lf 33537319477269)) (node (lf 12953559201) (lf 8855274920576303972398) (lf 12953559201) (lf 12953559201)) (node (lf 7315726437) (lf 860285396771553322) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 8707809035685718540300) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3178845) (lf 107756703383588) (lf 4764803079)) (node (lf 1908903) (lf 819734300642738192) (lf 1908903) (lf 1908903)) (node (lf 129207314784459) (lf 7527172404258653405242) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 1062960575552520266) (lf 1957999) (lf 1957999))) (node (node (lf 1140973579) (lf 900809545336029200) (lf 120957419880486) (lf 1140973579)) (node (lf 92487031301390908245950482) (lf 1116991673835356184) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 8855419057754612645974) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712122600) (lf 9127264264) (lf 16712122600) (lf 16712122600))) (node (node (lf 12147925125) (lf 878304193596047406) (lf 891810590539431986) (lf 12147925125)) (node (lf 1405158271937314840) (lf 864793387331960860) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 15101305037) (lf 860285395295158292) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 7231925394598193938444) (lf 3162371) (lf 3162371))) (node (node (lf 778267) (lf 927847087293972544) (lf 7453376426261984362564) (lf 778267)) (node (lf 11953940559313576148996) (lf 1117015864567922734) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274567) (lf 860290894866645042) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 7231871355800711905300) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9739988966106397196292) (lf 3309923) (lf 945863679390810148) (lf 9739988966106397196292)) (node (lf 1053937981793255562) (lf 8855247882485865283600) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59929625469003) (lf 8043699256020504772672) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856946281) (lf 15838576735) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 136352529252368) (lf 945849385739550762) (lf 13892706439)) (node (lf 33538661834789) (lf 7600923333064909127704) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038939215052822) (lf 122604673597448) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846266557) (lf 891787500795248648) (lf 16846266557) (lf 16846266557))) (node (node (lf 1253401) (lf 136351120121902) (lf 1062952873400696888) (lf 1253401)) (node (lf 9224227824150619963546) (lf 1008916274136809500) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095537184) (lf 12818251812) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293449) (lf 7231970430594467725324) (lf 3293449) (lf 3293449))) (node (node (lf 1826967) (lf 981894683016511560) (lf 1044942872669519940) (lf 1826967)) (node (lf 98531217821732469624815622) (lf 1116994974249336884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243913) (lf 122608700391480) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506491) (lf 990873288056438804) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 107762072190996) (lf 90117)) (node (lf 2214830105) (lf 136352865214536) (lf 111063962566726) (lf 2214830105)) (node (lf 118210990497927) (lf 8855301945472603127860) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621353597059760200) (lf 1826872) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 84122371432583) (lf 3309929) (lf 909835981346619428) (lf 84122371432583)) (node (lf 7315218469) (lf 1116994971833417744) (lf 7315218469) (lf 7315218469)) (node (lf 59928551661581) (lf 1117005970171084864) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200723048) (lf 122609640079442) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224988445433233416) (lf 837759151089598488) (lf 103365502009386) (lf 1224988445433233416)) (node (lf 64324987412501) (lf 1116998270905221144) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553951430) (lf 122604673761288) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 15906611389) (lf 120955406614536) (lf 15906611389) (lf 15906611389))) (node (node (lf 48932092846101) (lf 864790095440904244) (lf 107759924707384) (lf 48932092846101)) (node (lf 4094124085) (lf 981896874993221660) (lf 4094124085) (lf 4094124085)) (node (lf 1153045214564941984) (lf 108864469516324) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375377) (lf 846753701665669132) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1204363) (lf 3424585) (lf 801731996492808228) (lf 1204363)) (node (lf 1008911880453030032) (lf 981902379597906006) (lf 13556940874) (lf 1008911880453030032)) (node (lf 48933166948361) (lf 1117012566435643444) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 1004413780731969604) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 3277173) (lf 1062964968028782628) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 1117015862554656784) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1062962225558880396) (lf 8043744296414825070664) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 111830139851395719213236274) (lf 630578718380752904) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3422740499) (lf 95668450738204) (lf 945849388021465130) (lf 3422740499)) (node (lf 12148162708) (lf 1117010365533306904) (lf 12148162708) (lf 12148162708)) (node (lf 51133398212635) (lf 105012488208392) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105591) (lf 801717702841630732) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 900827140072210486) (lf 129749620555832) (lf 6107389979)) (node (lf 516143) (lf 7084360467899201519662) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 765703202493775910) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 8707754992490189996044) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 93466273333284) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 684626310076760080) (lf 15838642284) (lf 10847144907794593103878)) (node (lf 58829174317131) (lf 1117005969499996214) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584194667) (lf 108864469663814) (lf 7584194667) (lf 7584194667))) (node (node (lf 5167620109) (lf 89619861569552) (lf 103365233573926) (lf 5167620109)) (node (lf 16174817425) (lf 8264925054926368129048) (lf 16174817425) (lf 16174817425)) (node (lf 1728595) (lf 1117015866581188684) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 891787497707962376) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182728842672787832836) (lf 123156241842204) (lf 7305793456577180106802) (lf 10182728842672787832836)) (node (lf 1107989974220161190) (lf 900818886352863260) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332555702301) (lf 12818939916) (lf 53332555702301) (lf 53332555702301)) (node (lf 8657969217) (lf 6567806579146423091212) (lf 8657969217) (lf 8657969217))) (node (node (lf 51131384569869) (lf 963872585778118714) (lf 12617187388) (lf 51131384569869)) (node (lf 581699) (lf 7527172397661583638574) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 882810541734133802) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 8707908114877520871436) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 7785087012) (lf 13355786375)) (node (lf 3959808043) (lf 136349105750032) (lf 3959808043) (lf 3959808043)) (node (lf 129206509461643) (lf 8265069188806141919290) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449731119) (lf 14966997074) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723147) (lf 927848735286345744) (lf 1044926379995103270) (lf 5301723147)) (node (lf 133603213615283) (lf 8264961083723387158552) (lf 133603213615283) (lf 133603213615283)) (node (lf 14765670596) (lf 8855446081551400173658) (lf 14765670596) (lf 14765670596)) (node (lf 8255135803) (lf 7231970428395444469768) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 918829992434565166) (lf 120958225186866) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 136351924568092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 9932890132) (lf 778327) (lf 778327)) (node (lf 3318163) (lf 846753699786588172) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 1008911880586788928) (lf 7748542345840383574084) (lf 1319067)) (node (lf 15369576645) (lf 7527091336166825705524) (lf 15369576645) (lf 15369576645)) (node (lf 16040927463) (lf 12819251250) (lf 16040927463) (lf 16040927463)) (node (lf 3309875) (lf 93468420816916) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 882786898610257940) (lf 155655)) (node (lf 2214797329) (lf 981896882039767116) (lf 120959567364166) (lf 2214797329)) (node (lf 7896134315035445444742) (lf 8043681235024925491252) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 127556167467064) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731907717) (lf 3244397) (lf 1062958370958917668) (lf 9731907717)) (node (lf 4093943821) (lf 1116998270368350224) (lf 4093943821) (lf 4093943821)) (node (lf 121509793849541) (lf 1117012567240949824) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194345) (lf 122609640308818) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956877) (lf 900827138058944536) (lf 882798991359115306) (lf 9731956877)) (node (lf 31339638464533) (lf 8855337958876459368472) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 1004411577682149384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058959399813308) (lf 1062924286098604040) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 84122774184073) (lf 927848737702264884) (lf 13556596792) (lf 84122774184073)) (node (lf 35738221977629) (lf 1008919572671741980) (lf 35738221977629) (lf 35738221977629)) (node (lf 876645) (lf 1564708) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 846753703544717324) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597587) (lf 3260747) (lf 91265370996772) (lf 1597587)) (node (lf 352291) (lf 136353804738646) (lf 120960372670546) (lf 352291)) (node (lf 128106595147973) (lf 7379535399074901999670) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 1004418178778546244) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 3449251) (lf 129749620555812) (lf 13624270987)) (node (lf 11745419407) (lf 819738698689249304) (lf 11745419407) (lf 11745419407)) (node (lf 1695823) (lf 8265123239698251857992) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 8707493781512778776584) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 107214597963804) (lf 882803388063350834) (lf 10403094675)) (node (lf 31339772796967) (lf 1117015863091527704) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 122604942032908) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 891789696731217932) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 981891933365026870) (lf 107764756545596) (lf 14698111115)) (node (lf 1564847) (lf 8043591159733843034158) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 1004413778718703654) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 909804098328018956) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3178841) (lf 891810587452260388) (lf 10000375941)) (node (lf 15503581351) (lf 7084234350616960499728) (lf 15503581351) (lf 15503581351)) (node (lf 99739700883462732043010058) (lf 1117024661197946934) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429734148749317144652) (lf 1062958376529264710) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 79174300680324) (lf 810737552788455440) (lf 882796792335859750) (lf 79174300680324)) (node (lf 30240126951443) (lf 7379508360984463310872) (lf 30240126951443) (lf 30240126951443)) (node (lf 12470512451469747699730) (lf 8265123242996786741326) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781975) (lf 74774575611912) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931263069331460) (lf 16644333596) (lf 882803389405626418) (lf 10182836931263069331460)) (node (lf 35737953558581) (lf 1008905279020367900) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305051) (lf 990896930777956364) (lf 15101305051) (lf 15101305051)) (node (lf 2105569) (lf 7305676342096147333132) (lf 2105569) (lf 2105569))) (node (node (lf 85837127663781805736280076) (lf 1080966176089964602) (lf 12617416764) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 1117004869451481134) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 14966669354) (lf 6778560549) (lf 6778560549)) (node (lf 3309867) (lf 81367618846740) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 103359999082532) (lf 13355901063)) (node (lf 90068884532267569981440010) (lf 6862999522521609830416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634004080183119200394) (lf 1117024661466382394) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 14765514844) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 1008895936393117712) (lf 8117369126630537445418) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 7379535382582227583000) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 120960373522580) (lf 122608700391487) (lf 120960373522580) (lf 120960373522580)) (node (lf 2056379) (lf 7305793433487435923464) (lf 2056379) (lf 2056379))) (node (node (lf 14429659287) (lf 963865988708352046) (lf 945853786067976242) (lf 14429659287)) (node (lf 138001394393267) (lf 981890277923356700) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 1044940126843371540) (lf 1827031) (lf 1827031)) (node (lf 3449251) (lf 9395699724) (lf 3449251) (lf 3449251))) (node (node (lf 1826977) (lf 136352328081472) (lf 13154058308) (lf 1826977)) (node (lf 8412634141899923931268) (lf 1116992775226048564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 1044940128856637490) (lf 16040911047) (lf 16040911047)) (node (lf 3178809) (lf 97866467393556) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 9932832788) (lf 1138821)) (node (lf 6509830161) (lf 136353133649996) (lf 945864779305205830) (lf 6509830161)) (node (lf 1646665) (lf 8265060178308352278580) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 882810542942093372) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 110511187435657) (lf 3457393) (lf 1062960569982205988) (lf 110511187435657)) (node (lf 1351139265865924644) (lf 1117004867438215184) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 121509793849485) (lf 7896125307828606435400) (lf 121509793849485) (lf 121509793849485)) (node (lf 17248952553) (lf 120959097798748) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715085) (lf 963859940656201752) (lf 891806192492920874) (lf 10805715085)) (node (lf 64325524299813) (lf 8043699234030272217112) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332287234073) (lf 14966390792) (lf 53332287234073) (lf 53332287234073)) (node (lf 1056879) (lf 6272559594774731063308) (lf 1056879) (lf 1056879))) (node (node (lf 87971199107220) (lf 1008905283517022260) (lf 14764703800) (lf 87971199107220)) (node (lf 12953559227) (lf 136353803845660) (lf 12953559227) (lf 12953559227)) (node (lf 942187) (lf 122609640030244) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 7748515293456293724172) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3490125) (lf 93462246801444) (lf 1409359877)) (node (lf 1466531) (lf 1080983770423492698) (lf 15570108504) (lf 1466531)) (node (lf 127556839325892) (lf 8265006136212335362102) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040943819) (lf 107764958265412) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 129750157590564) (lf 7453250302387237781643)) (node (lf 1581231) (lf 963853888912588824) (lf 1581231) (lf 1581231)) (node (lf 12322920488879339945998) (lf 1117015866312753224) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 204517015437364) (lf 81372987424776) (lf 204517015437364) (lf 204517015437364))) (node (node (lf 14161207443) (lf 107215269134364) (lf 945853783786061874) (lf 14161207443)) (node (lf 65424633258023) (lf 900815587817930780) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191345281055680184474) (lf 860285394758287372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023663) (lf 76971719819276) (lf 2023663) (lf 2023663))) (node (node (lf 51129237069845) (lf 136351656992822) (lf 7453376421863937851452) (lf 51129237069845)) (node (lf 96718788228421268288241696) (lf 1116992774823395374) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 122606687289382) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 127552744914956) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1062947375842476068) (lf 1006706695)) (node (lf 127005875364007) (lf 8855121781696298680336) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416455883) (lf 8265006138411358617658) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177933) (lf 13556768842) (lf 16175177933) (lf 16175177933))) (node (node (lf 112159649513604) (lf 837759150552727568) (lf 111061815083046) (lf 112159649513604)) (node (lf 63225878470707) (lf 8043591147639215128600) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430134419) (lf 1117015866715406414) (lf 14430134419) (lf 14430134419)) (node (lf 140754200477928) (lf 93467615510536) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 99516071190661) (lf 819750800632234030) (lf 108863597101106) (lf 99516071190661)) (node (lf 1405158271937331252) (lf 918834384642424860) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14832853197) (lf 122604942688268) (lf 14832853197) (lf 14832853197)) (node (lf 17249018049) (lf 765688910251900940) (lf 17249018049) (lf 17249018049))) (node (node (lf 270351) (lf 900827140743299136) (lf 990895279899902012) (lf 270351)) (node (lf 11953940561512800755778) (lf 8265123225404600696878) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 129757943210180) (lf 122606955954218) (lf 129757943210180) (lf 129757943210180)) (node (lf 3457325) (lf 81369766330388) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13745036271621) (lf 3195235) (lf 891820483057057828) (lf 13745036271621)) (node (lf 129205167022219) (lf 7600869285471334072336) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132458688581) (lf 8855337980866691924032) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040714415) (lf 15570108511) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 136349105807376) (lf 882798990016839722) (lf 11745222795)) (node (lf 33538930286643) (lf 1116994972370288664) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587159) (lf 860268901815189512) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846250171) (lf 882780301540491272) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 1008913530592428078) (lf 12616958008) (lf 14429642887)) (node (lf 7010609527555859234970) (lf 918844280247222300) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555800609) (lf 105014769303588) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211529) (lf 1044912086343680012) (lf 3211529) (lf 3211529))) (node (node (lf 1826971) (lf 927851485340483656) (lf 13154287684) (lf 1826971)) (node (lf 98531217821735768226848834) (lf 8043618184630142189620) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15503777959) (lf 105015977410616) (lf 15503777959) (lf 15503777959)) (node (lf 3326265) (lf 9932570644) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 9933062164) (lf 1138823)) (node (lf 15100813465) (lf 1008919579315667022) (lf 13556711498) (lf 15100813465)) (node (lf 57730333745223) (lf 1117005969365778484) (lf 57730333745223) (lf 57730333745223)) (node (lf 16712081641) (lf 105015977869372) (lf 16712081641) (lf 16712081641))) (node (node (lf 1138699) (lf 3424627) (lf 15570108452) (lf 1138699)) (node (lf 1433647) (lf 1117010364996435984) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1117004871196311624) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852679219) (lf 129757338304620) (lf 7852679219) (lf 7852679219))) (node (node (lf 1543675923) (lf 1080947480969371672) (lf 120957688315946) (lf 1543675923)) (node (lf 103915996995733) (lf 8855364980474223640600) (lf 103915996995733) (lf 103915996995733)) (node (lf 1549291054346862616) (lf 122604674023432) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 974959) (lf 666609716570521612) (lf 974959) (lf 974959))) (node (node (lf 1269787) (lf 136351521865763) (lf 115454627168312) (lf 1269787)) (node (lf 1564735) (lf 1080987063388209180) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 129755190755364) (lf 1925349) (lf 1925349)) (node (lf 3490073) (lf 7453376395475658784780) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3490127) (lf 11408850980) (lf 2483134469)) (node (lf 30239724199943) (lf 136354475565152) (lf 129757136912476) (lf 30239724199943)) (node (lf 127556839325832) (lf 8855337975369133785142) (lf 127556839325832) (lf 127556839325832)) (node (lf 15772246187) (lf 13288333382) (lf 15772246187) (lf 15772246187))) (node (node (lf 42333143965709) (lf 89619861889040) (lf 8707628905994274553894) (lf 42333143965709)) (node (lf 16174669969) (lf 6641611576436974796824) (lf 16174669969) (lf 16174669969)) (node (lf 999912930287337614) (lf 1117010369022967884) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023543) (lf 801715503818375176) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 113260637044764) (lf 97864319959090) (lf 1220629)) (node (lf 100617327796375) (lf 136351119163420) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 882810539720867852) (lf 1810525) (lf 1810525)) (node (lf 1958079) (lf 6272640659568023879692) (lf 1958079) (lf 1958079))) (node (node (lf 51129505521685) (lf 900827140340645946) (lf 111063291478076) (lf 51129505521685)) (node (lf 17248559293) (lf 1116994973846683694) (lf 17248559293) (lf 17248559293)) (node (lf 7852597349) (lf 801734198536060970) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 945832895347048460) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3244381) (lf 458788) (lf 4765048839)) (node (lf 15637733513) (lf 864770297587531792) (lf 15637733513) (lf 15637733513)) (node (lf 120410282221707) (lf 8855337977568157040698) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211051) (lf 111063493148746) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140973575) (lf 900827137522073616) (lf 127554489745446) (lf 1140973575)) (node (lf 102816619602099) (lf 7084369463003828371480) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832787653) (lf 1117012568717344854) (lf 14832787653) (lf 14832787653)) (node (lf 140754200477928) (lf 74772696727560) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 810731505810817156) (lf 864786796906020910) (lf 909824987169898546) (lf 810731505810817156)) (node (lf 1531963) (lf 900822184887795740) (lf 1531963) (lf 1531963)) (node (lf 1810637) (lf 105013293023252) (lf 1810637) (lf 1810637)) (node (lf 3187075) (lf 7305712370893166362636) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 927848738507571264) (lf 108864805060676) (lf 188431)) (node (lf 11953940561512599404548) (lf 1117024660661076014) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274535) (lf 882810542271004722) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 91269397528596) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740205138888510980100) (lf 3342691) (lf 107758045659172) (lf 9740205138888510980100)) (node (lf 1053944578863022218) (lf 1116991673298485264) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132458688525) (lf 8265060184905422045248) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577380161132323242088) (lf 15839518828) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892968591) (lf 107212584484888) (lf 93464394399786) (lf 13892968591)) (node (lf 33538661834773) (lf 7896071238244798824472) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116164807) (lf 860280996443275272) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846135485) (lf 111059801817096) (lf 16846135485) (lf 16846135485))) (node (node (lf 13745439023113) (lf 136352529498158) (lf 909834881834975288) (lf 13745439023113)) (node (lf 9224227823600260169882) (lf 1080973869248479260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695200) (lf 14965735460) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326217) (lf 7305757406889440149516) (lf 3326217) (lf 3326217))) (node (node (lf 1564815) (lf 1008916280780783688) (lf 1062957271447437380) (lf 1564815)) (node (lf 118211393167559) (lf 7379562419573154644020) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454227529) (lf 122608834625592) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522875) (lf 1062930883168108564) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 882786896731209748) (lf 155653)) (node (lf 2214830097) (lf 927853684363739212) (lf 8707773038774536716358) (lf 2214830097)) (node (lf 127008023109831) (lf 1116998272784269364) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621357445551800392) (lf 122609640030264) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 9731907719) (lf 3342697) (lf 13288128548) (lf 9731907719)) (node (lf 4093992973) (lf 7379562399781945344016) (lf 4093992973) (lf 4093992973)) (node (lf 59929625468941) (lf 8265105220901695832128) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200706664) (lf 1044950575089516626) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224996691971784716) (lf 837753098071392280) (lf 846770194340085802) (lf 1224996691971784716)) (node (lf 33538930286629) (lf 7527172385566955733016) (lf 33538930286629) (lf 33538930286629)) (node (lf 999917328870719638) (lf 882810539452432392) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754267504860) (lf 127552476479496) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 48932092846089) (lf 900818892459933748) (lf 13288128568) (lf 48932092846089)) (node (lf 33539064504349) (lf 1008918473160097820) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564941984) (lf 122608834625572) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408145) (lf 8117414146134136815628) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335435) (lf 3162443) (lf 91263223513124) (lf 1335435)) (node (lf 1335331) (lf 1008923977362178134) (lf 8707809069770579001418) (lf 1335331)) (node (lf 57729259970569) (lf 8855446060660679245876) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 13154902084) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3309941) (lf 115456506216484) (lf 11476770955)) (node (lf 11745452199) (lf 1117024658647810064) (lf 11745452199) (lf 11745452199)) (node (lf 1062970472097464460) (lf 8265105225299742343240) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880275) (lf 6936606350433440595976) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 107214061027356) (lf 990885382684606506) (lf 5570453523)) (node (lf 103366241173652) (lf 8855419023669752184856) (lf 103366241173652) (lf 103366241173652)) (node (lf 67626072629275) (lf 122604674252808) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105583) (lf 76969572335628) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 927848737836482614) (lf 7785349176) (lf 12550627475)) (node (lf 1581247) (lf 7379508373079091216430) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 1004400584578973734) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 891789699818504204) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3293523) (lf 97860293378084) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 6420151563962208682000) (lf 1044950569250914386) (lf 10847144912192639614982)) (node (lf 58829979623499) (lf 1117012566569861174) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194661) (lf 122608834773062) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000833945388945089052676) (lf 107212047613968) (lf 8117414160427787976742) (lf 81000833945388945089052676)) (node (lf 131954281660560) (lf 8855220865286147522584) (lf 131954281660560) (lf 131954281660560)) (node (lf 63228026216531) (lf 1117024662674341964) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 9127100424) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836931263069331474) (lf 123158389325852) (lf 7453367409167124955186) (lf 10182836931263069331474)) (node (lf 1107989974220161174) (lf 918833285130780700) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1567305453124927564) (lf 9396019212) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 8657838145) (lf 765688906225369100) (lf 8657838145) (lf 8657838145))) (node (node (lf 85835946946058649289785356) (lf 963877535123947578) (lf 120958896275516) (lf 85835946946058649289785356)) (node (lf 614467) (lf 8855337970971087274030) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 891817740988891178) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 1062926485658894348) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 882808885621522468) (lf 11208351879)) (node (lf 7181033515) (lf 6641611572038928285712) (lf 7181033515) (lf 7181033515)) (node (lf 129207314768011) (lf 8265123232001670463546) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194347) (lf 1564760) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154239495) (lf 963859940119330832) (lf 91267250454566) (lf 3154239495)) (node (lf 133603213631667) (lf 8855256894083166552088) (lf 133603213631667) (lf 133603213631667)) (node (lf 120960373522580) (lf 1117015867520712794) (lf 120960373522580) (lf 120960373522580)) (node (lf 2056435) (lf 7305757404690416893960) (lf 2056435) (lf 2056435))) (node (node (lf 10268893331) (lf 918841538044854318) (lf 127555295051826) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 900825483422728220) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 14966489108) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 882782497342423052) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 1008913531800387648) (lf 909834882774548548) (lf 1319063)) (node (lf 13490495621) (lf 8043600170231632674868) (lf 13490495621) (lf 13490495621)) (node (lf 16577798375) (lf 11946156082) (lf 16577798375) (lf 16577798375)) (node (lf 3424565) (lf 8707628896098669903892) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 108861583835156) (lf 155659)) (node (lf 4362346521) (lf 1008918477656555596) (lf 127556637229126) (lf 4362346521)) (node (lf 8486430125394151096454) (lf 8265042163909842763828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 129757338239032) (lf 16712016103) (lf 16712016103))) (node (node (lf 10268778629) (lf 3285391) (lf 108859436351524) (lf 10268778629)) (node (lf 7315365925) (lf 7527172381168909221904) (lf 7315365925) (lf 7315365925)) (node (lf 130305886871749) (lf 8855446067257749012544) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303419347177) (lf 127556167467096) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956873) (lf 918823944382414872) (lf 8707746001783609655338) (lf 9731956873)) (node (lf 64325255864357) (lf 1117002668951797784) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348809) (lf 909832137216704520) (lf 53332287348809) (lf 53332287348809)) (node (lf 137454792966332) (lf 74774576037896) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 88520954912905) (lf 963877534721294388) (lf 1062960569982206008) (lf 88520954912905)) (node (lf 4362575901) (lf 136353266909212) (lf 4362575901) (lf 4362575901)) (node (lf 942181) (lf 778276) (lf 942181) (lf 942181)) (node (lf 3391763) (lf 7305793435686459179020) (lf 3391763) (lf 3391763)))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 1062940778772611108) (lf 7158066364012550996100)) (node (lf 417827) (lf 1008926174237950042) (lf 127557442535506) (lf 417827)) (node (lf 110514274869385) (lf 1116994974383554614) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 122608700555332) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 3187075) (lf 7785349156) (lf 11476885643)) (node (lf 16040452263) (lf 864774695634042904) (lf 16040452263) (lf 16040452263)) (node (lf 61028197556295) (lf 8855419050058031251528) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 666607514057605128) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 102265520603164) (lf 891810587452309554) (lf 12013707411)) (node (lf 31339772796951) (lf 1117024659184680984) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733439179) (lf 1004393985764278284) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 909804095509135372) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 1008913531129298998) (lf 7748515319844572790844) (lf 14698373275)) (node (lf 1581121) (lf 8264952088618760306734) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 12819152934) (lf 1925315) (lf 1925315)) (node (lf 3473695) (lf 115458116829196) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3211609) (lf 11945787428) (lf 13221601413)) (node (lf 12282290311) (lf 7526956208386795044880) (lf 12282290311) (lf 12282290311)) (node (lf 99740291179273090748661770) (lf 7379562422871689527354) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177963) (lf 108864469893190) (lf 16175177963) (lf 16175177963))) (node (node (lf 918813498284261508) (lf 878300893047848976) (lf 8707745999584586399782) (lf 918813498284261508)) (node (lf 63225610018867) (lf 7527082313574408159256) (lf 63225610018867) (lf 63225610018867)) (node (lf 12470512453668770955282) (lf 8855419053356566134862) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781943) (lf 91268592222216) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516071190675) (lf 16644595740) (lf 8707746006181656166450) (lf 99516071190675)) (node (lf 31339772813337) (lf 1080962874132037660) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305051) (lf 1044940126306500620) (lf 15101305051) (lf 15101305051)) (node (lf 2105537) (lf 93467883945996) (lf 2105537) (lf 2105537))) (node (node (lf 85837127663780156267462668) (lf 136351925428282) (lf 1062952873400926268) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 8265069182209072152622) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 105014769680426) (lf 15906709733) (lf 15906709733)) (node (lf 3326251) (lf 846758097832935444) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 1044938474622779428) (lf 13356032135)) (node (lf 102816082649227) (lf 7084360451406527102992) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634058123378647646346) (lf 7527172407557188288576) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943791) (lf 14764728412) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 1008913528579162128) (lf 8707664936990316838954) (lf 9731956871)) (node (lf 8929061900174174208146) (lf 7527109335172172431384) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14765555860) (lf 1564767) (lf 14765555860) (lf 14765555860)) (node (lf 16846315739) (lf 107761266884616) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 963877534318641198) (lf 990889780731117618) (lf 12282159251)) (node (lf 103916399583387) (lf 1008911876090232860) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 105013293514772) (lf 1827023) (lf 1827023)) (node (lf 3482023) (lf 945832893065134092) (lf 3482023) (lf 3482023))) (node (node (lf 1269911) (lf 136352529645632) (lf 120959433146436) (lf 1269911)) (node (lf 1630279) (lf 7084387492795500675124) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1062954527366152242) (lf 16040911015) (lf 16040911015)) (node (lf 3211577) (lf 801722103438393364) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 120956211920916) (lf 1204357)) (node (lf 6510092321) (lf 963883583041880142) (lf 1062958370959065158) (lf 6510092321)) (node (lf 48933166964805) (lf 8855355988668131672116) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712016101) (lf 12819333180) (lf 16712016101) (lf 16712016101))) (node (node (lf 13490069641) (lf 3482023) (lf 14093533220) (lf 13490069641)) (node (lf 1351139264657915916) (lf 8043708236831480463376) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 130305886871693) (lf 8043699260418551283784) (lf 130305886871693) (lf 130305886871693)) (node (lf 1153054011731837160) (lf 1062977068226936936) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10805715081) (lf 963877532842246168) (lf 111062083518506) (lf 10805715081)) (node (lf 64325524299797) (lf 8265060162915189489688) (lf 64325524299797) (lf 64325524299797)) (node (lf 1549291054346977352) (lf 945860934235734024) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1056863) (lf 666609714423037964) (lf 1056863) (lf 1056863))) (node (node (lf 84122707067016) (lf 1008913530995081268) (lf 15570108472) (lf 84122707067016)) (node (lf 12685107381) (lf 1008926169741606940) (lf 12685107381) (lf 12685107381)) (node (lf 876579) (lf 12818513956) (lf 876579) (lf 876579)) (node (lf 3293461) (lf 882782498684698636) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 846770192460890148) (lf 2483101701)) (node (lf 6778429477) (lf 136354073174106) (lf 15838576728) (lf 6778429477)) (node (lf 110514207752328) (lf 8855301946572114755638) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943787) (lf 122608700784708) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3383707) (lf 6567806593440074252326) (lf 1155085)) (node (lf 1433745) (lf 1008889885857382424) (lf 1433745) (lf 1433745)) (node (lf 12322920488879339913230) (lf 1117024662405906504) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1675403390463279156) (lf 8117233999950018412552) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 12013756563) (lf 109964249595932) (lf 97862440910898) (lf 12013756563)) (node (lf 65424633159703) (lf 918829986595848220) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029675162) (lf 1004400582834143244) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023647) (lf 1044912086343516172) (lf 2023647) (lf 2023647))) (node (node (lf 33537051025421) (lf 136352529563702) (lf 108864268189756) (lf 33537051025421)) (node (lf 11806492703664705601568) (lf 8043618181331607306286) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8929278100447367282850) (lf 1004423674323501094) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 129751768203276) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3473755) (lf 97864319909924) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 1116976280135467024) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 8855301948771138011194) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676941) (lf 14966931530) (lf 15906676941) (lf 15906676941))) (node (node (lf 112159850864772) (lf 864780748316999696) (lf 115459861659686) (lf 112159850864772)) (node (lf 63225878437907) (lf 8264952076524132401176) (lf 63225878437907) (lf 63225878437907)) (node (lf 16309248211) (lf 1117024662808559694) (lf 16309248211) (lf 16309248211)) (node (lf 140754200477928) (lf 8707628889501600137224) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10268876933) (lf 878301994572759086) (lf 7748524321546269409330) (lf 10268876933)) (node (lf 1405154423445291032) (lf 1080963973643681820) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101305037) (lf 105013292859412) (lf 15101305037) (lf 15101305037)) (node (lf 17248952545) (lf 801717703244398604) (lf 17248952545) (lf 17248952545))) (node (node (lf 778273) (lf 918839888039215168) (lf 8707908141265799938108) (lf 778273)) (node (lf 11953832472922519257092) (lf 1117012566032990254) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 105015306289202) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 1062930883167944724) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40133315338245) (lf 3228003) (lf 909834881834975268) (lf 40133315338245)) (node (lf 837765199679471754) (lf 8043591143241168617488) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928551710789) (lf 1117002671636152384) (lf 59928551710789) (lf 59928551710789)) (node (lf 8855513644349823500462) (lf 15571083368) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 136350381768720) (lf 891806189405798442) (lf 13892706443)) (node (lf 31339638579237) (lf 7379562404179991855128) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254343) (lf 1004384089891045384) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846119099) (lf 108860778528776) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 1080959579020197934) (lf 103359999082552) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 927851479636181020) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450695256) (lf 105015306240036) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3227913) (lf 1062926485121597452) (lf 3227913) (lf 3227913))) (node (node (lf 1237135) (lf 927851487487967304) (lf 945863679793578052) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 8264979113515059462196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266164902) (lf 122608163455032) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 945837291111645204) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 1062930883168370708) (lf 1204359)) (node (lf 12953329809) (lf 1080977171206242382) (lf 120959835799626) (lf 12953329809)) (node (lf 48933166964745) (lf 8043744285419708792884) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175145161) (lf 122608163913788) (lf 16175145161) (lf 16175145161))) (node (node (lf 5033271307) (lf 3178869) (lf 15838576676) (lf 5033271307)) (node (lf 11142112669538808283150) (lf 8855419019271705673744) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306960629901) (lf 7896134315027861192776) (lf 130306960629901) (lf 130306960629901)) (node (lf 7986896947) (lf 5460866824533992112136) (lf 7986896947) (lf 7986896947))) (node (node (lf 1812111379) (lf 1080971123154092056) (lf 127554758180906) (lf 1812111379)) (node (lf 103366241173652) (lf 1117005967486730264) (lf 103366241173652) (lf 103366241173652)) (node (lf 1794139) (lf 990896930509520904) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 8707529812508821061644) (lf 909407) (lf 909407))) (node (node (lf 3959660571) (lf 136351521988660) (lf 990907372917112888) (lf 3959660571)) (node (lf 532543) (lf 136354475016220) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 129757338239012) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 108861046964236) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3539279) (lf 945849385739436068) (lf 4630618117)) (node (lf 56628540203047) (lf 136354475827296) (lf 14764900444) (lf 56628540203047)) (node (lf 127556839309448) (lf 1117002670965063734) (lf 127556839309448) (lf 127556839309448)) (node (lf 9224444023324234301610) (lf 14966898758) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5167521805) (lf 95668450910254) (lf 97867675353126) (lf 5167521805)) (node (lf 1581201) (lf 7084333434206809341976) (lf 1581201) (lf 1581201)) (node (lf 1071978770998050958) (lf 8265123241897275113548) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986667575) (lf 74770549080072) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944596496403) (lf 113262784528412) (lf 846774592386596914) (lf 15944596496403)) (node (lf 135801968418983) (lf 819754091852234780) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817037) (lf 891817738975625228) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445859000902036996286) (lf 6936723446222775697420) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537050976269) (lf 918836589504331834) (lf 7748542341442337062972) (lf 33537050976269)) (node (lf 1153027620231151776) (lf 7527136368864564609070) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047258181) (lf 105014769418282) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 990868890010189836) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3277149) (lf 115454224302116) (lf 9597689991)) (node (lf 1908873) (lf 900799095143366672) (lf 1908873) (lf 1908873)) (node (lf 129206375243915) (lf 1117002671233499194) (lf 129206375243915) (lf 129206375243915)) (node (lf 7584211047) (lf 122609103437898) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154255887) (lf 918823943845543952) (lf 129753513033766) (lf 3154255887)) (node (lf 100617462112403) (lf 7379517368183718068248) (lf 100617462112403) (lf 100617462112403)) (node (lf 14832787605) (lf 8855446079352376918102) (lf 14832787605) (lf 14832787605)) (node (lf 17181909224) (lf 990866690986672136) (lf 17181909224) (lf 17181909224))) (node (node (lf 1237015) (lf 878307492130979886) (lf 909824989048946738) (lf 1237015)) (node (lf 33539064487979) (lf 927843783054671900) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 122605479067668) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 97865930522636) (lf 3219847) (lf 3219847))) (node (node (lf 516111) (lf 963877535526600768) (lf 891820484265033796) (lf 516111)) (node (lf 13758963909) (lf 6863008549512073887796) (lf 13758963909) (lf 13758963909)) (node (lf 7449927719) (lf 1004410480989077554) (lf 7449927719) (lf 7449927719)) (node (lf 3522863) (lf 6567806583544469602324) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740205143286557491204) (lf 3178857) (lf 1044942872669356068) (lf 9740205143286557491204)) (node (lf 8633913991695749628042) (lf 7896026197850478526480) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928551710733) (lf 1117004870659440704) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242088) (lf 1564788) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 783715955561054232) (lf 1062942977796014122) (lf 7600842263877932630150)) (node (lf 64325524299827) (lf 8043645190834743672856) (lf 64325524299827) (lf 64325524299827)) (node (lf 118211661586583) (lf 860285394489851912) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248919773) (lf 909801897425715208) (lf 17248919773) (lf 17248919773))) (node (node (lf 31337759301641) (lf 819754099167117364) (lf 13153894456) (lf 31337759301641)) (node (lf 1548349) (lf 136352864206876) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450662432) (lf 122608163455012) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3178765) (lf 7453331359479384997900) (lf 3178765) (lf 3178765))) (node (node (lf 1826959) (lf 1080973874818842696) (lf 107759924871236) (lf 1826959)) (node (lf 127007486189767) (lf 7527136372163099492404) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282160193960349040712) (lf 122609103093816) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3350935) (lf 81371645542420) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 8560172037099036901396) (lf 286725)) (node (lf 4362346525) (lf 927853686511222860) (lf 115462009143366) (lf 4362346525)) (node (lf 118211393151111) (lf 7527172400960118521908) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621357445551784008) (lf 12818513976) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 10268778631) (lf 3178861) (lf 945864778902454308) (lf 10268778631)) (node (lf 7315365931) (lf 7600923328666862616592) (lf 7315365931) (lf 7315365931)) (node (lf 12249124504285601153036) (lf 1117010368217661504) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507192107241) (lf 115456506216511) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1224996691971784712) (lf 878304192119652376) (lf 8707709972986590625834) (lf 1224996691971784712)) (node (lf 33538930286613) (lf 7600959361861928157208) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553951382) (lf 1004410478170505224) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754267504828) (lf 129751499767816) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 84628054252200188107210772) (lf 900827139937992756) (lf 108857557303352) (lf 84628054252200188107210772)) (node (lf 4094124061) (lf 1080976068271767580) (lf 4094124061) (lf 4094124061)) (node (lf 140752589668512) (lf 111063492804644) (lf 140752589668512) (lf 140752589668512)) (node (lf 3457297) (lf 8560136003903971360780) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3195211) (lf 846767993437601828) (lf 1597579)) (node (lf 303139) (lf 1080981571400237142) (lf 1062960570519355466) (lf 303139)) (node (lf 57730333745161) (lf 1117015864970575924) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742763) (lf 13154115652) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3342709) (lf 120952453791780) (lf 13624254603)) (node (lf 11745452175) (lf 783709901133414424) (lf 11745452175) (lf 11745452175)) (node (lf 8707854107422429315212) (lf 8855401035659521736776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 76974940848136) (lf 16577880243) (lf 16577880243))) (node (node (lf 82814444134824463330082835) (lf 98966985670684) (lf 1062942977796276266) (lf 82814444134824463330082835)) (node (lf 12617949332) (lf 1117012564556595224) (lf 12617949332) (lf 12617949332)) (node (lf 104575551798932480008470554) (lf 860268902083624972) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105567) (lf 846753699786424332) (lf 2105567) (lf 2105567))) (node (node (lf 14698111123) (lf 963870386754863158) (lf 129750157590584) (lf 14698111123)) (node (lf 1564859) (lf 7527082325669036064814) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 122606687027238) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 111060070252556) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3342675) (lf 846774590507466788) (lf 10000343173)) (node (lf 12282355879) (lf 6641512492847125954576) (lf 127551134302296) (lf 12282355879)) (node (lf 58829979639883) (lf 8855446061760190873654) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194637) (lf 1004423676470984774) (lf 7584194637) (lf 7584194637))) (node (node (lf 112709673787531) (lf 783715955024183312) (lf 8707709970787567370278) (lf 112709673787531)) (node (lf 1466419) (lf 1116988375300423704) (lf 1466419) (lf 1466419)) (node (lf 63228026183699) (lf 8265105228598277226574) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880279) (lf 74772696563720) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182836929063844724740) (lf 131952334995484) (lf 107764085456946) (lf 10182836929063844724740)) (node (lf 1107989974220062870) (lf 927840484519739420) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12839366271999406604316) (lf 14966423564) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2105593) (lf 6936741460621285212172) (lf 2105593) (lf 2105593))) (node (node (lf 85837127537679366701088780) (lf 981886984287633466) (lf 127555966140476) (lf 85837127537679366701088780)) (node (lf 680003) (lf 1117002670428192814) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 12819185706) (lf 7852564549) (lf 7852564549)) (node (lf 3162411) (lf 765693303332306964) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 909830483788398628) (lf 13355835527)) (node (lf 7181131819) (lf 6862972500923845558288) (lf 7181131819) (lf 7181131819)) (node (lf 8634058124478226456770) (lf 1117012566838296634) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194343) (lf 778328) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723143) (lf 963877532305375248) (lf 801734195918815274) (lf 5301723143)) (node (lf 6863008549520194945170) (lf 1116992773347000344) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14765670548) (lf 1117024663613866074) (lf 14765670548) (lf 14765670548)) (node (lf 2056427) (lf 103363220307976) (lf 2056427) (lf 2056427))) (node (node (lf 10268893319) (lf 927837191689322542) (lf 11946328114) (lf 10268893319)) (node (lf 103916399648939) (lf 918839882200645660) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 122605479329812) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 891789696731381772) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 1080969474624847936) (lf 909834884653596740) (lf 1319055)) (node (lf 15369609413) (lf 8264961099116549947444) (lf 15369609413) (lf 15369609413)) (node (lf 15638257863) (lf 14966734898) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 801722101290909716) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 111060607123476) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 1008918479804039244) (lf 129755660517446) (lf 6509830169)) (node (lf 8486466154191170060422) (lf 8855337974269622157364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 12818743352) (lf 15638257865) (lf 15638257865))) (node (node (lf 13490004101) (lf 3375473) (lf 13556596772) (lf 13490004101)) (node (lf 7315169293) (lf 8855337954478412857360) (lf 7315169293) (lf 7315169293)) (node (lf 112713566560397) (lf 1117015865775882304) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177961) (lf 12818743384) (lf 16175177961) (lf 16175177961))) (node (node (lf 88520417976457) (lf 918841536568459288) (lf 108863060230186) (lf 88520417976457)) (node (lf 64325255864341) (lf 7600977376260437671960) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348761) (lf 12818907144) (lf 53332287348761) (lf 53332287348761)) (node (lf 140753327849660) (lf 1044909888126124040) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 720660063086346376) (lf 981883685752750132) (lf 14093533240) (lf 720660063086346376)) (node (lf 4094074909) (lf 1008923970718318620) (lf 4094074909) (lf 4094074909)) (node (lf 876647) (lf 1826852) (lf 876647) (lf 876647)) (node (lf 3522835) (lf 7453367388276404027404) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1089541) (lf 3342667) (lf 91267250044964) (lf 1089541)) (node (lf 1368227) (lf 1008926176385433690) (lf 14093811794) (lf 1368227)) (node (lf 128106595147913) (lf 7379562420672666271798) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 1044942878508122180) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624369291) (lf 3219847) (lf 1062977062656868388) (lf 13624369291)) (node (lf 96218744414351) (lf 900803493189877784) (lf 96218744414351) (lf 96218744414351)) (node (lf 43435743043599) (lf 1117012567777820744) (lf 43435743043599) (lf 43435743043599)) (node (lf 1126035163082014898) (lf 666607515399782408) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14161191059) (lf 107214866432028) (lf 909824986230226994) (lf 14161191059)) (node (lf 31339772698647) (lf 810743593928343580) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003542139083) (lf 860280996711710732) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056415) (lf 9395535884) (lf 2056415) (lf 2056415))) (node (node (lf 981886983751221386) (lf 1080963977066709046) (lf 882808886963765308) (lf 981886983751221386)) (node (lf 11806208975238779568160) (lf 8855247898978539700270) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925283) (lf 14966636582) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 9395961868) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 945853783786012708) (lf 13221666949)) (node (lf 15503646887) (lf 8043465042451602014224) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233316286277107722) (lf 7527136375461634375738) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726093) (lf 122608835002438) (lf 15906726093) (lf 15906726093))) (node (node (lf 918813498284261508) (lf 819744752043212816) (lf 108862791794726) (lf 918813498284261508)) (node (lf 63225878454323) (lf 7600869289869380583448) (lf 63225878454323) (lf 63225878454323)) (node (lf 14698602707) (lf 1117012568180473934) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 765686707202113544) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876947) (lf 810743601377476654) (lf 882803391284674610) (lf 10268876947)) (node (lf 35737953558553) (lf 136351521865756) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853197) (lf 1062954524816015372) (lf 14832853197) (lf 14832853197)) (node (lf 17249018097) (lf 7748398199865981878284) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736230924) (lf 136352529596474) (lf 103361878360124) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 1117005968963125294) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1044940128319766570) (lf 15638241477) (lf 15638241477)) (node (lf 3375405) (lf 882786895388770324) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 1062952873400696868) (lf 7305658333200028598407)) (node (lf 129205167055019) (lf 7379508356586416799760) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 7896107289032050409536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 14967079004) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745239183) (lf 1080953530431176720) (lf 801734199945347114) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 8264979098121896673304) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 12818743391) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 882780299661443080) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 981880387217866798) (lf 1044932977064869938) (lf 14429642899)) (node (lf 138001394393259) (lf 1080969471201902620) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 122605479559188) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 76971719983116) (lf 3383707) (lf 3383707))) (node (node (lf 1269903) (lf 918844286085726280) (lf 127556503011396) (lf 1269903)) (node (lf 47834058006599) (lf 7379535397975390371892) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 105015306780722) (lf 16577781959) (lf 16577781959)) (node (lf 3277113) (lf 801722105317441556) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 127553281785876) (lf 1335429)) (node (lf 10805780625) (lf 981897979403911246) (lf 108859436499014) (lf 10805780625)) (node (lf 57729259987013) (lf 1117004869854134324) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 12617244732) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490135177) (lf 3506545) (lf 720932) (lf 13490135177)) (node (lf 1351139265865924620) (lf 8265069165716397735952) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 130306960629957) (lf 8265060189303468556360) (lf 130306960629957) (lf 130306960629957)) (node (lf 1990771) (lf 127556167565416) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 1008913529116033048) (lf 115460130095146) (lf 720655664502898824)) (node (lf 64324987297813) (lf 8855355973274968883224) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691792317210438467608) (lf 1004418174752014344) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007727) (lf 7231790286609372577804) (lf 1007727) (lf 1007727))) (node (node (lf 87971199107208) (lf 1080962877555081268) (lf 15838576696) (lf 87971199107208)) (node (lf 12953559221) (lf 1080983764853276700) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 14965997604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 8707745985290935238668) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3408207) (lf 882798990016725028) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 1080987066810892384) (lf 950360) (lf 10773348927598900822020)) (node (lf 1044945627757707400) (lf 1116998272918487094) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846250187) (lf 909835989198389318) (lf 16846250187) (lf 16846250187))) (node (node (lf 42333143932939) (lf 3408255) (lf 765703199876530214) (lf 42333143932939)) (node (lf 1974447) (lf 1080947480969052184) (lf 1974447) (lf 1974447)) (node (lf 131405532717255) (lf 1117005970976391244) (lf 131405532717255) (lf 131405532717255)) (node (lf 1675403390463279156) (lf 8707529810309797806088) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 14161240211) (lf 112161125400604) (lf 990889780730855474) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 927837185984806940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 122604942196748) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023615) (lf 1062926485121433612) (lf 2023615) (lf 2023615))) (node (node (lf 51129237069837) (lf 864793393975787578) (lf 7748524327043827548220) (lf 51129237069837)) (node (lf 11806492703664705568800) (lf 8264979110216524578862) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 122606687518758) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 9396191244) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 103358120001572) (lf 2617319431)) (node (lf 1368201) (lf 810727101253779472) (lf 1368201) (lf 1368201)) (node (lf 113813212455051) (lf 1116998273186922554) (lf 113813212455051) (lf 113813212455051)) (node (lf 1080994218402152652) (lf 1044946177043005514) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1171471) (lf 878307490117713936) (lf 11140792358) (lf 1171471)) (node (lf 92487031319406406334308386) (lf 8855247886883911794712) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14698569875) (lf 8265123247394833252438) (lf 14698569875) (lf 14698569875)) (node (lf 17181909238) (lf 97865662087176) (lf 17181909238) (lf 17181909238))) (node (node (lf 12147957909) (lf 837765199141748782) (lf 891810588660383794) (lf 12147957909)) (node (lf 1405158271937331224) (lf 136351656099868) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1843421) (lf 122605478903828) (lf 1843421) (lf 1843421)) (node (lf 17248821441) (lf 6936777489418304241676) (lf 17248821441) (lf 17248821441))) (node (node (lf 221199) (lf 918841539252813888) (lf 1062952873937961020) (lf 221199)) (node (lf 97926681079912863791333380) (lf 8855446057362144362542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 122607492333618) (lf 7449944167) (lf 7449944167)) (node (lf 3408175) (lf 81371645378580) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40133852274697) (lf 3260771) (lf 13153894436) (lf 40133852274697)) (node (lf 1053944579064422562) (lf 8264952072126085890064) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 42336231399437) (lf 7896125303430559924288) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 15839256684) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 136349106069520) (lf 11408965674) (lf 11745222791)) (node (lf 64325255864371) (lf 7527136356769936703512) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106488855) (lf 105012487553032) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846266589) (lf 8707754990291166740488) (lf 16846266589) (lf 16846266589))) (node (node (lf 7896026202252887867526) (lf 1080971124630487086) (lf 990895278289027128) (lf 7896026202252887867526)) (node (lf 9224227824150620029082) (lf 963880277192015900) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738600517664) (lf 122607492284452) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260681) (lf 76973599031308) (lf 3260681) (lf 3260681))) (node (node (lf 1564823) (lf 963880284506996808) (lf 8707809066472044118084) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 8855274923874838855732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 107764957872184) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 81369766494228) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 81371645804564) (lf 1335431)) (node (lf 15100813457) (lf 1080977173353726030) (lf 127556905664586) (lf 15100813457)) (node (lf 57729259986953) (lf 8265123228703135580212) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016073) (lf 891820491177246788) (lf 16712016073) (lf 16712016073))) (node (node (lf 5033517067) (lf 3195253) (lf 950308) (lf 5033517067)) (node (lf 11142328850567594852390) (lf 1117012564019724304) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062970472097464516) (lf 8855365006862502707272) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8255332403) (lf 630578717038575624) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 136350381834264) (lf 129753781469226) (lf 3422724115)) (node (lf 12617949362) (lf 8043744270026546003992) (lf 12617949362) (lf 12617949362)) (node (lf 51133398278219) (lf 1044940126038065160) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 747674506507878412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107144219) (lf 837769597188259894) (lf 120952453791800) (lf 6107144219)) (node (lf 516155) (lf 136355548889116) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 12818743332) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 7748524300655548481548) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3162451) (lf 93464394285092) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 136355549306992) (lf 129757942218856) (lf 10846928735012479320070)) (node (lf 1663051) (lf 8265060179407863906358) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 945864786217418822) (lf 1941613) (lf 1941613))) (node (node (lf 1946263557) (lf 734170311808974864) (lf 11140530214) (lf 1946263557)) (node (lf 1974465) (lf 7379481339386699038744) (lf 1974465) (lf 1974465)) (node (lf 1071978770998018190) (lf 1117012568046256204) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130803) (lf 846751500763168776) (lf 16712130803) (lf 16712130803))) (node (node (lf 29139004497941) (lf 117660831105052) (lf 8117414167024857743410) (lf 29139004497941)) (node (lf 135801968320663) (lf 837768490630152220) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555816989) (lf 1004411577950584844) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 91268860657676) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 927843788759089210) (lf 8707773033276978577468) (lf 51129237020685)) (node (lf 1597507) (lf 8265006131814288850990) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 93464864161834) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 1044912086343942156) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3293533) (lf 5906038820) (lf 10134560903)) (node (lf 15570616456) (lf 918813493921284112) (lf 15570616456) (lf 15570616456)) (node (lf 129207314800843) (lf 8265060181606887161914) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 14094426194) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 918841536031588368) (lf 11141021734) (lf 5301739535)) (node (lf 133602945179827) (lf 7527091320773662916632) (lf 133602945179827) (lf 133602945179827)) (node (lf 14161584277) (lf 1117015867252277334) (lf 14161584277) (lf 14161584277)) (node (lf 2056315) (lf 1062924286098341896) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 900815593925050414) (lf 115460666966066) (lf 3691192343)) (node (lf 67623924949035) (lf 1008908577555300380) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 882810540257738772) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 8707664920497642422284) (lf 3285391) (lf 3285391))) (node (node (lf 778255) (lf 981890282822516800) (lf 8707755023276515573828) (lf 778255)) (node (lf 125907840344261) (lf 7084369478396991160372) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 891817741525762098) (lf 7986798631) (lf 7986798631)) (node (lf 3162419) (lf 765693304271880212) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205143287027277830) (lf 3211625) (lf 1062957271447273508) (lf 9740205143287027277830)) (node (lf 4093992997) (lf 8264961079325340647440) (lf 4093992997) (lf 4093992997)) (node (lf 59929625468997) (lf 8043708263219759530048) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657386792662171752) (lf 950367) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1187857) (lf 878297595049787416) (lf 93466273447978) (lf 1187857)) (node (lf 29140480991253) (lf 8265006119719660945432) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164759) (lf 1004400582565707784) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248919741) (lf 115457848393736) (lf 17248919741) (lf 17248919741))) (node (node (lf 31337759285257) (lf 837768497676632116) (lf 107758045659192) (lf 31337759285257)) (node (lf 4362575931) (lf 927853678659469340) (lf 4362575931) (lf 4362575931)) (node (lf 140752589668572) (lf 107764957872164) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195149) (lf 103363488743436) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627507527822) (lf 136352864206883) (lf 8707908145663846449220) (lf 8191210140627507527822)) (node (lf 113812943986823) (lf 8043645206227906461748) (lf 113812943986823) (lf 113812943986823)) (node (lf 1621357445551800420) (lf 1564728) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3375425) (lf 103364025614356) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p35524 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14622c3c7550b0d4bc654680b916e54bbe5be80c319354bb655180b917394bae287851119654ba655c80b914a93c6e78d818503023c5278dcf6f02fe3c6a973c4250b7a0f627efcecf1fbe060487d4beb95ce4b9c5f5834f18094b9e5738ad8a5cb1cac39086daa5c705ac28352e1807a0f6a96fc1e303da06421edc5c307b520564308814a5bb078c0f681968f2b21843ca52db902e1e5e3fe8796897b159c07884bca5b30e943ab822107794b5e3ab8584a5ab1d3438552d38cc20e8c06e82a0a5a3157c3a0857aa59f18cc3a3873ca59b0f2c2b6856b08214b2e3ab92ca8fbf22b43ef52cb8ace08842c352c9842e4b1e0788116833306648f885c7248506662e085c323e506560ca81e503314b1609c84d8866f0e8419b52c38ee6203a94cc39d25314b0601b83d6a57f0f2c03380fb08214af68f5847f24614aee8f584831f5d11a60538468a5731ffc95bc8b50fa94ad60f481fb022d4ace2af857b038e4ac6432879f91621e7a957c16b032d18ce37386e50b690356319867481a3034400980d4a54f48848f892a723c14886910847708ea3ed2910d22109063e9a956ceed1e0e11d477d52ab83ae0412954c19f0a554a9e23e84751f21206e2b680fb10354a96053846ca5471bb426a8534a5433bb478384831d4d4a7e2e6862f0cad4a762af8215253215ec94dc80710d721b44355299842a0eda94bc04b025200b294ac1690432065a949c6e303460d8a948c3a70de64a3e332873ca51b013c1f5528b8c161b4a944c6ad02720baa943c5bf046d4a162f0805b07f121fe03d88198f6a1dce45787728ebb203c3ae887f10311b76375873c8db31b7439186d8a5071d2438252818eb620321e9c3c107a549fe1e083daa4fb0db40ff527b9022222e454888aa4f3043c065527786261ada93ac6cf02ea0d12412c825115a2032939c18d031607fa938c5c700820f6a346c68d0d0e1cf2937c121029149b636781750a0d49a61e3869902421332933c14916eb1ee43c9c88d0f25221e02683ea90871ba429a482d814a032a413c5670b0d207e1e6863b016211aa3b1c5bb0ee61de43ae8763113e220c35a88198b22180a003c007000a20623e3c0a5054a09e23dfc15b004604a408980ca825304ac09481fe8f431404368476b8fbe22b444e40758bb61f04301876b0f7d01ce03980dd00ea037c07f80d70a361f1c3d08035091e363c1ee8b751666206e33984bc8e1f15b433984c08e1b1c34390870e90331a6c16c47f382d2063a3e2c56d09791d9e3b387c48fcb218440f47cb916a223a3e4c8ad10491d6e3ad88188f83001c00085db04851dae456887c80e703fc01a802f0a361f1c03980d509364272039c035213e1f0423880350a361f1c247908f0c4a000c00480df089a20943ad807300ea1daa3e3c037006a41da3e0c0ff0a361e8601780d48b1f163c413476b8b721daa3b7c7670fe51db63f583548ed721f444e85dc8ebf1d7c42143f78bb20fda3b4c6030c931d7443f45dd8c061644358407380e600d484d82592051163e3ae881a80e703fc01a802f00e6146c06580a520750b363e088af0fc1077645787c080e7037403a8007000201cc16685db04861efc3e0875b0eba21f43e4887303ba162c30141dd81ba07740eb81d3006a00c40198009000e000c1358387038a1e743d1876f0eda1fd43e9836305321b842dc8596859b037406f80ff006a00bc00480070006000416682430f821d74413851b01aa032c23880a7211e18a422642cd81ba037c07f8035006200bc00480070006163c166838704d61f2c3b1882d24ce3cba166c5dd0b1e162403980dd01be03fc0ee81d703a600d40188033005e00240038003038a1e743cf87a30ede1da43b687f511221f4c14c82cd0a3700d41afc0311e5d0c663b1882c859b03540658471014e423c2268825105a1d6c3b188870f9609ac1b187110d06192a039c2cd01ba01cc01a905b000e00041958355063208fa1abc8ad0f7d0c663df88ad0fd50b3606e81d703a600d40188033000e000c000838f038a1e8c3b687d30532189c166823f0f821d743e4826b06be0b3c934800101ba001c11f87c10eba21cc413803500620e3c01981d703a607143d1876d0fa60a6406f80ff005e002400183190b2e192422687c71e5d0c6600080dd000e08fc3df875b113a212c3f5803500620e3c01981d703a607143d0876b0fca1e743b788b300ea01cc0ef81dd0b1217742ef871f0d620c641ab87450a3549ae2ed8602a4d3000406e8007047e1f043ae882701fe037c01a8031005e00240018f3324cf0354238844d0f8f032c053908e859b00d4018838f0066075c0e981c50f461db43e982990c4e1e843b587e501ba001c001832b059a0b2418c826b0b821f1c3ad889d0d6149962e086b0a4c70424930c8690f0f22543c3525f82de05cc016525d82e205b4016525b82ce0594016525981ba041a1dac39d076930de042808b0059040605c810095cf2b9c61b834d16052b9e1a5835115cd0abe11782af04e9495e23f8f02a31b2c64661850f197545ee92b918d090645ea92bc47d08ee460292ac5bb0d61494e11780210b4e0952928c22f0b4a0b9412a42f3a4a20bcc929907105ea4502179c30905e60c1482a525385ee0c348235251a262416c17c9172a49f019403481fea49b05a40ca43d587820f52925c2150765) (ReplayFast.packedGroup 6 0x1d141da537d8caa1c129bdd3452562072a9bcc745076a4a6c2bd537781be12ca9bac87b0d054dce1c98bf901864dc60ce81caa6df029c069536d8dd214da9b5c65f07de12d29b4c71107694d9e4048898a6cb1d644065363843e16129b0c21f104d4d7e061864705314d769ac857c8f371e6c403535b8af64d664358896a6af20d43c153558cc60a8a9a9d29d0d054d460e58109269f1e1c3d1534d8ebe204a9a5c47720ed4d260fa8196a68f4984083531d8436209a984c0df18354bfe40a87aca5cf00b40a78192a5c31e3443152d7815202c43e25263842602f4931857aa583017402f81fea567078443b52a9820a1a0494ec78b11314a3e2e39338a51714ec27652878cd21a5293cc0df020d49de1b287fb8ff621ba92cc1390d5a0bb2149c7d10525492e11993088f7f012c3df48b98096032a2eec5bb0bb90cce1148332916f107c97f48b584124aca459c5c924ed22c61ce929c8203081408048af89064b82456c03725cd22ae373928e915308bc98e45df8746177a451c56725ad0f6e1e083da91370f0496048958ac24aa21fbc3c307ed224e1139286911b011493c486d8d824a2a430c7470e111f1e11887c6876f0e741db42a187460a82135c22b04d511461e2845090af084492c457b8abe15ea1f9c3c307e50fe61e183f886730e8419c424584520912120c2290481090e1148242847f08a411f42a387460a8a14ec3a3053911361e2844c853f0e8c14f4237844e08da16bc22d05ad202e1ce924a87670e741d943b1873a0ec21d7c39d075d0f5e1e083d689970f1c26543f587860fd2264c3c70991149e2b085268a57158429544b38aca12ca3c7c80b0f1d049e40581269013202c40447fb90161fea3eec80b0fb91e2e405878a83c321b40f047a590da1e92419c86d106520ee436883a8ffb21b442b478990da1e223cdc86d0f35003e3fe800e8f7b1ff43de477b8ffa1dea3b0c8610ec1217e430885e908b2184422487b912a224a41cc89510711f6644a87d88fa722543e946a391561a8a424c8ab1091208e45588228ecb22c43b248539162214a418c8b110611fde45887f68fa322c43e84875916a21d23c6c8b50f19214645a8850906b22d441a47f5916a1fd243cc88d11452176446885c909f223442747ef911a1fba42dc8a910b520a645488288f0322a43c0484d915e21323f6c8af0fd91ec645687b08eb322b43ac483f915a20fa38fc8b70e3d21de45c871e90eb22cc38f46a391361a8a2cbc8770b2d21ce43a859690e321cc2cb47b190e2165a3d7c87b0b2d1eb643c859683c31ebc0f047a98f5a07823c7c7b103c11e363d481e0824f1e3c09347658f1a049a007c765001d1d863b0800e8eb31d640074361873e0d821b1c39f06c50d961cf83648a53158429444f98ac613e2258c565096112d62b284b488970f14225444f878a113a224c3c5089113361e384cc8af3157c2bc45758abe15d22bbc55f0aed4cc61189330a6430e9c99048438ad2210a2c3c5670b0d4c061d29300a61b159c98652e38ad64b8a988c23126214c0e1d39302a68b084c96852998e8a4a62234c3cd08d14b1635692c4a54b0f349525271878249c2949c39f25254a161e19284a51b0f2494648878792221a951c56925450ac61d582b0898315b42604275846209d213cc23104f109de118827687d70f241f545318ad214c2237c3cd08dd119e1e68466897715b425d44b98ada12e225fc56d097d0d0e1d48342868f0ea41a3434987520d221bdc3a706f50dd61d3837486e70e9c1b94255845e095213dc23104f50abe05482ae85cf08cc17342eb84660baa26cc3cf09b1103e1e5840e8a1715ac28545098ad61422283c56b0a0d0d061d48340868b0ea41a242ef84660bba174c23305d10bb611982ec84fb08c413e441187961042206c3cb081910261e5840888170f2c205446b879a11aa236c3cd08d9140e2b585028a0b15ac28243bd874a0ef229cc5690a7114d62b485348a6715a429945378ad214da2c0c5670b0115fe2b3857e8b0b159c2c2532987964ca297bc23125ed49b62b5926ca51308cc9445275875249d23ccc8ab0f314d0e0cf8c228f571eac0f0534180820f6299fc12125b51f9e45587e6a67b01940ff533ba66a1ad299cc6b5266f0f6499ac81511494cce08f92daa6630a9c0548278a65f1e5445245f18be217a436a532d8c9a19442da532b80c201b421c532980da17cc208532781ee03cc01643d987820f62992c3a90d8a05a41a247a7841221bc0e4880b0f4d4c8e0e48291038d4c8637583748afb157c2be46658cce19942da531f875205a41a0531d854a09da7d5c47509063eaa98dc7230e561c1296dc3c10082051c96d83d8a6330f3c1e484e8a60b4c145b8837f16c54c5e2b586cb0802142298acb1901762952989d29b07694c461e6863b0b694c3e025882c8b07159c10d874b0b050dde1d38376a61b086c2c147cd8ffa1f32985c1eb03f2063a984c2ef005a09b40d48378a60f17c42f6873c85b308b416c5305870e0e3462b53038dd60dda947c749251d4c063a683bca5ff176402c860325fb01f497dc8830ef321843bc47d5842e065a3e5c3a504320e5c1de469d8f961f522efc0dd05450cce2ef869d0666165c122876710f50de61d38378a5f30e9c3758378a5ef18ec058827aa5eb16f430152f38ce219b42da451989e2)) (q (ReplayFast.packedGroup 6 0x32a42878b0c826f14345914133826e04cc0ff5457899e140a53dc0f90cd229eaa2ac2470561301613c866b18094dfe10a87ff26fd514e33980fb097d514699a86b0a89f0dfc13193aaa89b188412f544b85e2509c1795449842a098c1bf86e303464dfc1b287f71001511e05293a0a88b30a41eb53a18c6209e23e9c21526fd1f3e37193a0852f098c1bf82970f9e1f4c95b880505421c4c1da544386962a025fcd411035a2fe41bc53958dc64e52a20c19d0dc614fc9d7c365275e072a1fec3dd0ab61ba42298ad926fa14c424f81ef09aa193c1fe84ba904b21d441252ab840a1e243d292aaa87f498408254158e82084ca0a543d829e055401653f9a7f20412a1dc045019550e62678506a5c3157c287816125c215f2a19d433034e0b9aa1bc057048950ce944943305d150d631c827aa8671aac29a5431808e0262a17c16d068150b641c8868a8570d0436482eca8530b24949436385920d8aa13c12d05cd50960ba8508979f037c06e8bcea847143c66d539584c64b4c9ca8364a823116c0d58536a5cf4b9c0cb819502aa496a973c087011a496c973540b8cbe1e0c3c48835112e502aa06c01d02b54ede22993b6a7ff02e495453f18f1e20f29abd357020d4ede3908725276b14dc0f787c4a75f1e943fc53958fee1f5a9c8c64910e14d9625a84b30bb24fc42275309899e49b20d0c1a106c530a63018c278c92203a611c3a727fd306e02392c10059305e1c6941c980b18ec3e24b4f8bde103a56cc6e927290b0e1108757271504f65a7813d15b2305c611811305864fb461342c3827a0824a088c050586306c6144c2395b2305c5a780c3027a4c247bf838d180a08743a682c31852306c4138c26983704f4104940c9763087c9f64ad9827a2d3c56c838d057a301256ccb4f027a4f44613820915b230145d893b697f309e413a863b275d2ec65a7813d27a2309c1048ad9180a4de429f8c230e8a18fc329939118512b6615e813c909321244334823904612ca53dc3ff097d2676375870a93370a2c84c470b84c20de209eca7b26122d3c10280b9027a30a43a4899b180a0e347bf80d10ca61c2c9b98c268e171c2c9bc499b827a0afc614413d94f62d3c05c8205261226744cd867717623014162838d0e864e147bf93b9100e03440eb80db01b2037c3c487a508e24ed4a0e81c518360424613853b0066206c3a58585092a123c10d91c923562b641ed813d26c92ec6159874d14f62d3c05c820526122ec406e879b020a2fe43c192b725a6098497c942183c60ef2a0fc85310c950761da81cb0f4a201a9daca7b040a4ee49bc80df0a7e4ed460d541b81be0412a0cc55b09514ede98493790a761c329dad38f18454e469da93b72721505e9e683d8a82b197c06f92a8a8271a9c36854118a860e349bc540f8d3a1a02a06c7410a8615ec434887b05722ec433086470d01502e25a841b0d054fe63c387a8904b223c34047dd904a0f623c5c66101ba20f441a878b0fba223c9fc54098cc203744318869256e1e1c43d93f9a5a64fe40825407906a12caa02c6c70e79500e22094018cc612ca9ffc6ef06ee4ff6353873ca7f7198c15053f985121a029fbc60327eb19243da53f3900e21ac2be53f186321eb29f7c6f306f14fb63a58826a7d7037433092a8a7d306741c081ca90474d5c082442990ce208c21453e781ba0412385d3090a7614fc38586e918454f96421928926054f8e3188276a7c3084405e93b8a7bf098c1b253db87ba10f29e1c53b0b014d7610a9378a6874d743405309a7b630a41608a7b056e2ec406e8b4f057e301410380b92612309c3a5837d020a1e143cf857f0a9a4d0c9e153dba612309c5a7837d27b629ec15a82bd27a22ec46028c170c8e4f7633093d2a7b72d3c1029309184e1d2c1be93db180a4e1440387890f4a4f7460b80bb255614ec2bf53dda612309c9d8c74b26e715642bf5309969e0df4104930918520afc16082b7180a29ec5d880b90e8a4ef2984c741169e08241be9373182e4c2453d82b5057a0e645d88c050dd619849c29379100e14ec29f883b18464ec40d68c1b0a6e03a49ebc43f09654c265a7874126e6305c104837d27ae14ec29f8c230dd24f6c60280b926114f6e5a782b307262ec45fc93d981721e6a9ebcb4f27ab0df49bd53d38e864ed29e8c74b0ab24d8a984c39927724ec498453cf846e4f363de8816a79701dc2898109279349842be479b81ba098c08292d307674adc3c1418987661e6c0c453c7a4ba0d1a9e2c0e909694f0e29d8559039602ec60b53c18dea14e29bdc20901724d149bd886903ae1e1c08253778cbe4dda9dfc0df096a107c34153bd81ba4ee29ddc04b01994ee61da938102094ede33093b5a70a4ece9b38680a763114c9d7c1ad0a6d4eb61478f4ca757068c3718364a7533d441479126a74f072c9a78104a74b0f7421a53a387ba138a9d0c1a30a554e7e0b4834687fb0ff42da539d84f20dea955d2ab03954e6e9c083b4a73317cc207539783de045a9c8c65f27222ec29cac4530a6d4e4e04992c8a6f708249bd539198364e3e229881aa71b084c06f865f0d02225c3c4883b020e12d403883ed08694e2e2aa8584a713114c342c1ad0dea14da33fc6850e2619fa9c3c2090af54e161039382a6e70df410485430af64de44328c050f3e4dca9c1c74307694e063c48806a6ff) (q (ReplayFast.packedGroup 6 0x224a67ed4bd1bb6377c6ba8ded008633f44494b75874e0eac6e78d751bda34a42d1828316e933f61fb825719f934a61d383a90756095400d82831a51373e1d383a9075636f617482e70b4a007412a4d95a97a365470f841f1a413656a5e8417084a3652134c2691c5e33ce6cc8e9504ae347ca5e8e490832010c6798e5708ea226c40b87bd046e0bd47054d6b814a09f2679cd1d0506373a134c26919e635aa690c2571a0933ce67982571a4133ce6f48cf31a1b095c6864cf39a3a095c6794cfb80860f046e6822d074e1ebc3de889305ea0a0c67d92f71b7937a621f8cfa9b9b52f41d483ab0baa176412a80611a1133ee39883a70e760ea41d58cfb0b4618f412a801b04e9365612b8d0899f70e9c1d5828304ee095c67d4d6b84d235a612b8cf684d352f41344d3da97a34741418dc4904700dc2ec841f08ea511233cc037083e20541ec43f7806e107c3dd88151136120c23a85d9083e01643d987bb0f6a1d6c3bc864907ee01f403d86010416037c33c88229a3b0e9c1d58c298c7602c413e4269874e0eac7198e4d1b3e3a6421285d905063744614889b090611d46a88e5b014e526a017c02f07c609a22dbc0350602224a1e1c5d9078635a2134cdad297a00bc2db85cf0ba20eac1d4859904aa01841d3859b003609f42ce801d05de347402882691d1a390c1d383ab04fa37346ca841f006a3a3c11585d9078634f46f4830111261ecc6b4c75b0f620fdc3148627095611ac72c4d3d8d3637a268ecd2119ee33ce1418cfa84d30e9c1d5827d297a09a46918d211a12347c67b8cfb19fa189c1e185d90836089c34d89ffa722180a134d4bd19e61cdc0fb850904d23472480d3f50c0109a620e87290e6e1b4c1d383ab04fa07dc0f483a9195227fc5e38c5d187a13c469e8d991d0a373c6f5803509be09a40c88d6b0302240269ec41d07860e9c1d5827d0bb2180c43e875b07ee12ac2358d3d1bde3a646e882d30c4e1ec269ec41d0bb2180c44088791a7a36446c38d9b1aea137c26d8479298e35a269ec41d0bb2180c44287bd006a22dc44981850602375268ece491b06377c72680350d360c0468cc6b5290a224a679c7290e6e1b4c6798d191c92109c64d4d19883a326a679c7290e6e1b4c6848d1f0836326a017cdad297a07dc39b8d3d1a321424a69802f251a221c1f580491a1233cc68e8cf0805f534c6d6802f012e532a017cdad29a634640178737297a07dc284872903d21b6c413918ca9a709646d64d199a7a34646d654c98c52113268cc2571a3134f60178dad1a7a5322a66cb19299a3102a68c7590f6608da69ec07103ee1ca40f483a90e6e0eac4138d3d251a0fac0c8801104aa17a436d94cf1cc934f60388d3ca99f13bc8c654cd869e31f2a64c02f1b5a52f40fb83a90e6e0eac28494c90bd2095400883eb0c3e32eaa65d4bd03ee07a40c8843b2519532601787371b5a52f40fb85090e521cdc36d8cba805f36b401783eb04ae34f2a63c5bb0606520aa62c4cb29871d7c40e54c18b7e4fde9fb88929d2f2c9c29e8b2a9a83172418082369a7b0964a5e843a9a672a6c52a850f1545347668e81831a01347668c81e903ee064439487371a6606fc68e84db0da634542788b229a6707a40fb81910e521cdc3698ab8920b159407481e09203047c11683a7075201f43b887770eb21e4c48089050592051a694c2751b712dd613b8db8816f047c17f8b74805f52f41d383a9075600440098015005e013c024804d07ca09542d185a50bd209f41778d29016e37141408d82816f35841d383ab04fa02dc67b828119f502de1e183a707520bbc02c81f70e5207a439b81910da634f405b8d991a66365269ec7290e6e1b4c6f58de91a67109c0c08b0c816f089c17f811f016e224c11b85c91d2d02de3d987bb0eb21e5405b81489a530e9c1d5827d1a9a349c69e8d3319e234a46a0841f05fe0164235889309561ecc3ad83f69a8335346938d3d1a6635046788d291a5e0f0c11682ff023e016404f88930ec21eeaa5fc257087552f61d483ab297717cc0368254a973186436954b78b46006c12a54b58c5e4a929e7c2f1279e49faa59c7bd046d52c60c2807c87e717641f954af80c6103aa56c09f0c52113aa55c3a7075252a609c86ad05dd529e21894a580920faaa51c49b07d552861d383ab292d527e1d383ab27c54cbe9978146a93b0e9c1d28398a93718ec13e549988460f62a4bc0a504e92dd60a38b751125525620f85d907f301641fc5493807e051c5ba8236a923105c2ec92f4a91f010ca2f548d8bce103aa45c6a1024a132aa44c183028d2f865f08acb069e2feaa43c6b5290b21e43dc54838d361ad2a40c157032551fe3308680a8fb1d0c9dcc21127713f86021803f1fc14ff635593fca8f73fcc8cc831720b550060749400a8f3108497a5477806a1724186947580fa51ce40c8236a8e3015c01b807d25860f52a37c1ad0dea14d2a36c7470dad51ae3a886d681d703ac076802ca717086c9c0c74b2715228e9c083b68443088445154698a7a110490e54678ea2209aa32c74528c1506e109941aa8c70f742755461842615f219cc6bd02c60ce238fc7f70e3d517e2e583d8a8b3497401682dd06894a5e0528231252d510676f81811ff54bae104944099bf2cac9758cde826f04dca2c545d8a262ae209bc513026d516e0ba850aa8b3) (ReplayFast.packedGroup 6 0x4fea725ce430af539263a093451c874d64341471f8dc61c7ca144e3fa6ea201271bc12f09b138ce1e792c49a7f0c5c11b4d2d9a7e4ca46964e2f8ad215b470fc62f08cd386e031840a9c2b1bd40d683789c2701b49cc4e0b872a4c0a6fbc74f0db51b763a486dc9bdf309c3004ded83c64e5a6f5c5bb0d6937a610f94669bbf0adc13c4d91813a11ec6c84ddb85023b526ecc593099937562f3840c9ba316ac13d4dcf86ce4bda6e6c8450fc5371639986949b730d9c13d4d6d8dd214c26afc6310cad352615293a09a7318bc2354d2f8c7611b2121c5db00ae090a5eec09d0c4a2f72677c6eb0e0d1ebe2ed94368ecf1d9c3d74bdf8bb2107c3014bdd88fa11325d0c48307ad0c96367945a847710242088063087906e60ee87b48137362c4598d5f1b72026a0d8ce65084239c204dc3251a9234bc04d8bdf1bb1026e2e58043078200bc1d3839b07560e9469c8d6d1c3633bc08f82370f661eec3de8795029207040dc81b117ba3a4c198809b17da2e8411d80e10aae1e3c5fa886f1b871d142bd409b97ba0d7404d8dd09a731a6c2e58cfd808633f2697cd2f1a7136e64598323293935ce2e58d59808608da6a4cd491ab20c5c6f74d5f9b1622cc0178ddb1abe35cc1958df69ae700fc17f811f1c6635ae2e4869b046e0b646a8c7df0f65353e103941c9a930c0417f8d6c8477172c02183c1045208eca6842d3824a1a84266409b805e08a41d383ab074a0b4c1c08ba3047a08ec3d787590c46026c13e4d2f84fe0a34697949f1a9d349e195835497bf09fca508db897bb0e9c1d483a517ba2f7c1c08b3c9a2b147c2664cf18b220b62459cd8b1166172c2e48e32916722cc7128cf11a2a354471288b319e2345469394ab1a92010c6b54d159ac2010c68a8317046e1eec40a8d2324e134560218d15046e1eec40a927f1a4711c40684d158616383a678c8b31ac200bc6ff80ff1c4a010c6b9830b046e1eec3dc877910f234ec6788d15005e010c07f830b046e1eec3bc8d3b0222348a6a6c0150046034a68ad4ab0222366c68a4cf1805e010c07f830b046e1eec3bc8d3b1a9a09746784d6b862e34a269dc05702fe01e267bc3ab074a1a3c16248b3874e0ea467b94270b560c6c4598d3b1c2635ac13f8dc291670ea41d3942705e2010c4598dada966229a6b5c3a7075635aa459c3a9074e509c18d8cf70d2e39f44598e149b3f015c03e4d73874e0ea471280431ae633dca13869705e2224c3dc88790d6a39f26b9cd611c4a010ca558d9f11261ee443c8d731cbe366e34c86b69ae7350c6b994a11b8d35ce02188931ae61eec40a83c1005e176c1d383a9024249fc45684711b360bbc00a8023019a04446874d9b8d2e366a6cfd4ab074e0ea41d582f1062e0c4417382e9004616ac13e8dd11c360a0c74c870309d5366e1e0802f04521ecc3dd883f0f62205426686270c5249fc28e8e991cb611c4a5a4d99892a52d26cac3ab074a04441624d918a3e113a682c2f111250f0e1d583a5058900be6c58dad1a0a00bc6a182811b8d00be6c583c31b5a3414017849b1cee0a0c6e34d09a5f618021e1cdad04ae36547128dad1b1636442df802f08e252f468483d7102e1ef46d68d951b1636441e188929b2b36b412b8d8b006a343a6c8d4d31ce1361e2ec86009b0704840a34d7f830a51da6bac237279a0f5a017cdad04b200ba6b9d4ab1d1135a696183d89aab0c3411b4d3d806e0f64961807a9a3f20341ec4d09882e10946844d05874e0ea41d5811984ee52dc13a402f805e046467dccfb0b7e16f46bf4cfb9c5e172c6cc4119805e36b41e18d8b023238bc02194bd1c9208dc3dd881504ae347c20c83d8823336b40178d8b02320f0c67d83c1008608dc3dd8815115a04641e18d8b008608dc3da864907520eac6e68d0500c209542cc85a30bfe348633b86569a0b010c11b87bb102a52f4684841707b133ee6d6802f1a0a33ec11b4d059b5a52f40178e1f0bb21ed432485ff0f6a19246d694bd005e387c2ec83a9075619dc301841f1a0a018412a8d1d8b32168c32b4d0d864e33dc18f4cfb806a348267bc3a7075233ce09682ee904751fc34e85de8cf3016403e45b7807e05fca3a43c385e2373c1e18d751af20bdc6cf43c385e2208c1e182f51c1d0f0e6e78dee823304641e182f11b9e16dc33c8d99060237aa33cc2f11b9e52f44118d831b3635d434d867890470bc46e78301061a37522dbcd7f0602376a1e1d4bd0786387c7178d7f0bb2095c682841f006a4fda1e1c119297a0f0c34d8cf31046360c7258cf7084a34f42db8e370f7611d440a889a99ef52f47258de919f634343138d1d1b89208e679882307ee366a411ccf30d360fdc33cc25719ee176411683c11046361c68e8d730c4e19e43d643c3823239c4a5e83c31b06377c02194ab1c7e34a634c8cfda90e08da1e1c41719fa0f0c6cd8b75808609a21e1d4ab082e17641e083a707520eac1fb8d910d320f0c12a85a30b4a0bbc011812d04fa35546b980410456189c97f83d88787105c1e083a707520eac028801b003a01841778cf70b5622b413e880d1ae608ac1e143f78086105c134d417046d0466a5e82691ce236545ba82f1023201847198e4d1a46367c74c803707ee08da08ccb7505e233f471983a707520eac12a85a505de04b408c82f11a52355496d8d7902fe35a2694c043282e)))) (q (q (ReplayFast.packedGroup 6 0x24161d18904a80703a4a01537d8ab64df2a69c21127cd4de61099378a85305c4a1454d1871a4e1256cc55315b122be1e088ae915b0f04456480b8e8a202a3e5c74d0f95533e2ec85db219d34162de8d04a9970134247936ea933171ca4c54bd8a5a11b29e7c043279d52de22b80f5097552d62de8d58a84b1b3ca1254b38bc6179439e4d2785ea349aa53c5cf294d528e2e788869d970c2c1878ecaa93b169c2cf8620a93701ac20554898c5617342da54758bd61032a2dc06703fd50a61268346a5730ebc95c85de9dd73baca14941d083e47baa14d4171dd93baea1494171dd550a6a0e91da9b67047c6d94feb9fd60bfc18b91669fd7406c1808feaa83b109420c920ca82f3c1420b8ef4922b4ff417645798a7e15e2489c913122a16d29fdc85b108128a6514850f14754efe32f80df100e20143c4883b10f64efc08353f58cd616d29f8c0dd287e4d1260bc2090e8a305a458c745116112d606f865f09694fa6052827aa65f1c943968704a5b71d1c36952c58dd60b6c1ca837703da0d02933c19f1d1b08240e54e41840e4fa271cc34f1655378634d82d89a2b048468a4dd9907e132a38cc5290e321e326dac1830302340a6d9c03f24ce08da6d8c30b046d369628f8dd91b2135c60118015019533ae2b5856d19d534fe2b5856d1b5e4ca471e44ad8ad615b42564d2d814a044445c4cd3807e34fa622c121291115762ec85db1b4e1574669488b8ad615b46d2455d8aba0c346b847699116192a2aec5db0bb231146d885f71bc235c46b282cb1a5a36cc2c4859104d2157471c876919a64ce444e88a7107e1ef411b8005099a147c2708db484d3010c2108268988b37846b88d650bb617646d985890b22137c669855d008631126f0c5db0bb2369c6d987350bee1c9c36d81f90ad607ac2b4856d0276060c0c989211c82048408f8db1258a36966f093291b4939060fc81eb0276064c2ec85db1b66369c0c187350bee1c9c36d8567165615ac591850d161a15a42c485910ada4b6c2ae83dd299e3a343b484691a5a334c01c932f0d6936c62b5856d1b624ca472053398b12164435a4da78ad615b46fd93291b4d34b62b5856d1a5935c62b5856d1ae14bd60528278a56718c43e348218ef6208272ec03500ae51d2723c4f119b539162e8804d294538e62b4856d091e11a2718c63f093d38ae61383d29c1b106c20b8e2c85970b2c6c74df5830a51c2613cc2725e9372e011815a85970b2c74a8dab8502372a6cec12d02b5346661383d89a0b109444d4b8d89c23602165cb8d059635946fa8d1909c239d47188e451b3a36ac40b87bd1a0a383439387351d361b5470cc30d027937d61478d8e9a33138468c4b8d9aca0b2c2708b8d1a3300ec71c4b8d9b1e0a2c68c8e7509c239146d5880f0c922e34748949128f2176c6694b8d902621e473a84e11c8a13743818e19171a37d268cce7509c2391426e8e2b1b0238d434c8d19061a37e2722c5bf0b7a360271cc03d1b01388e318827a9b573a6472a4d718bb61764675cd7126523612622c42126712e3634c830d0d69131e3ac84c70f610b2e6b28e6f0596395423d8e750e4e1cd43698e6909be159c622851f19d62e341ee8da9998614fc5c44ceb884e106c68b8c131c8131162b3856b0ad2339465f8cdb07ba14345c6c5670ad227fe65787af996614fc5be47698ad615b42ed85d91b564ca471c4573a7e212ca2b8d3c9020d15762b5856d0bb61764256cda926523882223c769113d0b2e7378e750e4e15ac39a856d0da62e347118e351c5a0b2c2568da90aba147c2238e2b0826106c9fb8e210b4a10222aecda903f215ac39a8569146a138c9628ddd069231141958df8888f176c11485bb078a147c71593f7088e1a5c4ff44ad9c6a38b42dd83c519d615ac2b4856d265238842ec841b095a157428f8e2b079e4b149fb8ddd088e1a5c11689fe8abb159c2b5856919b633942878097164d12b62b3856b0aba15a42b684ac859739d4716809d078a33ac39a87270da6159c2b5855d0ad215b46838031084e0b2c6d493291c4210e4256cca1196632bc65484af095a15cc2b885230a4213dc27a92b2859738b42138e350b7615ac2b482290bb6015c301887d11020d5c3ac88790f5e138c1e792c527ee377434b82cb0d692e3639a87270da639bc73a8e47171936ce2b5856d1b664ca47224e478b7a16442ed85d919a6138c01e856b0ad215b41e792c51cbe204c43c86b51c8e4ca46f083011b09391e6d283011ae1334e2b5856d1b6e4ca47274b8d890200f42de83c1016a15ac2b48e471cba397c40687c927ea138c1e792c51be208b43d88447094232fa223c5670ada111c669853f17194fde2b585691c6d4fd62b585690b261a5c6c88e371d15391e01e85bd1cbe204c43c8e4709c54e6609682ec9c8f16f42b58569025e136434b86b09b6b15ac2b685db0bb236d49948e46a72f147c1695391892611a29bac69b0b8e0c0c35b4799841e061e0c3879910ce15f2001c4750c4a21043af88291026113c00183daa4e3018c9664c138ad615b49384c1198262d1429f8c10a4e3018c216840a9d3311dc93f4e958ad215b4749c0b10c7611ba747c01b01953a362b48e8d08822c9a746c56d16393a262b585691c653a161b383989cbf120493f4e5b868a0d1c16f8e59849e16d272bc1f903d613840c94e4d81d2) (ReplayFast.packedGroup 6 0x1d143409535173d584eb0696132c46569c98287d3270633a2b11d6091c720e343e94dc3900e2014435887b1b865886674961f8e861a02b09c3af076e1d0cb09561d812a10f2b0dcc5f04c62f22b0cc53709b1585e193825f063e012c19d95b901a558563929360ac270e345cf561187960f2421c560f87960f2421a560daba608341038ab4ac1704e42744c378e5a069461b837aac132d5c1a78ab89c7338e46244c2d95e60d3c616517ba2f62482b03c4772315547e2f5951eac0b1544382560388823e9a970c19f25c1580602d82449f0b02ec2a08f84abff155c38455fdaabe04daafdc3112035296e106820314b544a67f8912905fe415aaf0c2150af94cf62a195e08e731cec39c95d9267a0952afcc13d15160d4452a55f79d820c348f9921108323c22afad237061a5432a21ca8b288604f2af9c1692bb1569616d95a506ed57c60228098abdf2a2c52a834f150157b60f18584a9b71ccca6d93f4abd7143c5e855e982f234caaf3c12f09c5579600b80250199578e0f28346ab933c04ae49190abc30674746517b93da0d3c4da4c378e761ce4098917a947706a461b4a01940228ec289891ea00b010c01f9004aaff0f2c1e6957f2bbf03c425d55dd81da01baaedd53b1921576603495aaabaf134c28355d59e02482420f9232972f150c29e8b96aba70854104820f15595746a149458ab9f38cc27355cd9e0247ac20c9208ab973c048f58425246557260bf9012ab8f509409b55c58bd61022addc5992b75570e17d913aab2b1cb4392870699bf1ccc2859595079e4fd209bc13719bd557eab4955eab832bfc1018b6cab7f1d0c65a55bd8a1a2e4aabbc5cd2aed56ee2cd8674aaff169cabf55ab8e761cb439c87252b5524d64e989350716261aadcc73b0e7256de05180a103fd56d602680caa4fb1cec39c95972aaa49f2ad9c13506d20b9aad8c067081956be31a8278ab5b02b40ff55aba60e0952670cce10a1a32d2ad4c0972b21569e16d8e0b2b4b07b41a255a3920a3352ad0c3cf0792138aacfc4e3025e056aa85c0110036034a4efc2310466277ca8589b6ab3b153c298559b803610323fdc1ad0ff556660f28344ab2f18d413b47fb8a9e4a8a1b0c209033a54cc3fd8360ab2b1344285423b847610caac9c3ef0afa50b49e2559182ae0652ac7c09102d21f52ac6c5a50b5619d2ac5c351027956260d48278ab0f156c382558589a2141aac1c6530e0956060f68842aaff16b433a557d8096056aabdc22f04660d0aabcc72d0e4a1c24383855b2ae955de2f18620aaeb18ac32b54db87f6556a9fac66f27e946fe8df94db236155ce00c802701a555be123956e830f057c107834d030d55c6396873309a21abaab7c2df068555b6268956b8a0e140c0b9840caad30f3c1e58502aacf08cc1e786ad0b69559630f86daaac70b7c1a2556186064142aafd25f0a11557626892e2aab7134428145878436161aaacc20914b5555e2a985369d1b3a342bb5555815209e2aa9d23323d6105c904555184c6030c975554fa32a461420b917caa9b0d9c13b471f8ac21c7aaa5c2db24e9552688e84252211551e0ba83488e3f0e8438f47a78f4e15eaaa2cfeb213e3f44aa1c30320993a369588e8caa831c9439986d4aa7f0e4c1cb82ecaa7b078c29a418982be0622a9dc34f189554e616d8e0aa6e3030c2a18209070e4dc2a9bc389101554d62a18cc4aa671d042be45758e8215d2a98c54d0a6d54be7629077084a426aa96c17304a951cea398078aa571764a605529808649faa78c05929e2361aa93c12902ed54961b881feaa47144c63a552187c6174aa8fc3fb0ce954761f385d2a2f704d40ff4f69a2f63dd47b284751ed1062628987450311546e0ba8346aa0b007404c5215a2fa3b6420c9184a21f442488784191da53bde20e920c9de304d4a8241d183a23c2c77b84151de107460e891df083a47ea0e8c419084648520e7c367064507360e681d1039d54666748b2d0a1e3382a8bcc7318760d3c5854c37834a30daa8aca81027a0d3452a4189841a0622a89c0a3019554460248098a12741fc79b84772125543e2a98704aa1b425c83b84231d89542e0d6837aaa134b0c040550780ae5382a77c72d0e4a53baa82c36905d93a3e0088e8eaa07427c17b904ca9db012ca7647e58f861f9494254ff882a4212760d4ff2a063b0420a8ec2aa07107421190729017085440555018146034a913c013244d53fe763907b08324222a7ec7250e66185436a54fb80663b02a7cc36d04f5061e09f8186a9ef04b417554f58252056aa79c55b01a1202e3a293f3101553c697d807aa9df155c38254ed82b6008c06554eb82661362a74c157064d539e1238346a9cb091c9cf54e1806e5382a71c42f00c63752a70c07b29bf4b0c44d467b90d221ec33d4f7d9efa11d47bc54dda9ba41d423e8f28a9bb120c23a8f2ca9b711dc7c454d9814a033a913c01b01314806900922708ee3f12a6bc3790352034a6f7c06308190f5e6f783d6a913047c6f052e1841e4b829e5c20b27954ae610892b884d316f41344d6b860235aa05bc03f016d208e330882287ef16f41fb45b7861616da5fcc6f517f14ef610893bca83b178ca445417a83a505a2bcc2090af14fc610993f0a4cf14fc93354d5822250ea6d8c03f1b613a6601e8e988dbb0e9c36e54798bb651e272fc03d1cbd)) (q (ReplayFast.packedGroup 6 0x465269dc0331a7558862e5962098bf1bac62f4a5b8416296aac2c6c72b0954c63749530aaef1a1cabb55638d92558aab7c6c92add556e363955aa78b198c9e25499806e5262b2cc03511255576363955caa371b3ca8d44c7878e131a2b9c5650ae539067209532acaf32c4656853f16f559563818326aca7465c7b5848322f9594614490f6a4f7192c93d83d2ac9f3dac87b828120b559362408f6a9b5336a465f4a299452247a7c4cf271f11592e07480c3052d58f69d6963d1f6a0a0484e563389264dba7a4cf49051e0a2481b4f499e920a0c7944f279e4e0a44143828d1e413c9eb198f2705063d1ab19c28f2c65483690691db083647baa3ac06328e9483620a8421241959267d7921b08ee47aab23d0971f5e0a0488c5645a90a1ae2408c54510b62042b21c4731f4d590614091029aeb172c0218d74ac7f01040218fd0a66f171c02093370d714ea6053849501a5312e9d48c4aac7358e4b1b563da75a447a9adc74126b61a029b3d367076d58ee16d93208cf71d0433d857aac7340cc1448f24a75b58e414193acac733cbc144903a90ff16fc20f805910fd58de8308f75050243f2b19c289052240d2750d6331d414ea69d4903f05123ccab1ac289051e40eab19c289051e3ae2625d1271f820a0485547fb8ff6312ab18d38326cf4d9cb0f54c9813e5322b17c5c92b5558b67c1906b05024412833d06508ee419ab15c21d072e4c02b14c5d12ae9589e2df9248ac43170c2de90aea3ff16fc2e285cb23fd584e84e8475211d58361cb8708abb31a649474e8d84123a32ae9c38d1c7d392e3a08e4aab8345f476c842523295526aa48ed2ab773b9c8e3842523553a8675082831d3d376e7558ddb1d9156ae02b887ea7530a0c9d4555180ae171443fc03510fe08da06ac4b701a9542683f910d04fe46c2a6dd25b032d4ebe44d80372a1141b613f91cc972b010494740ed81da41b45ca4eb1807e3ac296fc5c5046d312e6258b6ca1e73b3c1418ebca0df43cc1419058a0db1cb4392958696b72d6c5b283871899390eb06906c972b1c9439986d7172939063a08e429c7f1d0c71f938483a3443c0e882831d81312e1c38c5296b70e341bf8b5a972b312c5ca4c8b82ae4b7a62fc39506f12e56b0a906f072a0df415a82bd01da1cb439287050a762e542a88c5e98cb1d04a6d4c5fa0da0e541be8c5f18fa2f046458b712aa2315a62fcc8918a62db463d8bbf033e1b8c0618263275d2e56392872d01da1c1429d82b505820af42a887332c26201c3d287ff2c1a4d743fa8b9518ca030c62f4c659c82072c0cf8c6498bf32f462f944f179141be0769594a0db574cae04f879f0e0a3c8364f899f12441c140906eaaff3ed48e48285223d2d861c6837f16c153f600b802501a5536e3239342a7e7098c7265359841a081c5574a31928e14fc518533d8e5a1ccc35743b78e860eda964c509026d15d62ba92c7a6b219fa623cc47069e2ca233ed3f3253115e6131829e81db312c0764189845e097a076d2c70caa4f4415a82c12afe062415e862b0c7e196439980ed2bb2025412e95412c4103b6963865527a20ad4160957f03120af431580ed0bc619d4964861f191e15e4581850f13d6536c64345798c56178c33a85f70c7e1c9432c8c910e8219f444b886b16e215e44f583fd19154b2639287332c4d03b696382b505824b2404a825f0c5617b4ad5867501da01b421b848d09754b26aa092c727a20b040c482bd0c7e1964b1052c785820ad431586572b761734964862b0582195ca7e8189057a1cccb1495a7258e4cf404a862b0cae173499e96178ba210f299ed57916062dc463e8c8f260a315c107933ca58f58a431582c10cae173415a95bb0e4a087c2c2962b258e1c0cb0b56298c560b0432b85cd0ba253f415a8189057a18fc32c9629012a58acb10d5792c4158ae08a8725104d58a612f95ab00da10dc7758c74ac432c0c6488c8f041e568e3a09342aaf32c0ca918c8ea67b030c99e553b842a370e3a2857d25361f4a0c4c18918970244ac84b5f8f4a07123fdc38d06fe2d7a0c4cdc30caa0ad4160957f2c2a0af4315863f0e4a1964399960d03120254aec953b0bee178c30f86752c26201c402887b2af233a45cf8a3f283a1feca6d95188ff71d14435857918961fec67355798e8619f2a9dcdc3031254d604a93da98972cb451f8c4b17b631ac673815f033a0ff4ad14cdf8bb653020c4cdc30caa0ad4160957f2c2a0af4315863f0e4a1964399953519be01c412e86db2c2604dc4028e5910f658843a2957906fa1a040c44cdf85821c9439996270e6618ac15a82c12afe370c32a95d92a6a585439286db026e337c12f4189965a32d4625953b031154d616087250e6654d4b13c6d72aed58963a1867d2c474d9c9c155358e660ad41608dc3057a5854b06863f0e5a1c942ad87090daa0df4b09880710d654d45ec8ce927ba2e72aecce5b2af65624adc4b9596be2e54a278b38ab13031c064925c9cb755ec72d4e59aaf605d4a8d95631cb1337eaec8cdea6074c84ac49302abe73ebc0df901299bf08bc2f695ab0cea01b466f50a78502429aadcc1e503ea045a6e1c2c1056a18ac32b95bb0b9a370c964c21701224b2412f95f3031e56e40a980d29b8718ac160865729fa585415e863f0cb21cccb068dc32c2554d63a2857c9b87201443d8dc32c42) (q (ReplayFast.packedGroup 6 0x37c1e483cd2ea22794ba68559020e1e2444b8e310d015d4606f8213020e1e1c43493450a765682ba7c6c32ad15d361028932ae971d2c98e57478ce65d1aba4d3c113c15d1e1e583cd01f61302ba2c66909715d0ea0d83b31c991c3e07d870eadcf0b6cb7357418b8e5b52a6ec31320a1424e0e78326a01753748494fd7a332427c18291ca9f9342048c1830b20150bee17d831306210bee17d8fd705fa3f2217dc2fb062a4152b9fc6fd0dee1cf283ac5ef0d9e52ba7c7c2090a7e1e9a796cf8f1e5a00f483a4f8f8076010c7c7573d8cd251d280fc62b0c5a1cf27f6d01f1fa60c047f6573b861a0c148e754bd8c5e52f2a92c33b2a495ce639086aeae6f1b14a3654bda97a12442765735827249b2b10c47523152b965729735069e0d3460155d786162dd28ffc6c32bad118e07a8462a0fb47fcb10907f0b7241f2b82c7532e095cd656b834b160133be1a68bb2986b05bc2834be98e9a33ba572cbe915ca0d4461a475b8462018c1e580450eb55cce2de85db07ad5cc62e183d2ae5f11d491a446388c61f125bac5cb16e95cb60b586c30a0d5cae06f850d26d650b4b3d5729a65210d2b93c2090a7e15eab92d64120d15c8e323854326b510a62149532aa8f1a6c17b96da9a0b1b3caa34c27884a309c68256bf87f65afab83d1a72e0e3ddab90c6f306f552c60c28678a283015ca5846378be649d412a452f8c6e14bc2365001816218ec13c4821904219e27f7c5a50b3a18823b2c7650f553fa61808313062e3fa2188cfef05fe0c448a04fefa0020be47f7571f8d8a4e7a9cdc211071a02e49cd538587024e12b8ec34f26cd5c6e3a996c6ae33032cb1e5717892e529a9ebc8071076197c06f93d701be201c402878910f60414b3f80b50c7e1292a02c56b28095c569fe82eeae27030c6a754bd89da52f427457118a021042b0ac36905dd12f6b0a84bcabb7191cb0f478fabb62cb2081c10303a604220afc3a102be1e3ab87c1ed06ed5c3606f947ca6af084406f93570969507e2bd941f0a555c2e37592d4ae1318fc38352c7a58e4d12b83c28921fd56b613a80a92b595c1636286daae07144c2be57018e825024b3d53d9840a4f62b7cd6f91f6d243e4eb89d500592436487890d00595bfe12b951aadfb562c58c569b824a5a6ab7dc1251ad54d2e9a5908eadf347cc2419242adef18bc23656f595ee30c41a68bfcac0f183430a85b4aa4f549c0ff44a99ed6581c8be446f894211bc25456f38b52168431056f185223c92b77c48321395bb691a921b08fa3ebab75c5a30b361882b38c2312ce15ba630d8df6adcf1b141a256e585ba0d02b71c097032944367a4910d20fe0a047cb56e18bb61802b6fc20d04222942b6ec3d3266a37aab6dc5db0656180c43e83570fbe091400582d8adb315ac2b6842b2d995b5e9fb84e2adab3a6499a8d9a9a53172469444cd8d32133294dc48f009a03321dbd67b25360edab69c0dd27f15b461d586710e795b3e3298694ad9b179c20456cb8a9a15faa08c5532821069e0d581a6ad93087c2c0445f8dda16d422f8536ad8f08641de56c5988e3232202c66f080a12faacec7250971069e0d3802ca8af133caad94570a0a1cac36581ed24be16d4232853888b31164ace567d8e9659f2285c5e70a154f060d693c0ad8707bc25d55ed872e0ef2a98c74b0a9a57b4a9846ed8dda1bc42da56c18cd21f1272fc5c71cbd5afe07884bea69b171c9a656bd8bce12fab5dc5e50d8e16d2b5cc6890e79211642288a48c5315942b0809f0c521142b5bc30f1bd55ad63a5857ead671124b50884aad6319a4b57c74f0d295ab64278880a753012c9d456ab814e4eeab51c5650ac25a8a9a6c3d9269a5aa634c85610ac613229fdc5610ac61a6442593fb0991212e2b0855f0a89043e05195b724e6043caf8475b814a00b228bc5610ac61a641ed934d09910fd628b805910961d6c1fa56a7907e212a40ec84f10395a9605080a70f8911262b285610c4a11221f9c5650ac60fcab51c09d08955a863e48858ad3f126c068569d8eaa15fa943c755250d5a6e35082d88fab109c303408381061f52424c625089d13e6a99884909f15a663a8930ca5af19a496b93a0ad2f1534110524f87521b1439e4d2f816234ba7dfc06d2d2d3e8692782549f2b3e547d084171f7d5a5e2f9840cad2b1b2c284543586de50d2b49d3fd05d11aa635486a50e795a46363873d0d52142ab47c5d107d55a36101820514995a2e375837aa7ff08149ff535584220dfc1da4e0981d24d52703ce091c0e07fa33ec7450cf95a262e686208cfb085433e56878d821afc2da56858d8651b2b41c63127d15a063a7932d0d7e1b52b3fc65f0d01228e10888a2acfb155c2bf566f8d861b4a451c8a3020d184e16280fb0ce659bc40d460b8c16184ab3dc74128c1184e309863281031d1c382407f8102000403f446f8c5e11bab3cc4092b8a59de2f7873caceb52cc31056738ea21612b38c22f056159be97b82b0acdb0844b18440b80ce102ab35c21107694efe1088743277e0ed234ec6610d021a74151544d845e16a42d0944cacd3598425c56678cbe58c29cdd39b0211599632f814aacc71024b30c40f00ce1f12b2fd27524b249b2b2ece4d280220ec3ed53b38c12184431952478436519a0a5c74327660ec20a2c14b000a051290bd247083e485ab2dd17d0842) (ReplayFast.packedGroup 6 0x41ee98c853b03923d440ab831b20f65d3c1e583cf064a0f3486890a1215244ec7aa9741225d4346ba783cb079e0c941e4912b21530e5c8bd507b879241ec20a9146a0f740ac1e583c92286412c7ad85cb08ee4f3a815c3c907960f348a2841522a13d46015801902b65d444c641c986fa16c40158019079a0f3c7a8831b1b3a24a417582ed278226440e4850d027a2654362946a839340ac0cf85630276261cb078093119a081483d81c90f3a1c643c684f31f3d40ae1ce83a3057625427cfc3cb079e02e47cf471990a2158c27884f70e313d468158f5107964284278904b22b2010caec50a1879e2dd4827502b9ea20f2c1e683cf082a454482591551eb645642e596d49ea30f241e583cf229213c48a14d598172353a6a8cd51051609fc7a84d519e660a1481f4cfd893a034a4fcc945273623b23f0c28f20d507763f081dd07920f3c82f917f233646942e586a119f91f860ee82c72216417c0eed0a103ba0bd485641dd83ba08d44fc8d5104ae1f826a8c9f903ba08d41e5825d1aa21ecc43e8d73211252448544d5187960f3c1ab87df293a5a6c90949f9846a0cac12b90d104ba438a3f0c3cf205643842e5969b1aa235620eec2350792077419589f883bb0f241e791f50796477411a969b0fc20774a4e89f8a1971b141a150a1adb60bdc11a83c907960f3c85091dd23ea47e412d90cb248b0cacb87969aa1435b6c17b869b046a171c85086b5113a229c3ef87bd2d360cac6ac902b04b642a2850c23507960f3c90990a1248a010c12d823721c21ecc195835729395b6e17b96db046a095c868c3c9079640ac86583f721a15b6e2fb85bb05ee1a6c1e483cb2aa65b6ab87c7e103ba527274cc7c9101a3a62929c15709d147f650483ef140d479612e8234a35f28f4b9b89aca2db003c4178450a2d30ef48bd507b81be41ec4c5974712a1456e1e483cd2c91442ebaf9134a0f7037407488cd264a262a76dc3cd079e45b48b4851f22b5280e1e483cb086527e612b90ca916f0aec13c423587920f2cae6823505e222dc5ba909693c31e24a6949bb85b60d0c1a0872b2e1d22de1e4823522fe0f3c1e491f5079a4794b0780270b5a22dc15d80cd12c20afc15e827913fa236c885826313f226ec28f839125b246bc4fd828527e122de1e4907b2c1e22dc1a789a32e6e280a45bc3c91dde0f2c8ee805928ee47f211ad60f07920f2c4c389e123ba3bbc83d80351db608d48bf975b06a222dc8fc83c904b25d248bf4edb8792261c2d8802b05d6452c18091fc93c3583c4c385b100565d5c4f089a305d6414482f834b06560aec929902a93c3583c1e5975721123b6cba9898720be5d6c1a8974904b22784854575bac1e0aec06682bf057a5d6c46d5757ac1e261cbab9755aeaa4582bafc30123495d7636296e8aeaf583cbab89872eba0adc15f82c112c2033446d83892ec25d7c331890913e95d8615f80cd0582236c10883af2e92096419e8df714055d7e06e80cd100e1ffc3c492b705420a04a69575dac1e5d5c4c389fd2eba5d1c15d82b5048e27d41c488db2e925c3432f828f02955d76b0789fd1db65d5c4c385cb12c21984bad88db057a563c066890b071208341a883af0ffe4adc69e805700a60a8abadd60f12c227f407f82c5252a242c10597012eb34b2c4fd57578b6200ac1759161130e5d5618082f523493b6e7638edb2c1e261c1868f0caea700dc0218ec6ae930d441a5890b13465c7c5015745861a2dd277eceef1dfa11d478556118cc2197c4b2c9652e8e281ab01d74712f5277629d853d13ba28d2a6fd4df00f9580639587210dad52762f09600a71b1b544f2c72b0e0d27862de88b693b70a14726495d8196128a499c66118c90336b3e89e5019a00ac0108027079200641e6932513b6257448789e1126608249c649e1804200640158027019a4c944ae890f287e2784b3e89e50a7e24ca9c6d38d1c6150fe2a989dca64b0f2c1e695de92bb25744f08fe98aa227724aed67d13b6279415d895d0a7a1104a018837106a214c4318933137322543889726819b0aec1628021003200ac01380cd121e235e3298fe8819b50fc06689e511ae084c15d895d079a0f3c05e93e72e861e0c13188351372500cba440cd8aae11c44ee89e112124c944ed80cd13c951a61098104a87f24244ed5325879a2424a3489da9a43084ca1f857a93d319849ad49d784264d6a484c3cb079a5d1215dc9090572242415d89d713c227742a98d2093af275c499932513ca14fc104974713b624249c68d2105770aec4f44d2193ae167c2d68d20a71b18fc32989e90cbe4d6a9c5c095086d4c965d8890893af009c1e48019079a3fa44eb80d3254d3fa61e483cd1c63156c24f43119fd20c42495c94d0b6200ac47d892b2e3654fc99249f9879a0f3c4dd93c113f129069a7926693db28f43a08a4092130acc48449dd879a0f3c6b649d38cbe568a484c2b7121103364eb88d7004e00641e69531126603344f080bb2c052426b3e890913ae235cba389db13d20f244f2874113a6191c9c649d393da235c4e9972b2e9e2772484c9e92e8e276c46b83c907960f3c718807127162794b0889d300ee5cac775890913ba5cb4a4e561180e227b430f9610aea30f2c1e7974d82d614129c5c0712c1e274c03b938b121138c64f48e310e824ec44f24e3191ae27a4ba389db0cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x71a1f8c7430d050efe32f866114365d1c4b9415f8ab6057a1d0c2090369057e2ab80e309de14ec1e483cf141e143450989f10aa212bc2748a0b041204ec0cf86d90bee186450896111c92237c9928a0702be0df43a087a68407037c06e8964838f0f241e583cf0406071c1d0847d077e3e4a101c3cb079e080c22784771f7213c47d143bf89e23e321d0c3c907960f341e783f0838f120c23a81c684070f241e583cf23ee13c48ef41c787960f341e78f9b09e23ea2073c3c90796187421940e3838e038c07341b58cbe19ea073d74f0ab6284a071c3cb038e55a41e7850503ca1c8c41381b5038e13cc1e595690e660f341e7850503ea13040f6872b0a7226d41d0815d2ea25d3c29d83bf079224841018a3d146a28842208f2d01c62154428883910c650042bd897b0e8a0aea071c19f045a22542938717024a522c2b9884701c6039c00744f3ae9e253225dc79f10021f4a0e3c1b5038e0df429d80270b5a0f241e683cf0e06155c2a8855b09d224fc5128a23141204ec104819f20161e9c3a282bb019a0e5c1c9898d04fa0c0417a970683930a3c83341c7927e14ec1e583cd039203342ab85510ab628945118a0902be1d1450a81c70e32239c1c580f1131a03b426041c9875a155c2d38a24836b1ff40da81c9127d12c63a983bc839306d40e484af8ab624e20e4c1c9036a155c1ea83c9079e2514287894d11f65c6c06684e902ae0e24494444f87960f341e7922509e248121eac4b10f5611dc25d41c78aa2288c0cf853b017622d409d9318836b155c3fe81c7036a154451141b5838e072427981b50f56009c2d683cf07aa13c4798838d04fe0aec13c8f4e87ab009c2d683cb1e5609fc1c688b71e9506d629581b505160f521f8d1e309e247621eac3cb079a0f3c84184f1212106d628681b509e20f241e583d5051641ca1eac09d079600f423b83d5101a204c3e48879089e162c2c986b1051642320dac3cb079e06d41459086836b06f40da850d041213dc1e483cf07e20a2c83c43f1813a158c1df83cf007a11dc1ea880d10261f2443c844f0896162c2c9859507e212bc35887591d0e1d92295c50d07960f3c258809d097600f423b83d5101a204c3e48879089e162c2c991c109e21ac48dc44bb87920f2c1e784ba89e7154451744bba35a13c48d441c78ffa072429d83cb079a067c29581c7147a289450d974712e60e8c41b971b019a081c1c6890914721d0c1da84f301ae12ea41bc9170a2220f44fd41c78a561ff40e4853b121a071c50a838d0e330f2c1e693792bbe239a0e3c1c90ffa067c295890d0a76143c28681c70e3220dc48889f512da238c049c0932c1d25b63a28d58906f5d1c992937911911c661e483cf071613a441b974711fe055c4a841c78a1e0f241e781c70e320e2c2748837122603c446081571199244e1e583cd097520de488815713151c66286850f0a760f241e583cd0e32035c25d891113ea20dc47147ab87960f3c7bd84f11f011c663a2839d0412067c1da84f38ac20f2c1e788070ffe078438c84f3236d071e06e839d0412067c2b0853b07920f3c2ad84e90276244c3d5878d0f3e218c0e39345017628444848a06922713cc27b8f9e921b0f2c1e680cd0b4e143c286890d1242288410c959d07792436b8d883d1215169e06685b10b3e16b42d38a2b2e36244c289883d13ed214e05d93f0907b0f241e5861f086514ae2ad852a906f024c21a452b833e1ff40e4853b02be28f45128a0f0a560aec06689732e36245c10188368a5711041c684b187960f341e791b309e246f20afc19f07920f3c104815f107a12c4509971b09d2033409d81570e8a26241c587a6896308240cf84b1019a14acb8d8837145512c62208209033e1d142bd886310a2214c41a84b090a71d1410483c9079e13a409d81570f4e0e2c7a8452b85760334b8d897a896314ac293871709e212c241ec5b1005600842cf80270b5a169c00c8913121a110441b88ff05761d142bd941f10c61c5c41a8851096213c4293483788820e8ca01866301d220dc2b9885309e6149a0afc209033e15841e483cf0a1e28ac50484e9027626e415d896d280603a4b9b883d02be26a24dcc209033e1d141c687a68ffb072429d83cb079a0f3c19295690a0a5d3cba886bb0e461cac399815d03da07940fa8539098245a44da83370fd228d4510894d0ab6155c5098a3d08821ff24dac3cb079e5d3c19289b48ffb21ac3fe89b883930f241e781c905e23d64ba88dd909d13d9e36286d69eb7418c87f82811eed3d660e482f10b6200ac7ac82eb1eb65cdc5154f5b8b620bc401582ed06ce0f3c7ad8f6709e23eec852828122453d9e1e58fa5211a0a048894f5b87963d6c7b4830d1ece0a0487a4f69879640e479582890e06422a7adc3cf09e23d6c18690949eb70f3c82e8f6d050243e27acc1c907960f3c7b48f5920560c347ad502b87960f3c8b584f122b13da60e483c9079a1c0c2ad8a091ed2402c186915d1ec211dc8a74f5ba25a13c48994f5987960f3c82784f120953766015801902b5072629d83c9079a4c640e48f51063641ec6ec915d1ec2453c23b855b1411376698c853b03923d4483d85ad0b4e055c2cf85b112260c6c1e48dd920923d641478703229937661e58dd92056144c20a8a251eb6155423b8a089bb3171c85086990d6a4a3c44e80051bb1) (ReplayFast.packedGroup 6 0x104c01080190956197c27988972cfe1a0c31f85f710721e9c038809926ae47f42b8c5592d3113ce06f84170422038c3c48595020d12ce20b82110e86038c25994651b8621a4437887b101213cc2b8863f28fe59fc1cec39d2e8e0e3449e457181fe149601383c900320f344ae44f381c6105ca3288690f0e08446e180ff0cee167c01385ad079200641e680cf0cae4a9cb0882032b460a4408244b3882e03fc3a1880100e227e213ec27d095f039c38c84af248e2302257cde90e3109f613e88ed01ce12cc48b427d882e038c10a8dc304fa0e241c688c5056a038c20b87432bc221bc40482151b860df438c8747095e1bac1ce86612e12568a257c417042a0fbc073871901c60f3c483895913025cb407689c512221eac4e0441787de13cc38c80e30b6200ac1e483cb095e08d40ee825704ba5c7c175914b22de105c8ab44f38eca039c48e80cd057a230415d88ff12f6241c9ec88fa87df0fbc27983ef01ce242c259c0e3012208d21f7c0e712ca242c1f780e311b60aec0668961057e27f4423975887df038c11a80710e320fbc92389fa87df236c10880e30e8a15f41f7886913ea1e1cba3885712c1039e0738800873b5344492427d86fe370a073c39d01ce009c2d68111056a0b0413e859f0b5a0f241e6963d0cae156c250439d89660974501839c8967583c1ce43ef81be15c21c5cea11bb50c963f687b4853b1cb438440e7853a25ec1a78969079e0f349e089ab064a0e2c1d683ef01ce0b121f7c325073b00840bc80e30cf50e2eba389a507160adc4d8438b91a21c6407187430cbe0e2c4d6946110d221ec34185f70db10e2e468865f0e861584106839d0e325d3c4d481610b4e4d5c08383ef0f06268c41a878d0d4212cc35d852510e90c964bd834f053a0ad44aa8325058226c2192d325134a083438c80e3064a37a44d643258e86198c9a1953310c621bc95b88091c9a0a1c9c1429d92f60d4414e89dd119a4c9446682b513160f2c1e78325131a2334106871901c625441c589950e8a1eac4c3861f10150e2e46687190d8a1a844c383cb079e0c944c6898b07de0f349e0899127a226242209202853b1c644b4897b06a208340bc829d0716273c25580ff0e321b141e583cf064a038c0108019131a0adc4cc88d70e8620f444b86830bee244c0388099020e1a843c3899510d25182489c24704bd20f638c80e310d620ecb3d936b132a1a844c3438b853a25a44bd835113ba0e2a350c7512ac90e2e38c895107161d0cbae899887171c641ce820d079e0f349e083cb064a1a84331898d02c20e2c4c8883d033e24a241ec663041a0e743c687a90ffe1f64b3582a106fa26721c5c19b03da1ea44da87d904720a8a14ec96912f60d444dc83cd079627744a8898b2d8620f41e583cd0e32244c0fa89b504720a743ff92b707160a8a41ec74310790a7648981e70e32038cb35829d0fb621ac48489992cf6519c4ca429d86fa267414e49dd8e321b14ad349b98e325d1c4ee496992f60d441a7871912d25d1c4dc80df134a27764e7898a937325ec1a7835112d226e415a88d0937325ec1a7835112d21c644dc89cf85b6091c86549b992f60d3c1a88969056a23324b4c3cd0e320f2c4dc86c512d2569c4a888cd01d2577c4c5496981ae1c6401385ad07960f3406e80df12a225a4b7382db03da1304396939c93730f2c1e6895501ba03a446895df134926d6362834692f71c6406687530576009c2d686eb07260ef40f1827906f125ce01b94de929b0e4c16249218e561c22486c19f0a820e34b8948f9a4023eac8f3847d1f31235e4cc865f1315202e1e483cb27151c6638c80cd10164b2c51e480b8ade202c4f688d7137223e44868a210e320aec4bd89b51242082c7f48a3501c62774a01942d0aed24362b7880b121227b2405c9b911f2038ca3088690f0e1c6415d897b136a24844dc88f904164f9c05c894c8e3325cc38c890d14791c664dc89cf0e32202a4e7c9b911f2037c4868a3d10170e741d689b512423fa451a80e307960f3c3a2880b22f60c9451592e1129926e65d88a3d136a248410780e3057a03343a295e112e64c4a46bc8d7142526d67f48a3501c65d2c51e89b5057603344bd82190f9604f449a894d139e08240cf853f071e1b8c13192770aed26d6071974b147a1d14af0886f101208541da8973871a25324b6c55b09d525961e583c90866038c8f2493f843224d61c9930092230f2c1e681c6921b0f241e7855709c5237e06f80dd127a5d1c49248b785e200ac00c815b2631215628f8548908f084cb80483d9212266241cc3c9079a4a9a41bc213268d200607182348ffb095412f47ab8cc6564a3d3c3c907963baa3b2c2bf01991c6647c8a2101ba580a350c5630ac2288a33dc019013208d230cc25d0865169e071859580e208d22b9c37306ea078c39083bc8a57038c11a802729aa312a293d53f2601038e07195a089e70f241e5844f812a10d2071c0e30ab655ca1eac51909e2049435096a709950e2e32c84b8838f03c4260415f8c3e1b62071c557089e28f41e783c909d2113c071815f038e155c38186fd07aa251441b81572d8e0e2a257c3c9079e494a1c5c0cd07162652227c0e302be071c1e483cf0a1e1434227890b0e061bf427483d52d8e055c49a444f82be038c0e3859f0b5a11c432b83c9079610cc071815f0d1e)) (q (ReplayFast.packedGroup 6 0x28723d3c74504260ec43d3935d0fa61fa44df8093142e14fc49d47e9900a21ec403883b0f1214ec32f970d277e599c9eb9279096a1a0c242807107da17dc21d89ee8f4f0ec41be8373137e08c43d39415050e0a3481d47a784620a14145903a8ecb0cdc13383b114320adc51b82b3056a278c475876506fa0dfc1b989c88ecb084432f82312e1a58d4b184719a4764264141911a8deb5a2c1cc46a18e925b3a33dc0df11450e0646a88d30702230a2d8c65f26cd16b65188a368b4f0df41b984bb12620e1c4db44bb86fe0e34496433784ce0cdc117823109761c9415881e72701167e4f3837f139512ee9b9833686e708cc118837306ea07bc3969670896707d415844af8422599a19bc267056a099caf282b7066d0ec607d86732ce1099e13384b329f9099e2598267066f16bc2d086570b3d099e2598963095e0cdc4ad826712e24d742a1892284cf12cc4b182c1118e02f425d83b1117a08cc112822f04621d542d387031e5e3d347ae8f3f1f6e161434785c90d360c040f18fb30d6e5a2c2ed889d12ae099c3d845a78b3e12ee25982c12bc912ce2d8833712b6248c4ba94d1100a21ec25985a712be12ec1d882310b5a231c9e889712c7a4eb428686ff0cfe25e44b585f72cdd16b607f82c489670cdc259897127a216c416244b3896612bc19b8dc312b5169e25984af066e256c2d393b11b8625c22d3c5a7276225c22d3c5a711fa143c2d645a78b620cdc4ad892312ea5344402887b0976167c31f85a712ce4e4c16245b1897608c4329963c8b5b25acb4289788b4f197cb0f459f846258f225dc017004a032c257833712b64f444b884bb002e009406593d112e2248c05a84b3076212bc19b823324ce25bc0498957073206742cac1c509e704ec19144b3866e256c10389228763009400b84b309e6032ca7e8cfd076225bc374886112f115ce05c8f7e876308cc2d793d112e24c0c19b895b124614fc1d8452b8582195a279c4af04625c9427945258cbe0854b1844f3895e3dfa262d6411efd12ce2579069095e12cc14191c8896708c488184af866e256c1bf838912ae0efc4a744178c3e097a1f7c54326b90cde257895307de08cc012822f002e0af446383371246032c1e5c0b91e7a3d8c1958f56866f12bc4a9833711fa0f2c1a68397129d0f2e15e84af12a60f2c4ab8233072e253c1648417208912be119822f219625e219bc233045e0cdc98f8952866f0cdc3e5894e866f0f2c4ab82c9066e08cc15e9055082f0cdc11980250462005c87780cb05023d8219bc33707df0f2c4ab838712450cde19b892287b308cc7f383011f950cde4bc823307de253c19b83172a850cde1f783cb12ae00a400b83d9259625c410483ef129e0f2c4ab819d046608bc118971f28da254c36c86bb0d860b244b58163082e439c19b90450fd20a045af441784660c34828861f0a1a257a1ecc8fd02b60f621f7c233072e0c7a1ecc233045e432c1918953129e0d34164813f1fcd0f3e119815706450f2e1198231072615ca049c1ad01250f26119831e877f08cc118839526410ec64ab892307024f449ae897086ef19b415842d78e561c8c1c8942106ed0aee122859105ad09f600c872b0c164b6a0eed5cd029707740a584151de908d634792a683bb3bb40a5c41d0846476a071cf7f238a06fc7ff40cd8412081c1028a88812708cc11886f506f500ae103820511a900862e383d88033038c11a802100320f241e5825d04f9009e82f91a3050643ea010c0190e32038c2d8802b116e0084066971b03ba54fc89a4021804e21bc404802100321d0c1c483b0804f167c2d680210cee009c32b943f02960f3c38c88b70ae228bc17880e30b6200ac0ee80931db60bac19491ae8127009c0a5838f01c61c0c8e14027916e1c64923814b079e0e3c45b802101c6009c2d683c907960efc11a852b00e209e415d87431c7e27e42fb80932aa627ea1e7c02101c60824a99414b916e008400c871901c60f3c4929747057624f4a9b83890cbe25140a596990ab2191c49c43cf8042006401385ad0536198413c83cf019a0e240a5863f0a550f3e01385ad053609e445b817900321c642d8802b2e3624ac1c9953f125e0f3613182c921cd0e7610993ea8043008400c871901c616c401583c9079a0f3cba783ef05de0bac9e082f1073a466c82f917f0c36172c0218237144e28cc3dc84c510f21ad48d243ef81c6077400c9134873b038c00c83c907960bc413ed05f22fe461c1fb91a084071d3ca5c40e7a1e63b7a010d7370e31006600c84af003209f438c841707de039c07183cf0042230447888ed2e5a242410a874511ce238c3d582b71191008613e80e700420b0448e402185821c641e7972d264a09f420b83ef01c628e450f82b5144e08543a287ab12ed00660718027003203fc010823500e20e74067915b04050e7607f80e3046a01c4010827d073a105c51c8745273625221cec6530a49080e20b821101c6283c101934728c9008607f827d07de104c38c80e30042009c1e48019079608d404c80cb2d3215641ce80b904ba3e521cec0e30e320f241e589491272186c05e8f9484fb105c071802700321d0c13e80ff042212cc06584f3073a201c3c4823500e2041c9cd88de873b03fc01380190196105c3a180e30b5a59ac1ce829b04f23542279c7192e9e0fbc07f84170e86) (q (ReplayFast.packedGroup 6 0x4f9a4cac10901ba26341c0837d057e267c49d899513b1267e1c0837d0212098cba18e4d01724adc9bf893093330afc4c649958e8a261a4c8d34f27cd243e487898d91de251c1028a1d0702042414d80b927ce1e0c95b8e4d04c625344e5490f804a08c400b80cb2c7a009400b80cb0eaa0e0408482330052007c2d782310c7e1be4329870308d6161411095310402078c1bd898d140a237449b890f137a03a405c8296931b04244c688c311c2234cb2588d4931b0e041be8109046202f47a68263137e26dc4bd89c6931701aca2d49898e824e1a436c3dd0dd21d1c473886d09c64df432784d50b69261e05c93b8835b06b49f249818e9a58324bdc0df042202f49f08441020a1c4ca03878292f3197c323963092ef41c4181904692eb131c68f497181f200b24b7c27d10c125ae1c6935c92d3156c38643fda76e0ff24b3c4cf28721544ac04965833e0824a0f49638a06509436382ea8a57029c026848f019e1744317852a828f000400581468fcb0824b9146078a9616140f294388c0b1f94a4e45898c0e162430245eb8bd659da4b0c2590561006600c960688bf006422f46ed80321bb24afc01928ad257600c96ba834f00640d3495b80324eca305c0190c15256600c968092af0064b43495580324f1a4a9c01929b5254600c9588929f006472d4949803239624a2c019147524f600c95d0927300649fa492f80325072075c01901d524ae00c945892530064a1e492580324a5a491c01925e50ff600c83fc923b006460d491780324b9a489c0192659199600c866492230064925490b80324b3a319c0190c65242600c925c920f006492d48ff8032497a016c019005916d600c85b491fb124470f48fb8a7e305a478c2312c710fc633083f085f70df417d48ed841e5c0a31bc06d0c6d239e3749604876f08541db48e38b7e355231ac2a90c691ce635f873891bf1d449b948db8e8a578246bc5ef2e21234609a9614919b1ba4aab48c98b7e36c2041c1670105231e3a995ec91830854b6f48bd814e4a6a451c16d2dc920d624e80d090030e54b1d47ab814a50d2231c66b08c51e9e00c829b02124c9a31ac63524f91e3628687aa8e731694ab644bb8bda1ce21e5c10904c625fa0d1c1a3272903c607887c4879302f432392a8873b1d041ce4267812e099a1d8c80113650e061e4823304624c841c0892d0212098c4514381879608cc118932102120a6c01280170f1a0ec41c088d301963e2413182c51e8e194c41a43b187624f44a7e878d046608c499085a10b5e1e9c4db84bb0a563e223d3c2311e4e04242d085af04c60e1c29591068f1b0eb415e83cb046608c49908109004a005c3d388d287970ec496c88bd01fe0ec411982312642009400b88c70796032c3c68f890ca626f42ab8f848f1b232446043cb918222f407f8025002e1e3406588d1046608c4990822f0796267a464c0ff004a005c06588d08f1b230445e820501fe0ec4119823126420424012822f002e341406588c9119a1e342b18dc104c6270a466c8cd11a3081408480dd046202e47938296919b1d2c11982312642271c4e1854d02c24c3448148c98e9608cc1189321033a5b2c4e3478d821203741d18233045e1e340f087ff0fb659ac38982a12196098c4e648c7821203fc41c48c181fe2302462c9eb0fd22682460c23304624c844db8109004a005c3d3c0cb04c61e9a45ec387046608c499088bd097626da45ed2d9076122de4db819d1261225629f889487630ec40848025002e098c1e488bd05020a0c45b80cb1efd22de160823304624c844968109046608c499089cb0cc222da45ec3c920d122de15e93d3136d0f26119823126420f2242bc10910730a6c16243b1846608c499083b11392215c41c89b690af08cc11893210212009400b82bd0196234c793883d057e272a1d8c3b104620e1c88143b190ae08cc118932111460dfc1d8962b1261228e1189035046643a487882f5063e249a42bc23304624c840848025002e032c79388390f4e250c461883d128e215c1e4c3c90761215e1188f891e8e194c05e8936907b19843a0940f25a51e9e1198231070e43a47a380b911aa1e9c46782c90792232a41cc23304624c8425d9102906b030c46e480b933e1fa44e64801869e247a3f6c75526e51fa6119822f21951e9e119822f06860d04391876583ca0ef22d6c233045e4c7a2d3c92d0172234a2cfc21926010ec61d88383071e24b21d8c97f070e249a1b9c7410cbe4d4ca0d433787ba129a133c22f082d04263b2826702120ad415988d5056e23bc19b88d301260dcc474837d26ba14fc46143378762238432f8215004a08c400b837f0b3e58c2084c10901fe1d9413383b1004a08c400b82b70566279c4ec83370b3f032c9d6433781be197c3a082130d0250549a18897017a1e2441d89d5020e12d4038841d07da4e944e841098eca099c19b859f0b4e084c3a283b126ba1f4c6e187e9100a21ec403878904621e9c06b96710cb258c43418647275a17dc50280b5021201c42d647a784261d149ae87d31b861fa4402887b100e1e24118947d020e4f8405a8071140a4eb433f85f70b5b109c9ed89f28b4f099c1d685a68b3f0d6c1d687ed056e167c06f8745277202e44a343378eca099c3d3833706fa0dcc15b89ca866f099c3b287a726ba0adc19b89cb012616b23f6c3b1056e) (ReplayFast.packedGroup 6 0x499c6ac93c31325048e08480dd00b60e041be8025002e0e5c1df80cb0662048c4968263096a59ac3ff92b70fea0a84a27871712824f7c0cd8ad927c224da25ac743128e0d244a5417b84c603743ed88070969048e1c08397077e009400b80cb066213dc091852102f6201a290c38106fa1f4c1d789c9139a202c923834f120505ee05c89e10211048e05c802b07020e5c1df8025002e032c19884f7021203741be83a3046608c4131819d052e3c847a18d31065e17143d2878903c20714080812302f6524a198c4f7021203741d18233045e08c445b8931136e02e4131832f1a623d0c79d81e1066205741a089a089ef08441028930896b0a84389935487670cb419890b6865f0424131838106fa1f6c3fc826785421c5c9ef41cb83c20cbc873402b84ce08cc117802b057e072c1a484f7123e4c7c4d943498c361b620e5c34d06a22312015c26705e2016c1c0837d046600942d78231057e0e6404986eb0e925a2c0cd81ef07661c1429d83491186235401583af100e1e940e580c30ab623721a4c0250462005c06584b506920bc41c08267057e0e6437587490b5e009402d8093046208ccb4581ef07661c1405e855b126d12d605c80250462005c065834986923d6a1d9c6690ca6027a19acf251eee0c047aa426790ae0e041338025002e032c1c983b3066a169c1a4c3491e490ece1188f5a866b0cd4131810886cb1ba4a874267846600941178231002e099c19490cb06860d0451f872b03da0dec1b2880a84cf0e0425a834d06a2268413383931015099e25a834d135e05e41788109046608c41318267076653b417b830f1fb912d60848233046212d429089af0592098c1d9830d2061148625a8025002e0d9606582668527097436c426784ce0e041be810904c60d9496983b30c7e1f5c186829289ef0d2c4f544f58d861b5a25ac10905360b1413383810b4200942d7801701960d9431f8657072627344e589030b4e24b42b8820513921d049f54365846608c41b2830d05ee3c8c1ecd0310512414a1b2c3b306ca0a041e6c28921650d961198f6105ea0d9479c43b3846608c487782f520850d96012801701950d2619a8233004a005c140830101963d5219ac2330462439c819830121fd099e47a87e9119e0cd404988d30692099c46c96010db2097496e81950aa2007c2d48535099e137c20781dc86930b240848233046222fc1a68348866b1fa446788ef0db2097419a83b32c020d921d9c8c305e200a400b88bf02b604fc1ec8ffc86cb0424119823125ba0dec1e688d28693098c873433591d21fa446781090cc20e041be823304620d341a588bf11aa0eecb0092dd0dae0dec35d88d32e961c7c3a088ea86671d0434141b78ea21f140f38826813f11b43e2405b87020df408483b30cc20d9436f80dd013e016cb36947d0fa61ffc95b828925a5027e10987410f15016e1d986df0b1e4ddc25a805b06ca1b7c10983b30e82157c0848231108e50242bd85210a46027c05a93ad07da042433083a3046608bc4118681104a225c35d84f5120a057419a83490a12269a04fc213021203743a0855f0cc20e8ca0d93f90f06502c27b92b710ea0a8c19a860480b71b7c1d9858f26ee0d9410981090e8206dc3ed889725a651fc02d809f295a20aca04885d0a9215ea04fc47908fa4fc202dc10901ba19843ed82a3096a016c9699377013e1d0444b947f078a0cca313c54310a50cce08486610e82225c34185b90c4e1f6c151855f074608cc0128225002e1f94144828301964d94791869f066621da2c7c381021227641c9893b27b226fa0dbc213021203743c48105036e02e449d41b7842603743c48105020e1d04435857b2cf6157c1d19377096a027423d841d0b1e13dc0f081b70a9221643e48849295a20f22c7c0dd0cc21c4444792b725a60a8ca56858f25091c46330947f0d0621242c794948dbf0ecc1b287410702042447086df11aa0e4c46188d3041206741318e4d0fb621ac41d89052a665c9c9e2815d09ee23a41f688e5099e141236fc8e106ca04241d9838106fa1f4c3ff92b71c9a1b7c13188d286cb04243c283b306ca0e041be87110726250c49681a32d2e2502388c1090e220eca3c2c36511851c4633b883886cb0ecc388878511c223ac469819d02120e041be82631c9a1f5c95b87f70ffe0d949c286e311aa5a5c474478587661c444878025002e032c102810901ba02e408287830f0a4adc3e892d3129a098c4db494d8cee0e042d085af072e0f2c4a684710cae0e041be82330462191c9af8f5f05ea58da4a6c10904c627249d889bc921f042406e838106fa1d0c4c3471187661b7e33b838102120a6c4a643b382121b7c06e83b3131a243c1c0837d004a08c400b899912f61c44498874527c224dc32997188e23084c1c0837d02121c4405c93e70f0e20143e989b70dd6277a4bdc10901ba0e041be8a191392250c4f180b9012608144c393e7145a1cfc3c2819f12f61e7c50686eb0396194c4cac53b0e091c46109838106fa042405c8a4127cd1b7e1d9890f0702230c47588d3012623a429f839307020df49ae88d487670ecc487838106fa042446188e111d608240ce82632cba393421f87db0fae21ac41d89050fee4f149ef87110dbe1b8c2bd857d11d214ec27b8531099e23921d9c90f0212265450c894304c6081405c8e4d0766)))) (q (q (ReplayFast.packedGroup 6 0x15ac0f581f30e6a1b6c198c1371c0d02de2ca8e751b1e16fc11684710a760f6c405878b02760c2c05b84eb0a460cc23c5c80b07b6363c29d856b0ad2359441c830d05ea1e2c6f848398b2a1cd439386d50ace15a409e815715722c9c29f8b2a90170f6c2ca8e751b1e16fc11684711bf238440219529102e1ef44058d411bad209618d80e0895b3a246eb43db9c0616541ed8d651cea363c2df830b11921ee443c86b91d010f6e11683dd095a304c2ca87350e4e1b546c785670ad60f6c09e81570f090f6e2ca87350e4e1b5426f813b0596181411681fd03f207ac0f98dfb1a6e3814703848f07b637f2256c5950e6a1c9c36a8d8f095a340c692830d027a20940ab930a904b165439385670ad61cd436d81371a351fde1819332895b08b43fb83dd095a20e46c044ad904a08b43fb83dd082620e42568057109112b62568059109351dc71a48398b2a39d42ae822d08e2309a412c22d0fee0f7420985951cea11c46fc88ad006e51c440b8da70ef619e2411c42516e91fde2ca8e7507661f5c03881fd03f2159c2b581eb03e6065c09b8e071b2e3a4418696452cb11f5e2ca87270e6a1b6a3e1c69b1bd51e1609b8e688e5f08e412f46818f9220fc6d24605861a3a022d3c32b2d3516563e186050ada538c3eb8785045a0f742098595045a11c46cb8d8119d637d467c45958f861fdc116860507ba1cbc2b5856d2652202c028868129c61f5c3c284130b4e16547168d7f1a0d202e29d856b0ad21e2a3fbc56b0ada1c7a3f4c30d1aed1f8e17b82f51b411e163c287d787da1f0e116860507ba1e6612e84348f0b08b430283dd0a7615ac2b487851bae1e2e71984e28f0b1814209822d07ba37e46fd86810ada538c2f392cd00a21cbc1638e110b2a35ea397c22d0c0a0f74945471f8bce1042389c4f10d06530ca4546059c06181439a946d03f2159c2b581eb026e09740cb46059b2e1c4c6b3830b0a761cbc39387051d2213b42e486048e271cd438f8d9728da1c4c7488621061a09742d28d1b27ee00d46948e828ecb172c18585228ec30d346194759808e056a38fc53b0b3a173c1df4713845a14ec39787272b051c4620e8d128dbf15ac2b696cc8d7738342b5856d1c5a38842138e1b1a0d1a862de8e2a8d3f0bfc29146918c1e16d2341c4f125091a0611683dd0a7615a42b685e7259a006c23744678a760efc34b822d08e23a4471684671b2d181629d84e71d1208b41ee8e451a8e35946f381bf1b65165611684710b8e0f4c40988790ae233fc2ca888a8b4f14ec276822d08e236dc6d08e351a4a172c2cacd3d28e2148c07f817905e253b22c7c849001a13322b8c5c90602520a2a6c0351a51148ea9493cd1ae5148615a944689ef16f4020927e896b35cc2e593cd2a51119e2e3933b2a5111161a78c3e88875bf463e432d856e2cd2116c22d065a110c29f87350ad251b465f44438ace1cd4a368cc2865f05843cc432d845a1cd4a368b8885b316ac2ce8656845b08b416c8e54845b0b6423d8473065a11cc116832f294e38a2197c473065e38a21dfd6d709d90cbe11696d91c7a344c73480591b1e104c701818528ee3a02116c2d91caa11cc714832f05b2395423d83bf0ad615b42e8822d1a8e38f432b85a32a161042116c2d91caa0f1473a855d0e4e1cd42b4856d1cd23a0436985bb07b6398c26f8e891aca379c116869b298e22743d88443088a333a1edc56b0ad2147c72342d99c5e0b621dfc3db0ada15a41df84671ca9121602b80591a7d0cb61968e291c8a351a1edc47b1a8e0f2e16080d0877f0cbc2d185ab0b5e244a1d9c5bb0b7e3682198ce891bb90cbe16c832d9cf611e472a42d98ad215b42348e7b090a351a16bc55b26350b462a69362844b1ccc39286d683970b5cad283450e421d920dbc6912d71066e327865512ad057658e850f1991048e2ad918c81c304b4abe40bf8b8e11fc99d83da8127258c0b7850480b7124c068402b80560e041be810900b6232c1cb83bf11aa234c4618207033a024c3fc880726d24f7a049c05b0056232c1c088c3077e234c0ce839711aa081c1be82330f4a165405f809305a2233c3f488f4817f016c1c0802b1196230c06188dd072e04241df88d304c60a6c119823120620b14147865321d9024e112805b070200ac46588c3046208cc1be88bb004a005c065839711aa081c08483bf11a6098c0ce809301ca03842ca80bf0ec21f8c3e187590f66030c46e822f0246066c11b858d05b20574b1b832b21750576015805b11960e041cb8109053605720cdc02b00b6232c1c0839702120efc4698263053608c4820815d8ca60b12091c22f046218fc147902111e20cac67882448127016c01588cb0702230c1df88d3033a0e5c197810904c6235410383a3046608bc1188093119e048c85a8dbb0395048e08483a3045e08c409183b303c1048e11782311b460cac6df409380b600ac465838111860efc469819d072e0cbc46a820702120e8c119822f1a0a0d04472815d0ac6078202dc02b00b604241d18381046600941178231002e0374091809313060e4c1e5897f124e032c0ce820501720cbc7a18d3103c23d140ae832d068225f2049c381004a16bc1d6819b0e861d144cb813d132619a430d86a1073206dc049846c83370eb41c0837d046608c4b3588070f4a249c1cc80b901265a2c4c7819b03c6) (q (ReplayFast.packedGroup 6 0x136406381a708b602ca478c8f11fd923d67f982ff226123c617f830b226923be795908b051240e2475c1a9034a00b2474c6d70d7e0baa472c55b294d23862808b4e9197062c0c688ca91bb02bc23648d9a41a554a46ac0eb022d234e1d4816903fd15e63308578919f05340a987a686230c444bb8fcc83970b6c1c881ca88b3133c22c48cb8dbe4eea462c5cb2a51230e3d382b0917f0a9480045a785ee169a034c06900ca07fa456c059083e22b245dc039037e49ba45bc5bb24d522b60bf803300f922ae3ef87ea911704540ff48778b8e4d02405c047101521d637583930e11215e05681fe90a730041c98bf4909321240c281811f95212675e81831d5902de05b898a8bd702dc2f541b7816e06da41cc0b72d25202e05b94f48fef02dc80f47e9816e5cfa3f1c0b72a491f5e05b95268f7f02dcad64793816e5c523c5c0b72da1043e05b810e8e7b02dcb484735816e2452393c0b72ce91b7e05b95b68d5302dc35446dd816e59e2369c0b71f411a3605b924e8cf302dc9394605816e52ca2b6c0b70db915ae05b93fc8ad302dc4924133816e04ca2b3c0b71239157605b8c228a4702dc96044e5816e22aa265c0b7260d130e05b890a895b02dc3464485816e4a42094c0b70251111e05b87be888302dc39e41ff816e07fa12dc0b70d5253aa101c7490c364b6c39586c112b21c1a0fec9570dad07ce05b898b081907ae2dd84470d69038605294d4816f39a40f981eb09e2398c0f98485082a038405b8e6f09ba3a247408de71aca1a6c5ca41f383e639d424284211b1e181424241f383e615b4a718e3c83d7121420a81fd03d6395474a84e51b1e36ac6a341fd8e4e15ac39a856d193a1b5c0f9809703f907ae2428415016e39bc2b3856b0406096c09181eb01c204f212dc485082a080c242841503e61c9c39a86d304b612147408daf0b8e4a140fcd28107a507ae0fc81eb2901080e24280e103f215ac0f5856908ea11046518c1d19b6080ca408b1e840715ac2b4856719ae02dc3938735041e1b4c10185f7036a3362242c1f3016e39bc393856b0e6a15a42b68e291826121447e84972e2e136c3698e3d1caa39a473184f11976336c2208cc883fb159c2b5856d03fa331a242ce291d0239ec73485c1090a19e473144859c523a0434c80b71cde07cc6098e3d09e213846b281210f16132a0fec56b0ada05720f9c1f3090a07f4683448583e6346c05b8e6f07a2349424284dd095907f60f98d1b03fa1574692448583e634940fe8d170d32130a0fec41303e607e439385670ad607ac39a81970dbe346a0f9c1f31cd206140fe8e8103e6363c242947689cb02dc73785690ada4e42261ccf91a0e010c29144ad99f212b42ae8d070086517c409887919ea13a4261937509c9157667c85c901c202dc73784e109b633d468b803f0d3204843c584cb09e2342cb6c855c8f1703843c2c83f0e2322746cd44ad816e39bc0fc87270ace15ac0f58735082612b468384e103221b7e09b86d30dbe1c4468544ad87a21054256476b833e3e3a2aece750aba530235dc03529810f6e637850f15e90cc624c94a283fb104c213841d1cea1b7c71e41f383fa07e439385670ad607ac0f987351a060cc409d818f07b6104c7038137083a1b6c36f8dfa87b707ac0fc83311a0635ec0fe81f307b636d4703460581c22dd21edc03501c218146fc83db0eee1e4c33c8d831c0919e605b84db1cdd0f6e01a83db0cf2369a302c0e10b964cfc7028e891c2218146eb43319aba07e40f58197016e39bc6bd80e109c20cc46fc869f88262dd2302c5c70fed0cc60fe81f90e4e159c2b581eb03e61cd436b83308b2b1a6c19594890ed65ada291c0e11a0e4a3c69244e58ad615a467f8e331a2d12b620984ad1cea1b7c68584231c41119e01a846728bd12b620984210d75119e96183db806a367a070c0e11c050ece20e8712845b0044a0640e1845a02dc737860501c233ac26e8d9307660bc40fc87270ad607ac39a84670dae13c42708d81082a32a41df819719f2061459143bf808e025c6ce43b38fc61fa46f840e181c208b61168da1061e355a116c30b061a35ba070c7350e4e119c36b873503f208e41a387e3016e39bc26e80e1045a364c1df83b317190efe3f18d771b420c246be82f1284e0e4c57343b383f207ac2b68179032e538c6c2841505971a0c40e8518845b0bc418683051be23874a1383671ba602dc73782830e063a6a070c73503f208e41a387e3016e39bc26e813b05e207ac73a82cb07660c346a98e8b1be204b407082eb02f2065c72b85a51c6a49c42109479045a393a1d9ce7502760b2c05b8e6f09ba1cd40fc8239068e07ac6c98d2b1aee012c0968d9d05d605e40cb8e570b4a3604938842128f23614116d6ad0a3102de3eb80b702f208b429d85670ad60ecc1df83db09c60f7409b84679d220c346cb43db8b2a13941d983bf0fc60bc409d82cb016e05e4744812f2afa34d21dfc3b30a760f6c6bd8e1109c60c0425643b38fae165473a83b3016e05e42ae853b0ace15ac29183bf08ce1a5c09b84130c06165473a83b3045a11c44418881102a21e41e98deb1c69148e3eb80b702f208b42b3856b07ba1e12272c0b71aca13940c18e6889cb16546b28e75045a11c429d83db1bf216f42728e891bae1a7c6bd43db845a0f7405b81790b2a07f40fc87270ace) (ReplayFast.packedGroup 6 0x141a5cac6651729324ea918b029623083c57b4b05960a14342898b10960b324c5824cc98e9208e4017822f1991281650284409c0b255c96d4e038096034a6fec323072a0bba518c36b05d126ee16d930292b325644dd41538e5628c20a6c153029a00b26fdc04d093254026fccee7238610748da48d391a63bc498f4df586360d026f8c9ef0be925664ac86c125b5132e01784ca9bcf087c08b494783e2251a6eed17520be0a2c7b74ddb83da02cc4844dd9870e2d026ebd5bb2a5e09fcaa44dd386fe0e3459f4d519aa258b26e3cdc70502362a4d3c523134d371688d82812131370e2a0853f192d37064a895b89b7f006c2084dbb890239aa6dbc3d7138e010c7924b4f82de2d3a6dad55b1b6716d4501c6cb140536be89290a71f7936ae9a58f2e9b4f59348c94da58ba252926d1cfb7050244826d0c3a703fd35de6bb8ec89b3f00d4a394d978e521cec34a4d319a6240b269ccd3905060a3485c4d779aee3b526a9cd5305060a348814d93a1e2415c14191789b1f1c8c6e24d8580865cca6c0c5bf1b01360e6c18eb9050e3afa6c1c283051a3b426c0c03529e135fe7da909d05164722482cf33120a3e0a6becf2f051a3dfa379c6f312a535ee8429097083a3b126bbc27f1dd135be24794a29acf172ca834d65a0da449a6aed11f04fe47226abc3dd2319354e81d828720d1351e02683dd01a534fe201802c9a7b044c4c680b711ad34e68108287204d34de2e1927a9a6b43f413f91789a6342ec13f90c69a57442483b828323e1349676982831d89324e2878c929a3f241c01681290325346e1478f9c9a2f4a3427084a49a2b18e413b4d13a9fe41da685c69b213d240e8e689032155342691a828f1f5d341e1458f749a070a341478f6299ff0a3c8c04cfda0b633e67b5828f232d07260e48f7c99eb09d427f87be99df3b1c1478ea899d758dcb288f2505063d1266ccc9726ba31b266bc16b0da107ce1b78cc7074e17ac663836d03e5334e2f286d0999f006c6ea4cc9849e328a663c27704ea168cacd4c5598aa2c3265dc6ab063d328e32686510c662852637cc951786325c636944918b1315663a834f1879310e11c802f0df2199a613cd0900fd308e636867d192d26b64d68c1d92c60c3480d49f98dbe22e21a2c9ef068927de4fc89f6983702b4a7c4c1786ce0ba42d593e8982704f46778ac69767008c13a4b958c7a16d25c6c1e903ee063a5afc0ad04f52d3e269850496470f742744b1f8b9a195a379c04b03291bbe1bd86ef0de529761a58b5694831aa42744a3f8c62255c37f86d6947b173437f86f90e4d28ee025950094730c346ba4a378d9e24f251ad73524e9281e2f39694890b0e9c2208485140d28ce39b81f70a1128c631e895c945f05440164a2da46a3c1c21191f094573b64513c42322f927464e887be8be317c436a86c504a90dbe31c836e944b04c44774a23aa9e37fc4fa4a218dbe034a4eec6550c9e27ba27fc01b13b9096e27f825a86df0dbc13b4a1f88ae1f1250ec65301a1286e2cc86d2943302e45a64a17816e103a380c4cb0da51bee37d8700942b27bc2204a1381da0e62181d063208a0c0c7e54a118eae4c7217fd06105fe3fea507c7470d1928366a6957c94173cbc5ba8f9081274a24049476198021d8457f4a098c5a281e37785b4940b501436585b491e33fb447895612159280e20085f493fb083c52549fb8d5e04cc26881768de71bcc2da49b7936e3adc0c18f0a93f33c6c74e81831d511c06380844093ef3c6c75149f58bd610324f9ced9232a107c8c249f187321bfc477968a93df1b3436485b493db1bb44f5c1a70a6d279e2d582ee93c721e46f542ff85fe44e20e7c1cf25ed2786368844093bf18c42da43f7861a0fda4eec02302ed2766220837b0ad61b424eac36d015a388a4e8c36d03fd273e14d810907561bfc32786550d5216d21edc3db18e1273637c86ff0881233e0f381f5119e063a470c06b11c1272e5b7838718a927265d9834f158d271e01e83d6938b1b942da49c3818602f452e49c18f8a3efc77549bf8b76551a4dec7090e5617d4319481f903e4a9a4ddd2e5135d26e637589ae815f02bc69c49b7830a05fc80e49b3847200bc2b5833d0fee16d24d8c239005e07fc48486d2935f1d1c38349ad92c63f424d5cb7b071a31ca4d4c30b2925269e0bb81fe934b0c5c5ba49a38bb20f5a48ec91d239526868da8ee7083246aa4cfc95709850f5e2de83d693335634497499793762d6a4c9c61b0e9e4b94bae866789960952256c74f0dd619444ab8441095a199c4ac498f825a00b24c6c113021607fa4c5c98b1e6e16e479a498b8b7e17147e149838c661c124bfc1a70a690ec61d889ea92fb1bb4298497b86160c3c85645978b2e52a24bbd4a90645258e185830f213d2536641834f1885252e4da83470bca18824a3c7310a6d250e2e48cd2928325047fa84db1ff1250627084df233924ee47f8504926f18c4aa649318d32521a496c81d0a29249e39b87290dad2496361956a923f5d5484b491d862e3ffa48acfaf246a244e147909691df15ac175479191de1e447d1828122211e46141828f1e951a063768536829304840df80390d021e440a4490f8d323452485c365035d21ce92c85978d0a38ca2c7c5c10c4a0f1428f869910e6165c414875f0b1d2416146890385163f0247ec0eb005a))) (q (ReplayFast.packedGroup 6 0x2b44a9d961a95a32ef41318c4e94671bac1cc4a2b85fa0c547f349b78c3a10f2280c2130412290a242c03700863af222ed17d1aea416a1edc9b71972364a02dc05b0d1e097a1c4c70309d90bfe1ed827399a6144c2868afa81cf2b745718ad10a2614341a58ae080b7097c15f82b70582186c30e81372af2546c02d8c392bde1d1462a8513145a5434563828d051e4ef202dc61b0c3a0b04515805b1f1a326c34982c10056256cac3405b8c36187409b805b169e28ac16082bf2af2230430886930d160adc0158273027a0e241d787ff256e256c51985ab05d60bfc0738f951935039e51584710ab6127c800845501ce11748378b07157e51c470442738c36187409b805b169e182430886930d1609cc36384079bfa0c9a139c2c1005638d202dca2b0c36187409b82c11be63e3402d8c9b29da506202dc2c11f1a182430e86110d261a2c15f82b70056088c02d848511ce256cac38c6e80b705440ac8693058200ac39587370d8e14044ae805b19d60cfc0f987bf04e6101c016405b8d16016a6f9c2c10c360afc30e9579026e182430886930d1600ac7cd813d07123e642428399225237cc41c4f9b8582186c30e81370c121844349868b00563e6471ac4851c693e6627d84e89f2b0344b294ee1a5fa180261ac2ef295230d2757cee1062e3aba7c9d12b20b20c048c14cf3863e33cc1934f8d88e23e327c7c4d109d13e3671c96ab2ca53e265c78b7880cf103cb66806708aa1f127c3d6612d9938e671c917c972b38cc1a04375858200ac1d384850e562e542b583749a6b007469a4f859db206047f9432586b20c9411b4f839f7e3d627c0ce1d05d53c862ab870c9dab3c848984ed19daa3b427bec195261e029410b86f291c323842604f7ba41613c49154f6f83d207dc0cb4f6d87760dbc2204f6983ce4d2250bc5e7142d3d8618d8e849e6340f47988289214509c613882b09ebf18e413b4f5b93de0d1a7acd51b0812526c2f783469eaf357caba82b080d70d0c03583409e9f19cc7a74f55a12e48d478dc2832231359678d8d65051a0a0c8824f1b9e3642aa7a8cec7083e42227a7c0fb056121261ee80d08d734fbc2da445d8d723f7c141884880b70b04347805b064e0c7c0a8815905de4c3ca89837880b70b0422e832300b618f41b394a91c6a0cc4273405b80b635bc276445d8582056445c80d1105a11745ca4f4b9a2e128a7a3c4410bd61b4269ac01b035e01a2683c9ef06850f3679c83cd208532e6143828d206528fe1188a3e936f34d4830433f936e32e46839060855f07bc158411987760ee41b781192b2e0abc220833f13a13d1627e898c9e871baca6b4f3b9c3a0bba069c0a501a5340e2ad84ec936f32e468196f08d7326dca2046b38d7216343594a2f82b228ba799c31322e5111e08584469e5b21cc2714f2b855256ba793d0f7232e0a0c82d4f21a3320c0482d4f1ba07e0a1c8354f17927203c276fc64f05ad2b46286851315a13b6e33095a281df03bcaaa4ed5ae7641ac18490ac9da3417c8ba831323493ae670e82ec99733d8c82b828f22f112c610e84b0960b32e45824eb7a12e3ebc14591c29b4f369c8be4ea9927212e265cc41319713a461458fc2920b3e1c8ea49038842426a3f0c9030fc22412743c3132bf5247648e90688d031a047488e869337266c7d84e6f9cea337c7374ea3886213a26bfd09b1f660a3c91f47e185221f826becd7f1afa0a3c14890689d43423c23e909c9a17342c8264e9d8b924922450cf272afd216e42d88a0966f198432f8b369d37387448842fb85f60c4274ac45710353a4624096429d17206c11d4e1d826238725b0c4fd0865272e5b089ca9d13280c3194c09981a2b2c2878c0898472c146114da1826a04c46d082e89d0f3e4423d91e09ceb47bc73a921e8cdf386ca57866f01e12c165828c96825f04bc3ac4e83825a582a740c3a90d8a1fda731c0431cc528ce5198a04942b0ea450a4e7ba38a3ec40de90149ceb11dc7d94e6fa1923cfc23b90d29cd303b43f44cb9960a32e458a4e63807600fc78b4e5ba002128a0a4d0131f5e486c9188149245139664f789549caf13b4274854b09b139564ee8e4781da27322cac30f0b29374e186854c9b031074a58432f8a1e0cba4c3c38d130d259629f896494630834723410f8142043a3d0c5ef0f41289620f8d8093330e246e9496183ee2892343c6871331252633989608de31b3c4a446ab8d5628c222cc6f108b121d63a6887485a31d2c16848d789265aaa0b7c16f23fd01ae03588d69c9f023c0448095005600b2265c239099539361e2916c9c93171cb6e4a01940257f2723c6612e39043e00d810e9ab30e346ac47e387521f8a495d57b1255207e238881e9c7b4aec91a4e39ac42465a70ace151c652e56160802b172938d619194a909d138be05480ad0cf138b64d6947a9b9b12d48f54d139a26425a169c2d31b9a5a6a1a2c345045e0d02340d21d1f6211dc8f645398a7213743404e2b86820d1c11989ee92ab55ec4aa4e298a72136c3404e2186a22c3261ecc75069630f261cce39191d1d863b08ae398722b541a58ae298730d3c1a88be695bb2f841a5835115b911162228b14961330e4584834f18e1387609a81fe9c2345f420a918499a72bfc2888c84971f2ad42888b8e9973144465c46398b5618e466984409c1b1aa44be4e0791fe) (q (ReplayFast.packedGroup 6 0x282c97680c1198a2f2c41e8a92818336ac0608e6e835702ac15980d1016f400414240abacfa034405585d1206502ae05589210446034481e855d02b2054427180b7050a527c6af85cd086610f40318e4f015202b43eb8b6103fd02de68e82d9005624f482084d90dd206ac29b929f08c208ea055d03d09c2088c068855d02b2054426e855101561bdc81e84e10aba0b640158d0d063e33cc1428d5f0c620dc42e68433087a018c05b891102ee1e847ef40ab9a3a49b418f82db01560a146af93e30b9a3a2a055c3a91c3e02ac19d8612a0833f9c162503f8c624c0c9f1503d864e157281cc183030a3aca81ad18f2332462c8be97411ed540ce6af8284a04f02f47b5455d827a409c2cf855ca04f237416c90270ab940c6a7b82f2a05717442708da0a04f0acc98082f303c64e646ce92f900264e822aec8dd05b20bcc9cc812d29ee0efc7ab85cd1abe157497c872303da539c1625021815613fcb7b501f8c624f8caaa8f81260514061078500a03b0bac174813525f13fee12b843c9eaf097c7a6c247058915766af95751a3a0b6401582ed136615740f78f569bb31744262cd5f01a20a161428f4d09892fb64cc8dd917d93fd63a1890c9fdb02f452b4fe99eca2dd479248dd923a04f2055c8dd01565bda7f3c2472a353d5e7ab82c49e9b0a2c13f8f4c850b3cbc81d828520d13f7ea8f87e89faf095cb944c498e463122799cf331fae0c24186906899cb2e742a08ce498bf317c1774f339fae3ccc82d4fdd842655627e6c5430a7a2e62504ca0906f13f2e97c94269f87096499582549f7b00ec6944fbb82d23ee64f7894e95f72bec1a04fa984b2546a7c4c437182b52ec12f4ba79c3a0b9a518cacd17c62ff45d38a3118292f967ff91c31dce06045f24e0da12e0a2c7d74be5923a2f925ffc5a5128e3832569cad318212f968348ee723963ea48614ad38a7a150c5a44ab398422ffc5f28ad314622eaa557cab31f122ddc2878aae9f57295c2a18a768d571aacad98700927303d449c87c480733eac01c803f1e5d3eae7e8803b1e313d663a586332bfd038e7ac80e29f53172472e4f0da42e3c327d2d26d026d32de7df881b1bb512be5498c7d198a12bc65b4fa3802a54127d0c0f5097d3e7e1d382e69f3708c450f8e929b9b373484b4f999986144c58c4a1f805a03d450f4f958bde504a170c2e11c9d3e3683481c31e5d3df62f594ae9dc3138c77084d89ebf2b1caf58bd89eb307040e18f189dc3579c276406f80de00b26c1cd8314093a2601b80411d591cf611c802f0b4a54b439e4ddb9c2649b4a5d4b8fab962e3c21084271dd92e3e8f784231e092ace5c785130a1a2aca4b8cddb088103d607a89709d0f52143594e5980ca12fa71ad24123e610947844e31897e03d4b7b429d8e4a0a7270ace1524b1388670e879292431c8c4904dfd9892141a6f9c0210b8e51426edc4cb0ce936fe2f287e891ff02cc47f4da18c661c226c9cc0117ce2eb456a8a311849360e3968e889aef1c8c39587331409334e1d196d29207240c83b42fd807a3cba17cccd305f20bf4a6e42f9a2e20be48564cd3a39e44f4180906a98931cac3998737140906c60d88e2491bb18bc46e4c3d9b420baa5c6c5eb0b69247648e8e87213e0c547e844ad8c9a12b202dc25f0c36016a4b0c03700ae537a42bc69903d51bbe02b85db1dc1016e02d825e8c7318cc38340b7816e07fc054802c86eb323c1a58c4880df241c037423593de4e7a0c7cc3d0279016e0c7863919a60dd415f86930d1e1a2c02d82c10056065c96e86110c120adc0b489611afa08d4377418f80b60dd431c8157031d1fce0548856831f1a4c347868b031e1fcc5c6816b2c7a0adc8498f5e99a71a3ca0c863999a6016c1ba82bf0c7235da377c6ef073135de16086930d1600ac0ca819725ba1844304816912c21bbc1cc944b027918e61ba86930d16016c16094a1261e063c3f98638919f233c1584c419c4a35d46c5463982d618e415b92f48f6f0a0c7f146b9a00238c21bac05b057e334c1ba8399056e1a3c16086b901a258f411ac2c101a21a3c8008e85046a4c7c67e8c41027a0d2c63e46b98dd61a3c2ad92828abb157435c43758f6e334c304861100b607a434788a1032a1a4c347868b058235c445c80a706ea1cd4179813c8f6f016c160802b1efa1a3c6be47698ed21eda669d59100b532ee09687349387270c9784cb988c636fa637c2df1a0d03e6b66840f003603e4b7b87c492b7256c9414c2f81ba261a5f0d0012c79016eb3e805a95bb2f8456e8af5069a30ba5dec32b1eb9016e5de86d900b5313e03b8213268e23b2222c44518f530166c18d76977b186c02d4adb997633ca4dbcc751c4204f22dbc3132305033e05c8067ac122dc202dc25f177a26dc02d868f00ce0adc15f8609019e546c2db81dd1eb2103c00d80f9180a312a2dbce3d1936396c62540cf8d1e58f4800823509465332033c68f0d162ef44db805b0582184430480cf00ce48248f58f01246a425c0ee80590b8616dc8098283009620b488c40cf8582016c4db8bbd0d1e0adc15f95ef1872315478090d7246a425c03b828d0506470ca9d911915b6525c195836722c1019ea8d802b1eb2103cb528011019e019c72c4bbd80b64642583c343068227bc0fa862f1bb52bee0fa8dda815702ac0ff4ae3827a2cac1a88c8e95c3) (ReplayFast.packedGroup 6 0x107478744478106111a50dc46114352ace27085d102cd28c604182c116ba28c46c9853d15652f7e03d92fb17bd412e3919738a057013c7e5500b87021d2c31c4fcb8b9e0faa7c0c38125b64b940cd89ae9edf1984b184f638cae18bc78b4f439ba25bb2745d0dd1e0e56ac84e4ce5a1ae425cad58f0098a31bfc37c864f14092f865f084a49823427c921828f1f6d2f3623984b496bb0b045ae8c1097475994b18866117990556682817502aa07fa5aec0830582364c4588ac91746083c4f449fd93fa33922a0ce8b172e15021bfcc5116ba0dfc5b44c51870e0e3462849798a8625e275fc5db04891a9627d85ef0d4a1b4275cc28f21b937468008c4a9ad31d2c3834d2b8bd6103a66dd61320ed33065ce838d191d2de616096eb056a4bd2504c39105dd26fe8bb913f218a474c4df91d092e319540b3490785f6241a49cc22f00da00b2483d32117d921fe9078f07213a21fc91f48d3a2420a0c84f46f387022822233c5cd056a1834343899e883331cca9d8cb0879f0a4475f4217847200bc3fb86ff0df22734156897082cf0e04319886082cb2de4a9d8b6482ab02b41b88dd11d71024698f939f0e461a9c46983bc8107563c04881110122085c1e783810de6029c0ca8155032e10640b28083255e059c1608467087a10d430b860f082224e4b5282d92b29119e15e8091032a05541e78381042e065c20c8f6f1ed2020c2b492af02ce23e42338f4316b5119e10b92af079e020c0b388f9056a05e44838259218646ac83484671dcd241e0ca815704be09542d294f7235641a41798b7491f32e3ca4681dc8833031c0648906879f024408882bd1ec6055c1cc83a72e96085c0aa837d0122059c0bc82c10832020c7b492dd0ad21bd4944898f1f02138c06380a705b214ec21e85f702be104c15a80ff03320f3c956807f11f234aa1e7c2c120560f3a20ccf6302ae0e641d38091042e0b0408582b501064b742b486f508323e04353946c97933c2476283011dad286e9d086f491f300dc6b44791981a2fec60588fb168510663fe94f681230244825438b8716443420c879085af0b5ca3647998df214c21e7cb85198231ec66d8bc884fb09f44d741c9839223e4189900a8707384c1588f4f2b8907260e491be86eb0e0c5f641678122412ca658217032e05a40b5816703ee07d40f682c1079e0f741f195a92dc6057c27084df0ad2160c29982bd056a1e641ba870d163e0b647e5972114162fb456991c486eb13840f684df0a6607dc1608ea906ea2b4c38c43758e323c9c4fe8374879f412c0268217032e05a40fb81ed057a0ad41e78907018e528c4438a1b04bd0f3e118823307020f3c37a504b842e56e40cb47fd8b4a167431087fc9957384c12f49e786ce279caa64c71983e42bc2e090b0983f16fc2dd85b92165304660188b118492b4e5698c1f182124365bc8c71121a32aa823cd1d1b413cd61488f3498bf0b646af8c5e9ea317446af4ec39ea2109c20d8ec2a08719843f24e9d846e4b7c74e5041a13648fc141911c9f9b0e642ad86eb01013d8e048819499b7198471f4c8999121ebc29f95bc991332bc2868cda8a8315046714c1f9ec6150460f49798a823224665820712f127f62b78fcd1b51230646089fca07b230481e820b1511278626786ed13c13d4e1418f52a07b23044fe8afea0630a0c880502ba6ba31f2269c02309a6381a049d425012537c6328864d1be226ca7fdd18d017a34ca7f8ce8311dd3f7e2878b929d53347416c95750da227321fdc3fb1d5136ee6dd8d429f3f3cbc7db83171e3127f610989fc91df3e7c4774b8d8fee2e3207ec0a101f93d1e3548f469f874b747b480b29f43132c12a4f6395a62d2a717ce2f12513c5638f84348a0b23fc2824e8b972e2e6a5b5cb6d0a7a2daa714c779001601f26d9c2591ff516de18285b693670ea44d9458f88f2163a6abd44b1239080e1c0820284e303cc1384be987262fa24a4c0fb1291263e119898e93bf08c44ef49fb83ea27ea4ecc3a713b1288e2098a228a731bb429c49c18826270269ec205274d054e399815299471bb471449b38e92328a4d8c22f136121b611989b28aa7154c4364d379aae04da4ddc39513752d8639b8d3c943b11fc69b4959870225624a7c2c1143912b61d384ac922313446d9417781560f740bb479984be52ec21d423b90ea4f8a0bbc177015634347378327063e04b44a741779cde0c7c1938d0d015604b4271815929561ab474584a11d1e0b143d3817703ca088c2bf87230e42539c4884177a61e27e40bb8b6109fa1e620bbc1592a2605dc11d872d28a93a2e356802b0c5e0b143d38e7b087a022412b8e4f0162116c1588e330e5a3f9c4884e7b8b9a1a42737cf330279372e43c86b2929f193c32a894e9a1b156c0554b59923a36741794a0ba0622472259c2df13de0d1c49184b2939327245e043ff87fe3e824a7d30103ca1d341d28875053a24844a7879291ff07b40fa88fe82ef3a3c0a8817713f1070606081c303823c524ccc28b1f2120f61d2829d10ea1d3439a47d781722d2a1c1c38f13320e0c5ac47a1a9ce07d4a2a455d848e230a230c0131b9508ee24a8d712c31038e0718e7a835718c499840c19fe245dc0df8f6281571574ad4855d01560acc068802b1a3a40f43a6902b25960bc4209863f03560a141308d5f0c624f8c2e689bb1f86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d404a85f7082610d41e883e529ae096415a80d50a6e542c0d340d5836a509406a41b581060b0407f8f3306fe54648c6867f1c86225c4198489260a06d21bfd0972172339212dc0951bda56e412c82b50a6e4be41a380d599e61fea00bc5cd034a02541608259002e0b6458f929f1abe16bc316904701aa187c12d87f71bda56e415e853706fe10ac1f283af0a0a139c7548341063642ea1d7d5b91bda0b04aba8d5f05b2137c1d78b951d510ebea8d8b4f080e27c21bfc44f09c613ec770425b812a4ad206ac61f0582005c06a82d90b9a2c7c2d7822d034a411c94f93610c7e251c2fb80950826096a15ccbeb1bfd096e01783a707520eac1d2837d01060b0407f8e4307320bc473581b5299a3404707962f1af106d62a082b9166e58945b540d5857a06942e682c1002e347416c929f2aea2c7c2d7861f06fe16c406a904706fa08b49b085f70c7e020c721825b05720ebc61c878f036a0fbc64143af85824d8400b82d90b9a2c7c2d7822d034a411c1be80d5253e187c68e957506fe16c412d9193057325e42a0425b8b9a096400b82c1253e2c7c2d787f7012a187c0d280d526c2020c7218d1d05b255d41bf85b10da2353415a904706fa08b42fb863f00ce2dc41d7880510f60ae421583e504b624eca8084e708c2317c09d85b30e3e2e8c2a0471f8cfe2e5a2d9d0c1233e44dc4a0918907663b722d8c9e11ad90dfe2e6801705822c7c2d787f70c3e069406a82b5208e0df49b085f70c7e020c36782bd1c860dfca8c8f5f0cc258945b887e5191d0dfe0d28017012a0b0458f87f705b217342d7822d208e55d494f8d1d057248dc7809191212e096c6e9922881ab173416080172aea2c7c3fb81a50b5e411c16c822d253e347406a825b0573025421a838914762d8212dc11302160f94a808ca304b6263206ac2c1002e17340d28b1f0b5e411c04184e7104a0b0400b8b1f034a4d8404182bd0b9a096415a80950c3e1fdc2d7904706fa357c2fb863f09c6139c2158a0d072a035415c94cd0d9e463488c42b9a1f6439c87c8ecf21ea0ecc85b40d581062c4416080d52a36533456883af100a21ec33f8cc481ab020c8c68ae0802f02549d280d50192005c32783dd08e217340d280830826179c27181c70b6a0bc40768c410d51035604a801704b20dfc32783dd0b9a06946f684a1256a4e9427185e72ace18cc2da87090d52035407682b905521bd2201c32b2df503561ee81a5012a0b049d284e301aa273430f86a4802f0e0400b825906fe0f7423881a5012a020c20993a509c6071c17880ed0c3e310435289cc86ff0f740d2809506fe08cc2d98d05080607b4adc8495119a3b82201c23306810dfe32785cd012a37047ad41c7ab3e340a0d2c1c704b20692116c2c11ec5071e36c90e32c3906a61c68b8b0b622e6a0d2c55b012a0b0411681a50c622c7c21d41a5845a1c0c0e3809525f207b4aee8381034a06a401683e5089d071e201822d058223f43818381125e156c94f81c70bee155c29d863f01060af4721837f0e3d1fee0418beb1aae28c238fc095082610d42708be4880708b404a843a86ff1fec4e581b506fd08b62ab85510ab61c0c37e83bd120e08b40ac84e1012a0b0447e843d0e060e0416085cd253e3c5c6af84030e3e542c14244038702100ca8d88eb19e508b60af84e1070218fc04a80830582118411696f711fa097c2e682b51e2e3c54a8d8beb141628c2483c55b0e061bf41de85511e8210ac27485cd012a0b042098d5f2aea431c190890717c9431e71994ab09f61fa27a0c09504bd37f66fe81f714090ef610e83bc91fb156c16c4133826623f24b7c38112dd3cf67a0828f051a3cf27a0d0c705163d02853c62f214d43b615c8276a1d338b422e50e389c21c0c870c32711b923ae47592f8a1a70c6c1a150d18b6a248c1384f678ea63d9a862c53b0af537be46c8def171d38c607c8e311c3d35de6bb8502a1871c244e2c62d138942ee0418d9ca173172491b426d8046004c13688c2a16b372c40950b18c6e384a40cc8c902fe2062856c2f1104542a62118b749aab172401a8d549033206403f409980c610b404c50a78ba2123432b50a588464502851c6c525b5428622394ec911704344455091891e221a7fec0452a2622e40508679244d28ae5028d2a86230c4451595c31ff93a5e09e8bc106a22b1a29ed5191a6634dc7af93f10a7a508c74b508d8e921a5231cc3810e8e183430a8638820b0414a34903ca11700b412682ee93cb1c8c4f2470f87061c3a844c24b0561421e12482c4a1070b14155825ea0f71c1483d86e70dca006283dd2e50e0923860fa88e09b534ca412f49fd93fa36a283cc7290e621c22839c6d9027941be944946f2865236e28988daa0db096402d4f159e2a10f267fccff20b13d96147905a99ff33fc7b24f1d844a12fa789c2db04f53c467898f1d05063c42833d62307e12c465888c7b041a2c52588c215162141763a3819b0dad415e04182c12d892d6604182f116b125763dc88790d6a520c34c915e8a175bccb7585cd2d1225742855055863623ba5f1c34f06a22f8a829d48d1955414695e92348c0f17344cf96888a97152c26786070b0a1caca9e504f810e4b72787ca9101722df277cc55b10e93966a5d8e5904a92e4e2888b9296bb2d7420d84271df1364e97b84a68d3b074c34e4b5da432) (ReplayFast.packedGroup 6 0x2364a668c22831f027c38186510c9a0ae4737409f8d1e063c15b894f032e4b5c04f81b10df20a120d8c1b1036d027e04c8749031e027c34482b70e560ebc14b805a875f132c72c4297858200ac326865118921cdc39580990e923df434788d8832f026434787490c9a19440c782b7129e0b0401581970e561cdc62486dd11b1065e344856d27c6065c4e68284832f371c6a1409f8ca20b04015864d13de0ea4329868f0d1206dc4d98cc90dd217d402d8f5b273e3e0c91381f5013d063e4a78099032e193432882b90e92194c160802b056e1a2415f8297031e1a044f78a1519924e7c374805b244e5bda15cc2c10056255cb74418f98aa063c0ab8323064e13ac1ca94a8852f194c31f82c100562a345e18c6d01ba08444e1829718b212b464d41978d1e065c15b905b1ed65704aa780630e920a2c140917321ee1be496b8a22832f369c8be86530d1e0adc15f8bc318da0b04546867713862dcc7b98f251fd20e3c6db8d850bae4ae204cc94f0ca219343a486530d1e0b04015809903fa0adc34482bf2cfa0ae402d808f032e025c1d787030df228545f58da7142a10cc2718911231a39947a343af8582193401586510e9207f41d786510c9a1d2432982c100561bdc2a88a1517d645cc1f2928911de3674011891d08da40d21f2c2f326062fb20cbc2c101320ae4b3e86890c9a00ac328874903fa194c34795a9032e0c9c18f83af0dee13742198dfd142a3e543f48e651ff622ca1d7c6510e920ebc38485a514061ba477042b98d120adc347825719923e220cbd5a92cfa1a2432682c1005619443a4809903fa253c329868f0e061be450a8db30866138c4888f471cca38946dd918c81330264270969d0c9a1a3c160802b0ca2381432984df07ca253c3a482b70d120afc276843b057226f46da8df109ae025c04486f912fe14f4178839527c60b044fe8daf08d2065c86c453d97d611a48c844ed8d1e10b4276825e89af04b434486510e921a3c160802b057226f46f890548803368c84f4099813256a429e865109b61a24b3e864d0d1e0b040158e05129e1d242a085b509ae280c20082b889af00ac2b886e909ae285420345719c660c8a2a0c7490ca60b0435484d109aa39946998d3713fa02f46a5453d81325954273409981320adc34482b909db3324a5d42b98d1e52fa04cc68f04be193434782c10056194470282b907ca253c04b80992cfa1944209864d0e921a3c160802b0cee1a2415f8df11b062fac234905f1fee461c8d085bf1b0e22143de8943234911a669990271a6d0ae6328864d0d1e0b0401583a50752381422780970571113e397802e88173a4c05284a0877b0e641d289cc875f0b0401590c2870749d4436951a83f7384c7a7840b070507c6994834282e305c41a04197a456458c922920a81ab362c73e80b501aa22cc6f180d51c4a010c6a087b910f215c206ac92701aa0ebc0fb87310e5207a40f88737016a137c27085070a6a16140cb80971c8a1c120cbce6507520eac1d28137012a14f461c8dfe81ab00bc11c825f0b9e13840fb81e9032e1ca44138e65075e1cc439d81fb03e21cdc26f85070a6a04dc514860f07ba10ac25f8469077a1abc06a85b4877b1cc439488250e110356398873b29420f0c06a863c875f00bc11c81f70e5207a439b83af0c3a186c12e805b1cca209c0cb84df0a0e04da1d7c94f1b2d0bee12e906d0785039e07382fe85f3365c1e1427d884e16442c6860283431b8416a81a0845b093c11a41c9854a097a095c1ed03e22742091c12b02b503ae04a822d01d60e0404a80830e1a27944b4827d1e42154417d81c909ba2834227813d02460be217dc38104fa1c3407584e103930bec09e40eb84b61c3407584e1075d03ae12d870d0aa23c841c0827d01d6020c1de8e3309d2283409e8ed102471c3409181c91a5e22821dec38104b609f44f2870d01d6025404188dd09ba283422743af84b60e0413e88dc845b071c116437f8e9a0ef212dc1c7012a08b66f6801681d70f741bf8968802f03ac0d283af002e06d44908381038e025416093db2c2e347416c90470cae357c7ac822d0e9a18bc9f7936d087602542099329082256e49828347003a0bbc12d40eb834a0ebc00b829d12420e040e3809505825afc4b393db2c2e387c6af961d07ca23fc26980eb0a1202cc69f444fab72141a1d7c1c7002e025416086f90dfe062495a82b527b6585c21d82d9171a0ebc3678c14875f025400b93db2c2e062416082d9045a36a421d4217a4723c0c84c882323d9071e1bf83dd0582071c16c85d10cae16bc11683e52a021bfc00b809504be085c5b0843a86ff005cb0e41c7802e069404a837f27b6071a1bfc113034a41e40858017036a0a741c0809505821c8415a944706fe0ebc16c844f087a10ec1f2863729ae02da227c44f01e24ea4870444f812a4ca421d43af802e54d21bfc0171e81096e4fe89be838f0e0404a82c12c2e411a0dad2e510c102de70e8f3b21160cec36f4017834a005c37f80d507ba06d425082b5016d06d606a80c9012a005c37f864f07ba17340d28083274a138c0e385e72ace0c7a06ac0170dfe1d2c3a687470e521c8439185cd034a18fc16082d9253e357c12d80d5085613b42718a3b0a6e3d1477040d58c7e069400b87230e421d1c3a686ff0e960b0416c929f0b9a357c1c0822d04b6)) (q (ReplayFast.packedGroup 6 0x42ca04dcf391f8a0a347c5400d81aa04740068191013607dc39481e90e6e1b6c26d85071cca064c413813681ab035408e42f991921ee443c830b0d65047617c892703ee0e9c0f483a9074a064c0ab811c85f3249c0c8809b03ee0e9c39481e907521cdc1d28e650b0a04dcac28507186a137c191811d827a0e646ab402f96fa51745ce400d801a097495a802e82370c5c33a402f9b1600bc147800d1a850356270809a805f33dc73b400d9b16026c0c88e451cee35bc72886250b8a097468780d51ac200bca51847119da209c05a81f7073607a41d281931bfe13f40bf830b1b6226a433787b3001a046c08e87c927f2037c226402f8136064412e8e4501aa00bc07f8d8b1a1e39dc6ff8d6100ae05fc2e288728323362c1d580d50826026c0fb81e905f210c40c8844f0786356c18b8e0e889f026c17c84311a1e0be41d5844f1cee071c67b444f9cca0eac06a8413005e11f40c281811ab50be622783ab005e08e417c811104bd113e1d585091b2a113a284c3ab01360b04b4f447d8b8a39721e1c2f1115d0eae1d58071256a0f0c1d580710c3a113a067c0cf2bdd0eae6878d431b8e1cdc04d842d03ee14247328431104e0e9c39483ab1852527c7288e7708fa025c36d8d36904f1ca40f488269167021c046802c8137026c45942fb8b7a511204dc2fb19f6389404d802f007a3994469d47908423462465c20d1edd23065f58083288522ce17d8e708137026c6a148af87520e945f5861f15b921ce1858d9e85f7097443992b505f5222e7218e4090e702d404dc0d501350fe6a6283f89067181436d482385623d3ca3a47fd86363bc23fdc0931c291d263a495088f6f312470347858a5a34ba02cc41f00b22f7a35bc5c10d6e4cd445747498e920a348184749a06e0a1c832473d8ab6148239dcd5d21390f9680c87b71fa100ce1f28fd100663b121ffd59707fd0f3e74f83cf1d9115b680087bf1a2a565c2b684408e6325c4386471fa51a0c9a387c5d90836180a370c49901a11a462e287848ceb00fc4a194931c521eea337d4930016367a333c09310e518de18b85c10d3249a441f889d0d6d18b61c088ea8c57009486845f58b9a585a095c1ef025516ce01b90a48b5b16b47dd45b181f61c3a048c2190121134e00a84d285c7007c17145af812a19ba2c6c0d51195043e06a810e8ad303542b4457184ba41b22b6c73311c114861c9970a89fb40f4276c56f118109c63368270815b0b0405644b381aa428210ac2150ade390c0418fdc894307dc4fd446787563a6a22fc233096503e62f380f888173e6c69743ff874a3db2171c01107fd0706a5d873c837b03544fc41a98bce3e1a0aacf832849045e30b869081df3b0c84d40eb8caa417439340ad97620af405681a9022e08c43188083012a097436c81bd026e3124a4f8e47027a03bc08a8257056a0554aa680ea837b18c460d825d01060ad49f1954d072a286c4789072822f045c2ad80ad01160dfc12e86d9012a045c041826102220ad49f19001207e2fe42508b5901820c9c26f81bd1c1a55e4660899b071a51744ff41bda3963dfc8348fbd08bd06a632a811681d72b9c76a40c18db239ba056c1170caa03ac07681c1293e020c31882310c7e0dfc15a944727c6400481f82e3137603c42da95b9015a17dc2338a070bce39ec09b8ddd18721e3c0338c550aea37e40e18fae815b08c431881c1056a40fc07593e305c616d40768117200203c44dd8279288e18fc2ad8f812b720dfc0418e43015a23342388921081613b469b93170a0e55e426f81bd01822df4a2e81a922e506f604181bc89db020c721919118721e3c4e9821d929a2c720e0c631183603ac15a93e32a9a382a075c2b5022e1954a2395b901d6045c318954d27c64004381949f147e09e400d9447068a13b425083dd147903ae15a863104f2008c00d93e30382045c118903f05d6494412f905d01d63fba0e0c117046219546e0863104620ad413c93e3207e006c01181c11eb5045e318811706fe0e4c8764117822e08c427e8945043913f631882b504ed087608b82d91a3a527c44581150222097436c80951b4a020c15a82572002087446c8def295e13f4078951b01da407c38184e2843b15b44db953918a9045e04186311a3a2c7c6af96170ba22e3c9988521022e37b410e86d904be0ad46a488a92002006c12a9539136e15b62548c9a838349442da824f05d506f60718066818307040608f71037a3fe22a0c7fd05d513b637586ff0cce097a275c4eb057a0afc64c8a8d25b2325c15989c309da4fc45e1453d84c60e1c97544ed96e614ec96c8dc3192a1d34374870889d70af4546837d0c7e0e4c4e18c5905660afc5e18c99073a068c64b96971929135e32a8633140912b6315867488db3a9c76982811d890cce6e28fb0820f041c94e833288d3234c921445fa22e0d9c8e043e5806a00fc75943af99661d1463a410584264f2408242b98572426c2de9076857316fc2e591ee852f0a0c87f420394de02e45a141b1864e0534a184197a546117a0c7c2f522cd027e2e695771b7e188204cc6530132194404f83eb00260adc9d08689002252944a787490d1e097c6648c430509027e04f8703031e080c2a885570dee02644a786510c9a1d24329868f058200ac34482bf142a0c9ca74831f09ba088c6fe81371cca06dc8108f952c92) (q (ReplayFast.packedGroup 6 0x1874347868b06622452349c5c91b3d1a2e30886930d160c0c304868f058200ac33b84e70d5216d43119235212e48dc297c5c50ed2250a224c57104ba0654160802b09c211221d3c18d074d0c0e308861d08e20c0c9468570860759f438a84710c361874304825d04b215c415f868b0d2606547e5813700260054a8d852f080e04f45f583028a5f134441386c72b0a55ac27381f50a5d1c5623886110c3a1c5444385708e2b1a3c15b8f428d2329542888a9a88ff11fc84c4665806a3ac231bc03f062e34a2291d227008a57c4a89888d0a450c0e47783028c53012c126817524ea1b7c4c745398a7238da2e0c5c724fd159624c87350046151c4a34563814a50ea2b0cd391a6103de07b8f148abf0b14461808d04bd152e12f82b71f41151e15382748a5b4984b3d410581ba041228bc2c10056199228ac29b0212248a24cc2a92b2d11de6478b030a1e321a001c00319a511d600193f888b3000c3d441e180060782224c68f12b50fd63a3907a87e705e44b943138d1e0c4a02fc05f28610c4eb758b1e85a3193c32985e70c0d07de12e88d883b3116462441c78bce2494b66400383ee0b446a28e7f0006389c0268499038e3984b5488411052034c6e486292996394a0e3c1f70006136c713400383ee14ec73f81c71cf217041688d450ac2076438a855f1b1a010c0018e61062649fc40687c908920a3472984930a5a2e0c65e8d4f2596152a189c0031cc211c423a8e530f0a0a0c6e4400380861584b548517000611c431b86911ca6358c1808313014e4eec6f28e17010620920fbc1c71cf239b40fb8e2708fe212c42e8813118907de73681c71cf239fc1688d450a2a358c23b856107ea16642cd85cf07c639cc6c683170a8e11e431b8e531cc24a942678e6703ee0fcc71d94af1a21151e425885f114a1aca23bc471091e11da1fac88707ea39cc2a3842d1cce07dc71d45479a2239cc1f98e6687eb104c2b285630abe529c2158e671a2238ec0c083f48a2b0b446a2804d1cda071c73c8e7f09be39849fd847108f24dbc7294477ad66394a1f9c5630abe109c28a884f109a220444f85dc85a3071c73c828f1b1907de2b1855f083624b41f941c785a211dc0e38e7f1a8a394c71385c703ed0b4623b81c71cfe351472982d11cda363414587031c2d0b462b0855f08f60b44b514477838e39fc6a284771c4e124604c90a688ef11dc7398d8d007a12443dc871c8923158c2af884f1cce108428a44778c5e11dc73684910d1e2c7a23bc5610abe397c240881085a320ac3af885d2d52151c73081bf09be358a0fbc4771d325a8a0eac5c700421d7494741c79cfe07dc50d81c703aa125494f8d99062a158c2af8e2705a239cc6c6804302223444212934d194a133c73041d594360c5472981d51c4d0c560e38e4483ab07546e48629105621743af88791cfe5aa47308a211cda1c0c26e8e171ac60c543594a218ac2157c2398544943707542b0855f03be034441a84711b9239b472986292d421512462c8c51b1907de160969f1b1a389c3478e7303aa372473f804303ee394c314882f0f7a1c764718e0083ef0b040efc49501a10756a2380ad016a18fc38e85650ac207540ef8715144207dc24a881b14362a549548ccc94430adca234a1bad0602b441a86848b8700f42e18ba0889311d422442bb86560bd415d454b8abe31ec2b18c770ac231e463e87510a95285e13b83ff0f7e168c2d5816919ad28360cd92da941741642419060940b35f471182848e5b27bc0db452f8e5a14bc3e24a038d1e027a20bc097082d27ee10580b9033a0e1c081817f038927e679e8f1e93eb0ab416249e193c21c324f8cf1105120a3c7e349d191263a7247ac9d105890c0e47a830293c328cc38249d18ce2422226bcb931571003600684d69067003441940eb801a03aa2b6c00d0ad927360068f3a8267003409940b7801a02da04fc00d013d272e0068ffc8fe700343f949bf801a28aa4dec00d1aed04660068118937700346284447801a111a303c00d0c0d1aae00686aa934f0034695499f801a2e9a4cdc00d1ca9264e0068cf4931b00347174979801a38824b8c00d1975253e0068a16929b003469a4947801a38724a2c00d1cd1250600689cc925f00347234927801a2812488c00d13a1241e00689a68df7003437d48ff801a290247ec00d144123ee0068a3c91d700344fa4701801a1c02470c00d133d22be006899280d300340344873801a2632405c00d101517ae00685ea836f00340db4839801a20e23fbc00d0fed1fa600687e88f7f00343df4793801a1e4a413c00d28091cd600687348e4f003439346df801a1b7a354c00d0d511b7600686dc8da700343694679801a19e2302c00d0c0915ae006856a8acf00342b34523801a148a272c00d09c9130e00684c2825300340944441801a11020ffc00d03fd1cde0cf88fa8e53109c77b467596fa317465a8a9127b22f1a2c2ca6f181e2d0c5f793d9174914269f48d9289fb02e45bd447d83360ef2227c0830589113612c971e882b40e4ae443f999de3c2a1e1c0b928350eae566834b15bd0ea65f196f4874f00343f98d1e874b086c48b439b9f32326a0fbc0ad01a107a6a5d926d2651064e0c9841d082a3b8a0c9d1a908463b920c8ce1302de24e208ec00507f103560278d9c8137026c06a9071051e475a06ac28b0522) (ReplayFast.packedGroup 6 0x3ac2e6831106fe13d4112868d09b61c7c12e80830aae154417f8aaf160a0e342ac80f9032515661f78b0889b717dc041853b09b6155c56e876104e625ac55744db81060b04572853b0c7e155c2ba87608663155c26d82c1034a5bac37e87f701060c44381837f015a0cc226dc1a506221c0c1bf84db0b9a2ec42ac89451cdd1566056808306630cc436781371cde0c7c19e825f0222591a26dc1a505820c44381837f07021bf437b87270cae156426d89ef06630ad419844db892e0694381837f01060c4437e86f7128a26dc5f588d9171e50a42f596ff081d0cc60418e43058214ec31f878f187227a44e443118ab60cc426d8311138620d47b5431189b60c4436c919106621c0c041837f0aae15441d7839b2af200bc4868653871a0fba26dc3110db2026425cc703034a02aa1d0cfed06590c463478310864308540668b6c86230c440d2831106421c0c68643218c3e0c4637e86f70c0a173431085f7066214ec31f855b0aae154418884dd2322089427a868f01f238c425c918f230a13c46528b77194e0e8464e43118aa2156c26d86fd0dee18142e6862106621c0c11284f509d223fc71884d91c66353419083110952301a26dc6fd0dee18142e6862106621c0c472849715661c7c2ab8195123a464427a8c0886631bf437b84130662136c2e6884089b7104c32988fd09b6125c2e894a5214e097c65b89f291fb596c8c846538ca6104c8c89195084e108476c8da522f90cc636c85cd0826156c47e83310d1e357cb2748fd8aa2156c37e9191044a13d420980f91c211cc63068730918b1d341c9856c860f0c24183901a911b5514191813c90e7125494f485da42a1172426c0431d11212e020803f29f521262d1859b0c412106302862090531d1c4734827a6ba2b0c8338b28902327c47888fd505023f92401cb2d196a01dc55247e789ae2df23d5d0a72c5212e23d4c51f201d107e20f90168f23026432b478d863653da3c2c9c900ce1e3c8218c388ed327f46d7418f861a063a3afc33d18791d3e04b92dc8e6b0b1412c83768df71c0c0554621804e188229bc6fb09cd13fe39a81130a6e0f74041842b009a173c06986bd1a8e23f4a6594fd0c1e096431980ed0c7a045caad8c6f09fd1cd642485368e43009c16245378e6a173c443874f0a6e1eac02683311c8a1cac39087692b6a0e5c013875f0c411da61608083018e4d8c31085e70ed114de3a7873504ba39142e788871ade0cc40268027289a1c9c31087230bce0eec3af95912abe14dc5bc96c90ed328047aa4537aa2622e429b95cf06451d7e06380a5014223d23a7c5cf110e391416b473586623914386416f89721f140d4816f01e91cbe6b8882d11851af624d831501a11aa61ab87df19e250da083c213020d19ee20e8682836f17cc2e8862f0a9606dc4f794ba845b020c01585990b4608b21a2d5670689187604c8d5e82db0d9c9f48c170b560bb4778801502da21cc416461b872a26e2308c611183a3aba308cebd1d963ab22f7c285015a35f20dbc5d1214e27140db454b856e429a0f8d275082217bc0f844f9985a315a1dbc74726361b5a0b8c24d02e1099e0ce826304cd0ce604c932f004e0264846432d865a0edc55887351712143c19c432d865a2d9c1db8ab10e6a13e45a9834f0cf90cb615e8b890ea60edc558873514be0cb42878b810d86144c36d861f16e50cb639a832d0c362e1a27cd73717110ede5c497370e6a2e241db8b670ea60864159861d09f22dcc28684f5170113e604b861f082e4b749728700876f2d4c39a832d170e020c52f821317125a145c081630d7a0edc5b9854b2e5613e45bf83ed28a6211c59a43b796a619ec5c4832d170e1cd40418a5f076e152c354432d857e009c39a8b67065a54ec1be89591711152e39a8b890a1a0ce6b428b80865b0cb45bf8b892eba009c3a787350db64b943618b810a1a143c5b98ab114f6025c2a5432d96ce2e243a78735004e0ce4308966f17020cb4287975d15622d4c33dd5a906962d12196c2c114be1cd45b38745042615f4a9d886310d24adc3c3941b13b60cb2308c7350e8a0b0452f821316e60adc59a878d0c222e0219cc2c114be1cd45b387450cf601c45c4975d16a62d9c39a929910061f9c013874f2cde2e0439783388e6b59f45c246a982be2dca30ec2bf170e020c52f861b908e0acc59a4611ad0a2e22304c0470966044445c9513014219e208dc5bb023515c601f8317128653043dc859113c5141e6058791033e2d0a245c7250e661fdc58f40fd89c61aa4770406580ca03f2224cea7083a3e72181ceab1d3e0a347524153826e571ca9692c8804f15c4013830308921844304861d0d1e186c160802b251a137c02787ed026e122c2478507261e054a245c3030c3a1844946868f056e122c7a540278606184430e868f004e0adc2b8928d1ba23d2a013c73506060b04347930f004d1d7691388b88e6b0c0c2b8825d0e3b137c38ad0971e0248a46e992368d1705c4a1789ed09b10c0e224861b0d160c0c30e87152cfa0e6a38ac7150d1e0adc2b8871d0917122c5f0471d8ab61292283c2c1005655ac70384572ad6141c0fa96c08e2b02d434584490c221874347861b05820adc12c8571057e0974443804d0fda04dca8d8715058220b47934715aaf230e45f595ef20721d1456393bd06fa0c9a345d0130ae2)))) (q (q (ReplayFast.packedGroup 6 0x7c456640178132005a1fdc41f2019005e2e8863f1ea2005c16c85b307f6529494683eb110e59f423a801506fa06540f88e2d159a0e5c20388011e9a184c2ee43fb8b66429c2e895751a3a0b6400b802b1ea217f402785ed12821bfc068815f07f61b442828257095e2bec43a839712e1141616c85d12aea005c68e85b30bfa17b44a08f5102be0fec36880d1009e429c01584af072e4a546ce860504b22c1a257c02b058a3d34461812d15f50fee7a880171a3a17442fe85b30bda057c068837d09be013c85382d9005618fc1fd8505085610b412f80af095d17f6b3e801700561744853957505b218fc2fe894102be189c1fd86cf0c9a5b8c0f88b17149a2c3c58a865f01be1d049ff832c8c9b0b642e8842d1c5a223409e8b4f11a2317a313c0171a3a1744aba85fd1282057c2d990a705b200ac368862704ae023c04489ed09ce38cc345462785b21744aba85fd1282347400b815f0da259f42d9924d231a48c4196969f2be518167a880171a3a1744aba894102be59f48c682d90da216cc01589c5214e10ecb4f8605058a097c05793b50ed1181695f94548bfb16cc00b832d2d3e038a2f6c167015516ce2e880171ea21c0c2d9815f0df516ce4438284802f1744853957501e216cc15e863f002e020c5d881f115ee17741c68ab0802f16cc00b83151bd9177658b8b0f15ee149458a40178ba2005c94645b3812a36921e7c0a52b690c0e18183cf051e0a2c774458d8046029446145859aa61cea2b9c5c90b8a490a2afc30f061a3f522acc5bd11a514ae648958b16590eae98f86c927310ea6b7a83a9075513ae55c835116e1136e6268aeb069e30aa129c5990b46094c68344cb85ee3c8a261c6c50c2a130a262c18f1da90bf617e804300763e4217ec2fd20ed071e21581c686bf13141af84c505263b12262c293006a110601d8ea683371d1c0cd844080bf062c02f4267a56e1fd413344ad8a564ea405394bc8953125423e85cd171d11f6317879088eb038c19643f58ab60fd21b1c19d06c5043e149825d08d6043c216841309be46d48e591c1238e3ccc2ec8856821f11f42358475021e50c4245c1110bdd11f623a846b021e02143ae8381009211ac26f8063003624ec0428475021e11d43f08f7f0fce3c3c2b98690821f0e040c580871252263408788a088d70974235447588ea0974722846b09be471c7bf91cb238241a479985bb1b3600ec6d6447588ea19dc21684310826471c8da91cb0bb216ec2fe888511021ef443c847d1ffe250c834447d89be470434c86b088eb02541ee8dd888d70c9c36c88dc889b24c44a143f78fbe0d5c1958de100163afa11dc23b29310e0e48283831d2242ba1c1c28d1e690c4665595d482370604213811a860f020c2c642ff830a0cac1aa87eb0fe21f7c3bc800722810bb63dc87b510f219242ee42dd8b920c34a438d5485a30c34a95423b902e1dec2d940558bce1882029c05300aa11d20f8d5c9082a3e120d2c1a50b3e187c0bb41a583e24c040f3874d034a17340159047053a0b4425f41f18b9a096498081e5129609743a6802b05660694343823b208e3ccc43a870905a22b6c2c2828509362684887827f1d81007e008801f003a542c46a40af857a0acc05785ed095902be159825904ae07c4a5d80af0b32166c32a85d104aa006c2358f8901a23bac27589c3095236ac73a8fb71f3a0fdc7c840af856607c412c82ed015e167c0e581b50e9a21d43848f3315b604f2057c2ed056607c4a5d825904ae08bc3a6839707261c0c37c83b909961c047d081ef0022253474782dd08fa02bc1f589c10d0213aa16ec2ff07d60b7217fc22f0e9a193c2da8bff214e0b72176c2b303e252ec12c8257045e1d3417683930e061be44a083b909963e84008894d0db20bfc32785b517fe429c21b42ff85b2257c36842ed84b2167c36c817683e3095c12c874d049a093c04f81f10b3618c43278e81070621b4208843b01a20a141c982dd251a22320f8c4ad045e5c1443a81f10df218cc2cf85d102ee3efc16e41f1845e21d4b82874d0882285419e85d103e210dc16eceeb0ce9072e18880f9013e156c38181a503960b7436c8c55057e4b6415984eb16fa2a445e38cb30c4e32d216ec4e101f22e3ca18806311b1072e0d286d901f21c0c2ad8311106a0b740e589c31efe3edc7c88f19060e4cda16ec5d10e3e39ba0e5c1cb056606945c780f9106a1c0c91393a10509072e0d2809f0db20c44381832717d5069607c88350ab61c0c2e680272065027e38183810dee027c328864d0e59027e0d280f90e060b740bb809f03963d5c17681a501f21c0c16e8177106a489c12b92c51409072e17680f90e060acc0e593e3106a0a12176c7031cde0b762ad86fd0dee428c245868c834b1c0c1c0822d05fe069422690a2834b156c0d2870301f213120d2c1a514061c0c2cf80f90b3a19447a682c5273e4c7c12f8733011a021c16e84db11b909b6011826d05d9136e9cc826d131d0b767a6939f0e664c7c0b4838103620c9c16e818d0fe6157a198c5cd0c410696116855b01f21c0c1c081a501560bfe34489b2834b187c851419396722efc7fa8bd281f303e4188870306fe069419886d90dfa13d437b82250d1a1b5c35f82c10c0a136c1c0860701d602b41938cf31aa20564a8093ee81f31bdc16081a50e060e0437e83310db2) (ReplayFast.packedGroup 6 0x47c48be88ff235609f48f985c9061a178c2f2833104b2097420990c91dda39740c291ea8bcb23c48f888ff235609f42f1825d11c9178e2f285e31281239647891f122fa41dc13e91f31dda35543dc87ef0f761de401a830d0b921734347826123d608940af81851b020964192835523b643241d6832b00ae451c6cf823301fe23843908735129256c213ec6d904f911367df881b216109f68be907723de0ae447f91ab23e60c3409e827d2192097c226887d110a0fdc3de91471b622392226d1f311e247c4864844d23d247bc2ed82b911fe46ac45b85ff0826236433b80630dfe1be41cb839511d6269c30984fb125d1c461fb889d290511368f7917d20ee0c3415c88ff23561134801831b228e0fdc388427da2fa47cc83b91ef04ae3bb418696590f6a19243dc88791bd647bc13e91ea91ff09fc83b476d8eda218247cd1f322fa41dc12e8eed1d0e3552478c28320ed239e0c2835491cb0c6c80148dd9d8a0a3c783434b86962abc8c845818afe1604391959891ab108c8c842ef85de0c8a469c17712d123461938323072252a2436d20922c248a491b90d705ee49123f5c7eb1c26557443647eb8db21faa446c08316fa2a4463a875d8eba32d2436c195029e564417584b08fd703bc30289f3061a564409e436983160634023808304ba0b140ab80c109620e6409683690f4e07fa258c6d9098a04f21a8c7470fd50d3e01384c1096206921a5c34b16822aa41a78b3c86970d44556834b15550d461a8834d16a1215e275813c88cb282c79240258b460094232897c9097161497a8d7c903f1ba4a084761a32e416c793828f014a3daa079c0230036004c16280f311861634058881f09461d82420c4b3189520d620e918490673ae4814482190963f3a3f8d2571e0d1fb62ad8cd88fd7089436b960103364c6a0e5c6eb072a26bc0e58708841f083c2898e408fcf1fb49464637a136490431b922c8f5700bc75b4243a3de43241218eec8f233f4478c82811fc50bee2ed82fa8f0b018c4d343758dd60dd202ac5cf085601523b6c6e70dca006497244c18e8e18e49c640a9815202c426047699dce471c21391c2852f0a5c8d341499a6e05223b0c7c51baa077464d475f883a208434146a986561aa43b6410781be197c083475d8e86084405c94d1071a4e6c4c3880700e2075c3d281c502760652357c6bf0d5d1d66b7f94cc8eab490c1e6c3cd051e3d4a39dcfa30eb11b3e3a9966e8bcf1714b1345758702368227cc01b1c4607ea221c5e70661064e2f28330801b020c1608723001a4d8409b82bd0e5a0df40c98ce92a763242188c2c117b5064e221872d0e464d8415e8083001a04dc39586cf06224c6c47395870a7613e415a8bc71796191c0c985750bee1cea188c2bd01060c4415a89c886231d54160872d11f60424041813706211d5615a8bc68e5b248407c89e48d9f1984041872326c20af4721800d026e0b0439586cf18aa32cc6328c9b2b0e277447d872c8d9f110c14d872326c20af4006872b0d9e4c6c47395870e4e1b243668083026e1cec12e862104b2173c45184d909d20c6c0b8864c8e771cec08889148e7732ac77584e106460cf412f46cf8886020c3919361057a390c0068137058218fc47d86cf0e5a0c464cd831120ea369446c472d815a00940c494d52c8d1b3e76d8c3888871c8c9b082bd001a0b04041852b056a3a5c3308ae31c8604dcad1863f0d9e4c6c2ad84428d9f04dc721893315c51b2e04182bd17d500365d8872d0d961b3c04187330e460af41d882b5001a1c9a396cbb10d9e279498d853b0ab60af427cc0831c860b0461c878f17d6019ca6692d1072a219427c879f26e11c9e04182c10f0a53322eec4e3091a35b22d9c6c30ea655921d0c3a10b661772262ced5098a540a38fc3b905891bf61ee87aa8df7168c65c46f79da2425c78092370a9a48a21ecc18f066a0f3417b83d8875750ac9cf434787560d1a34ac6d3209e0952348d5f72429164e2138b0c870b50a449540bf943a164c05f4363870a0d8a1fbc2f707ed1a2e353875e8ccb1b044194119854a04622c6c0130b19094e2d482528a8f02a42a344d380861992095c1e302550b8e01484d2803b007417144a183ca128205bc233016d0036327800c8d1315bc6444687882637ba328c6551375193620988f88c4f3384674460596ba3c322fec2db068117b62df8324899724044644335866a063c2658f388bbb02e453845b381860e822aac0bd0186298a282d371256226221fec55b07f912be374855113010e762aa84a4850f59f41ce828715ee2c54196838d12d654ec29f839b160a2c4c3618966873b057c58c4287895e2c5c15e8a4d065a5a3406880b905662b0433093d927ce2bb43c18393256e4b647bf839d25a62c5429d828713ad0e762578b17057a0acc526968d25b22b0405c8b15073a1e6c31f852115d912be01386d9163111d605c832c883f5524140952e87530cb423a82bf056e0b041d4841e88eb009c00b875529de1a5220fca9318fa330c5e580b90e8a0e349de4407a65e42321d4c6d90c3e59f43a384070db2529c81581951f960054a5185cf002e1b5c27a86bf0d8a2c148c883a906461c7c17783672c79101e36c8fcb002a40ac2e78753080e0894191871f1ece15ac50444078ea61b64a53902b032a3f2c00a84f5044a3d9c58288ef11e2)) (q (ReplayFast.packedGroup 6 0x175c3b78649000e0d62014c5bb06360bc412b80b10052180c35d88811dae21e43e140b19db20bb4b2c402984ae0bc435e9339114e1ef4b2c844111c500267849241213e466401a81850d7659642df83250bae1eec3da87790c9201fc003d66d0b11000608d80250052000486d90df205216ec00390bf0db20c3409e825f063642f434d800921ba0bb40f58237299e00ec2168e451e7d002600090df004a1b6481490bf061a04f418d90bd0d36097c003830d004a436c0f5828f299e047479f40078002009486d90df205242fc36c830d027a0c6c26f830d084e3b34209816f007601bc79f4001804a001c00080b104be00246088d2d08d1002618d82f1183e06e400486990d36071a004c6b50bb608a444e88a7113e0d5c3de864913a217fc004803b0f821ec414d82650c46190c88f92f51f6906e682d8711209902c6003800109be06e41219095213a1a6405888b7110221e493240b18372090c000909d000e176c11480250836109c8428ec500c6137c84a804f0c123cbc25884e1131e42642c78289211e02c481d42438372000401286d9027a097c186860919f106e60278001182211a4223882c8357018c4c74001800e009427086d904be124400084df027a18243cc81b9247a488c9178fb70a3e11ec65f840107ba02b40d589d50cf21cea0dcc1b90f9220fc121830d212a42648478f2f0d32147c04e847b197e112c26483dd095613bc2788e1b2109090e8c7919323163dac34c851f013a11ec65f844b09920f7425584ef09e2386c8c241b9913a090c0dc918e84870c3484a81b98d324952000c4e105e20c6c000923d22c6464c2dd871080030c6c17885db0372459c826913104860d5c13e8413012a5304b4f800084fb137c722800102dd090e2dd889d1b36071e26f915e83730bc40dc909f233216fc19581c70f6608dc01d86bd1f6d071e3ef969b048506e62dd9483113a20fc1fb84df231e4e5c8c54007804a426c92085c9232a06e4186831b22ca520c195889d114e1f7c3de80071a8106e692091950db23862000c00100762ef475f4029a46e046c012802906361b648c88e19212d00a608d802909be00948c8886d04be0476216806f8222272a014c11b004a12c408d909705e20094014800100763dac79f8f5d1f660cac00382cd1d7d00a68b082f10b9208dc3d980252466435c1fb9190804b0094178831b09fe097401490d723223c0491b9161212e146c1958d6b024a137c914402984ba00a4037805509be0d7c08e816f20b640a48269095030a0d520b7c5c912ba08da08eced91d9a3b5c76284031dfd01be0378ed91d9a3b5c77a8ec51d4e0cac01d949d03723502037c51b00de416c814904d1af60bfa037c5c9046e1eec3bc806f217e3604867406f8b9208dc3dc87ef10f21eec3bc806f030a3604693915280df1724a419130805309748cc8f0921be459c0c2827d0d51009602784df005213840a7825d02de009402a971f0e8e23a2012c04f09be00a4270825d02de3da40a78583004e020c015817900de047486b91911e0248dc9188057004a1e340e3841328ee425a012c0830056173c11a971f045a009431083dd13f90476014825d1ed2020c015814f009e137c270816f004e173c08e8235012205a41d583670e690476014825d010600ac02784df09c205bc01381790f1a1a5c08e8ecd1dfe3bd41658413038f3f2c1a88fee823b071c169837b083a04721bdd21105ba421208ec11d21be0b7481442d3a45e0b7484a41c7a17e463c41a9185023b13c42f0811d0ebd05be2c18179263e0b4c0b781c71db220d41bd41c7838e3b3485e90cf21aa10741ea41c7838e3bfc903922f22be107417b82fe838f071c1aa8ed722a6107428c881d0cf5071e7849167076648420b7c0830056015421581c72c0208947e5816f08aa1abc00c435586560bdc2d388ab06a90b4e86b9191245248dc918916105ee0cac1698be70a7e2cf21bdd0bf2322463c8988713230900a625980292c7a00a426f85cf06f6057c30696011a2e4c4497b83670d5d0dee027813d02b736742624029804e173c2f180d5098a00a44ef8f51147e0f747f74029809e048c2e7813d02be0894b008fcb06f6056c1de80291dbe255a2eac4e10e1916de0ab80c084fb0494121c4df245d046e17791f120ee179413e910920ee046c1788243235605b48a382f522f9090e2db907682371754776824323e6156c13e9109014a23948f790771c06400c08d91ea848709f488485d520ee23948f78eed2cb21ecc1ab82430c760294177849f1c06400c8f982f922f9090e472827d22124bd43e382428bab09f4070910884870a6c12142efa0ee0bbc8d5899911ca09f488480ad288e158c0e442efa2fa0bbc45488e520ee09f488480ad057217546d8823720064c3c17e45d584fa44241778367228e23c48be88a9027a0e4447291ef05721ecc3da864911fe19dc47c85d50bfd23fe8be827d221202b447291ef058a47cc15283f7219122a613e910920ee0c1417a91ab06ce451a177c8f111ca47bc83b917d04fa44240d58631015a5a0c9f192f70932388c4548b5f05fa07243e290c905de0c348f942ef8046006c09e8cdf08262364913840d1f0619e42d282ee91f318c433b8ddf056e162400d92d70826103446c48f18db2239683b91f322fa0c3447c45e5851e3e4213ed07711e2) (q (ReplayFast.packedGroup 6 0x3f9c082855d27da0794a7383550e461cac4d3825f0152173c0c9922701e505ee12388a302d2539410d873302f6004c3f9855c82f75394399824702d217f445188b302f6233a0b2c375048e26dca72931f0e661b2413683a5196505560828bc702aa22344db415582aa0dd4123816506fa265a0b2c375056a3f9c12392c50ade04dc1d784ed0ade15f4a9d816510ca21a45428af5189a1e7c3c389fa82f709ec424825e82ab2234082c37b02aa04141d780dd18ea261c5be415585822a42082c58705823c3c63a89b7004e026416083751522041415b9287178e32846c794d30cc61e0c3c492b702f6177c11c834305b63172082c2c1152205541d78cb3026e04141bdc2b7178d0556013809902aa19a4846415582aa0dd65be8c7518aa020c548837501ba2f1c15b875c86eb31d462a808315220dd41d7898686eb5d2c62a4355848e3d6a021d05b232a46148c9918b008611cc4d14339abaa1ca477a841b1e090c26209941701660fec75942ed88262dd408d42e398aa217216ec44304bd0b3616682e285a7286453c42cd85ba391419182cd05a602b407c825d1bda04f415e96010dea2182169c68f05ba391419182cd00560b4cb0082250e8e1994303819b09ea18bc6d283a1035206544fb8faf08922b2a169c2dd1c8a0c8c1669577032625043f482d303e2038c0ca8aa885bb0c8c166863f04b60b74171842b08625b8c37e967d03e22b5c5238acf15aa1d0432f80df27fe2aa2171c32309610b76191868f09610b4e191825d09610b36aa282f3000f0f4400342cb857a31ca155c15f04a90a262e485e684fb1384149819484cb46548c2841b232109561e880b283c306740f042519206425a124c3d10331090e618953b187d072e67e8083254e072c12e828701ea061448a41eb9d8207a625a811a8397020c95381cb03d2330c1cd953b18f907a60e592a719fa23640418287171e55042d780f102aa1114289891483974a9c25e821f11b2020c5c7946711fa1d6470d41c7956a38fc57f41c386fa0dd44d741c1871a215a0dcc137232106de7e68968832f1d1c0e541919db62724400930482df588c33f415b9b362114266414f8646424c5d989e6821f046c01480b30baa040612d84e112de0f7419c80aa816700a408d804f89c21c34722804f23963edc145909e809f1c3402785d107d6123423884df1c8a02cc8e1919124623ebc914921b0612070c28f854910b2217c3e488a51b22162c6cd40b38e1a013c2e883eb091a11c426f8e450166040436c814f021e47148e091bb0ed2147c2ee8cae829f053c18486b3113a229444f883f10be19240ad8f3f1f663ec47d38fad0b7649ac28f8699099214342a2415b86121acc452885f0516056a0a7d173232646548c78f6b231616ec34c81c30a3e1ac442d854882031c3402785d107d6123423884df1c8a0974080816f1e66053a0b7c3090d662294453885f0f7a056c6aa828b1d4d056e84a9099211e3e3442a4153821e137c080412384be16140708d7c823b1614a6c8d7c8167137c79980090166095c2db8101023a048c0a7ced920b646642a6918e8247048c7849241030a164a091c1231d8a0a2c1468ea71c8a3c1a091c185161a109c9168dd32135047691b919124523c046e9909682033b9c83491732396374c8e040078002001c8c884df04ae1c5207ac8dd1d4d02c66bf85d91a36483a014c00104ae046c00080070e3a4642003c00904ae001c209802909be138407a813d0636040405885811f49040609e822f020205c45174101882604f408e822f009e138426f8151145e24e4128824912761b440a992cb2d925a7484340b189be001c01480f5027a013c20980b309c20c6c08e80b107d6048c26b8e13026e27cc3028d7b296e4b2c9e887e70afe08743c795ef02de1cfc06f803528160402058c4130166006c2cc85d104aa072415a83e70161048e209822f009e0fac09185a30be626f2091c413045e16d42318edf2ad50476117804f0b4a16ac2ce83eb09be1384825857f026e55c4363956b0f6e3a540e040f5809e0bc40ad4029800e104c00480290167173c2f48620805300a4209825709be055c6ed813d13e635ec18686048053104c12b824b0052091c3f540298b9e1882004c2590db1001e014806d09be013c00386d90c3e06446ea8fcb08ae32da003c0290be601b426f84e1000e08bc0278009196e103c20684b72636259c1718e0708165a94b1e40098052015426f800704ae0f74004926d29760ad40e480b181a258f2004c04f045e138426f802900da17cc1f180b307ba015400480b1000e34dc203951913fa191c91d40b38dda25fa058c4e12d6900a600484df09c2001c12b82590db25ad421d81372636140a004c00704ae137c2708259001200a498d92e28053053c02789390be601b436c84e10b064b74117840f26521bec1f183dd032e16d44fe8697247a3c0c8c982dd213100262c192dd2e9a1b6421d8cb319523dec4218688800f095c02784e1000e137c12c84b10db204b40048491196e1e640498caf19523dec6ce85830f5d002626f85d1045e013c21d825b036e24e41ee861d01a23f0c09180b3055603d40f4400784b20c6c178863f04ae0df40048007213646548b28f050d360b72003c31b05e218fc12b837d0b7600a482d8d0b209a3b140c2948303d61d8c03f88a7113e) (ReplayFast.packedGroup 6 0xb0415a82b7109609dc0418191072a14aa15bd63d056a166c425815305823c9c08880830ba60f440e0c029082a2cb20a9c2c1056a16842cd85990106173c12e85cd0c2e09640a9819101e614ac3c781c12a3658f4089810b056e542c20781d0857f542c32642b79146031c0648dc112aa07fc2fe8723121507061be900116f2128c0e541918ec209e479341539092212a0a7c37f042a020c0a78c931db60ad45e0414f86fe15bc0418153026e259c0a74153842a020ca9d867d03820ad40c8414f8ade020c017896b29a214fc403886b13fe236c593414187021db2091c0a9136d047e5b68a61173608440b740b18056017c05841058432285a05fc3670ac902c602383a680db0dc43df405b829e0c9a018c03101320b0402d82b71afe0afc390405b80da00c41608099004e41042b183cf00b501b6058806d0062026412c923f21360a348e340b18062026412c8d7e80db00c404c82c104ae009c15b923f2082426c8ca8f05292e4c3c2e28367202e45940bf811f135100ee247811a80630adc04c806d2c7a01b4018803b058202c445e8283013216141e8803100760b0433b80290dc202fa058c0b100da00c401d80990582046c141846901a211c451c90f6817f3f8c890911b222a189423c852e8163104c03680b107a202cc018809907ca11a417c8f268163104c01885f70132046c46c8425017e048c05840bf8236108416080d108e23732058ce35061a3b62036c5f700da02646c784e525e901b6018803b00830a3c17e403180820e74762837b016202fc0148fd100820bf41ce8ec50062026460f867720b605fc0368601184e220c3ca877900fa002c05c8963028101b605f8041073a3b1433b82fd0062026460f80b100523f4482d817f0dde40a415b82c10bb2421403688af032a4ba205fc041073a3b1417e8099183e19dcb77842511360e9440740b1808202646be4041813202c407085850162054c0208fd10c1200a4178831b020a427c6858e48816317dc0a980411fa2416c33b8ec5017e00a41e88105006e268c058805a817f01047e8809905824c3c2c24041817e0b0402086e1023501061d481530cee01041e5847107450ea61d983a902350ece05f82c10dc10ea682d82c11a460f442fb8ec50cee054c09d80330132307c0bf86ef2052268c058c0b121090e8e12b83a2817f42640a9803b0132307c1608677017e046c45e83a9211d02fe84f813b008238b405f43a98c4a11e43258889074b19242c4415382a63b141bdc427212d054e2fb8413074a0264091d73d211904161e8803b01320b0466d88d708fd00ee04c909d013248d401d811b0b7e19dc0828f07232e1f5444287bd2cb20ebc182802902a5041604c803b0b7e17dc33b8257232e43742ed85ff110a1ef41d78029024500ee2fb80991b1e19dc1e8803b06f637dc91a84212bae40642c48885057e1ef40828d73087a0bc4304437b8132465a01dc02707a20e7404c82fd00b62e3c1479197007602c621e83a88077026417e828f247e00ec15b8677016258f41bd83d68753026415f8fbf2d6204121cec02707390e8eb999028873b026433b82fd073a104c1d180b304ae35fc41982290bb6307c1d485ff056e0264b1e900105fa0e346be887d110a19243e487bd075e0a3c84783c50c4a2f7443884ab198e0d9c68543a9813235fc60f85db05fa02641c686770bfe22143de83a9075f42746d8901887530bf414783a5a10a106c84b43a3873a02646bf8421212e0264684439d873a0adc04c82fd2c7a35f46bf838d2002095c91088330052176c1d18ea0873b02646c782b70cee0bf41ce8d7d1afe0e348008257106608a42ed89c7023600a41d483a3213a423c2dc83c50c4a5b8443e87b10d2e0afc1d296af07ba04121d2c7250a2e1b6c1ef81048747026433b85bf051e132c80c439d813258f21cdc5db04ae40a21c6cf65232d0dee800922085fb0bf47b5826d1f5e3cbc75384232e8a3eda17ecfaf04ba3ecc17e82571e7d0bf613683d105fa1562136c26d1e323edc79789431f3e3a1a136c0291f2202cc0808d7c8327020c015819319322dec1c68cb126ba14ec1a841939962194c5bd40a98026041422780a882f70b6c1ca831c8153004c0544165874603a49f987d908b102a65868c75041a0414adf80f3178e0dd45be80a9071a53449ee88070c8e21ac64d93d1196654cc4b58137261227fa079c105196902a65488bc7185e2df202ec1372c8d004e0798375048e0a6c0aa8cb3002602a40b2805d0e66434a009c37500260a6c0aa8cb302120b6c0b88a2f00b9059614d815506ea03cc42480131966091c13d80a928aa01740fa8df480270a6c0aa8013196503ce1ba816501e6091c45182b504be017c02394e70bfa1e9c399945504f62d7c33c922682cb0dd412388a3056a0a6c0aa85a30b3619b413880f304be017c0238cb3068217f4461831b1c46402a079c29b02aa017465940a986ea0a6c0098109048e212413d831f064e117c2e688a11ad2012c395893c80bb0dd4123829b002604240bd82b5015203cc12f95110092148ca14817100ba1ccc16d94551c464bdc13d859b073a0faa079c2470536042442485cf1a0e3c4c22f40a986ea091c451956f1fce395a009c375021205540b2817b056a091c913801304be55dca77401386ea091c15a817b244e09c400d80131146))))) (q (q (q (ReplayFast.packedGroup 6 0x20c09b89932c8d010615a8111012a020ca8d81370b5e4004b23400d801a020c5d882bd0152390c088809505820104571852b05fa095c15a951b1d2e04dc4898eda80830bc4006832901062ec415e80a91c86010408883d1012a097400080b300720bf412b817b2a3604dc919909721ae17e42fd8237260a1ecc3dc83570fde09041a9828f1edd00360548083057a044404a8beb0bde0ad402d800d125d016e1e880b300b658f2054c111011500f601e8293007a010604a82bd0222020c091808a807b00f40208315015a11b2020c03d1e0e01047828f0901523acc2b88ec481530f440148ee7051a3b12021d3d11585010601e8f071d8a010476c8ec51e120c342e782bd0106013427f804307d626141fa89b68087187c09e403d857a010c01e8083056a02a476c8add0d96187c7c440a9856a010c01e800101063b6405486471e0e096c0568c551da603e40cb8f032d92136c58482630a862cca054c043007a0bc405b811a8117022c17e403d8916025408882fd04ba046c12b82b5057a00f4045c08b071900f601e808315ba0bc40774043808602a4245811b012a044417e803d04ba0bc415a8257057a03be07780f39aea40a417d909a81df00040418483018603bc9ac8b6481df2ccc1be8f6f16c902a608d804301520bc405b8ee70002191c783825b015a0dfc4008b5a8153000407786471e0e096c76c962b125e1b1405440ef85e202de6ba8ec48087046c0008043016e03bc12d8f070c8e3b647628d7501ea021417a816d1dad03be15e80ef01063b644db80ad1da63b1423682810966044c38184ad1d6659cc1cc830b0d0a141a077c00101063c1c3238ed91d8a03d46ba84b306163aca05bc2bd012a09740218083016e416c85189b6816f025415a811105fa0df40008083051e02dc5658bfb11962e9205bc115021a020c4058e2c811702b4b27404389163b147738ed902360c145ba400180020974077400185820af40218083011637a4000825b015a03bc30a8259016e593cadc846d12960614a8b80f320ad02de0458043058203bc112800104b6020c18a887301e202dc585814b2d0a5b3205bc08b00860b040778225000221cc07883150236096c6f482bd016e144c0a584231f06415c76c40b78582022c000804304b637a4658850f2d0a329a000c0430db2000431c80428003010c0458de90582020c05b80ef00022c2c59480f38a1a5a14590400180860b04b00825906fa37a415e808303e2000407985130a22108c6468cdd1db23ea462340f398e632c49ae853b010103be36c8042816f010c15a861f0876097c9729541141e52ea045c08b05820af402191911bd23d5484b96472232096c18a827f0832046c8e184a90e06486c91895f51799022e15a808b292e0d6c05680430db2464491b90971e0248d412c828d1aaa435c8e187b300ae0d9c1ab87df05764582045c0ad122902166928f0680870af402181530582020c042852b0f1e04cc04580f3016e0ad407794a50ab62f82077c2b52c7a400411882fd05e203fcadc8fb92ac6212478b8f8310fe0a3c07740b785820444443804d212251340638951070a28dc7dc87330d9a2124b318338811704cc1e88083058202143c7852b00860ad40ba824d011600a40b281130216013419182db05be02da0b2c15302ea08bc16082b50266010cb1e9001010602143c7852b012a56e4ab18f1701ea0f44126808b00520c4484987bf165a3354635820102fa2e7c0ce816482eb025409983d10582020c042852b0086097c27f81c11af904ce04182c1010a1e3c0218153026603cc0ba825904ae2e3a0bac2b50582546c0ba944d04be252cadc8dc1057d05d612e811111b258f480085ae82670b04021811b0492020c042852b05e20ad420980951b6604ac0998ec5050635d47699001255904ce08d869f2052427c11d9096825703fc745408b8bde1614089810b292e1f8c2b4831c810b010c15a80ff232e022c76c8085082604cc08d8761071a3c9c0c8905b1e560bf480085a3051a03c4089810b1c7245cc6b3812b122242fc36981751fad04ce04284130086022c76c9197056a03fc1e8838d0ec23c9c0c8905b05fa09d42d1828d0226042c026917306ce00a40958feb1362554485f40858086022c0429197056a0e343b08f270322416c17e827516f2168c14681130216013412f89b106da45ca045c11119f9021608d8043056a3b6401b838d0ec23c9c17e8f2b20022de40788e39232a570412f8fbf13464612021c2c10106096c056808521ee416cb27827f062a04448b9811b11f612b438195c104be462c8c98043089a11cc41290e8810b096c0a982c1010614ac3c780f301da09dc2f788fb056e0f448538703016603c41668f8304660b7c19c80ad04b65294086811501160214a12813309cd0ade160825b02a6020c3c780f30a5603b413b85ef11f60bf4056841f056e236412b808b010a16a468e8f831146287a13bc25b05820c54088810b289a09dc12c83131b82252a13bc25f095a27020a9c599010603fc15a815304ee096c05685d102360adc088825f05f246648ca905b1db243dcae089a5144a09fc7f9918522e6209485842f98222097c2e880ad04b6166416080830a561e3c079824d1bae2364254840f1f0603c4aa58a12856f0b0404182fd2c9e1e3c07988d9083e5bfca5742778b36) (ReplayFast.packedGroup 6 0xad402180330236022c07f822f04b20ae400f803d02fe00dc020804d00b2012c094802d00a201a4a7084711475016607f901700b24032026c083011600cc15a8259003e0af40068041086e048c00d809c80830964019800d087a0ad4a5d81130086022c0068e130c52105200fc1130216104c46c801f2162031c0648040803f236400f94ba8087022c15e804300660034041843d171e1b6409140438582010c17e82bd056a17dc019808b0002020c5d88e430bde01341be806d00f2198455e8aa7037e209a03cce43038e4a2c725404d80f20bc402185ef06fa0c6c02640799762022c04180010bee0ad415e807f135a13140968f331ec20df412c800d008656e41608e432c7a4eb412d85cd11f61bfc0b7894b09ea23bc57f8af504e61964720404380b6010c15e82b50bee0004041807900ff2b2455d8aa90cc2574a03cc72d057a0ad4019808b0002020c19380ed176201e42c2863f04b6173407c81410246053c13b8c3880f3012c05686b901a5010e02d808306fa010c412804d857a0ad412c85f70066046c0458001001a020c0268abd155a19845d88e4315fe1f9472084b51d8a427c11d9028809b0af40458083009a081c72193611bd21c8c1a18066809b0af415a808b0002020c0b790670c7e191c084828701520fd44e4404386fa016c08980b5057a17dc019811b01160004006808305822134021863f04b623ec381867f2ce622443e882990b960c94721816e8087022c036805b04b200cc08d8001001a066402680431d8a3c1c32387648087016c2fb80330236108c021909d00f2490a021c2bd056a00040418647050e01fca9d80430002020c05b906680ff0af415a800101062af433093d111162bfa026c001001a03fc01e812b0c8e4eba019c04d00660254045807f00db09644d6806c80ff022c019804d00fe0ad415e80c505fa17dc0008083051e0a04145867f113220240778abd29a22a9a077c0010cfe223c95b82fd001a020c33082a101ae074c6f3816f15fe2ab40df935a818b0c2c2fb800101060c5427f857315922aec6d883f10f7622643ca880929a2051203fc08b213e02544d6800d1d8a00cc07f8259205234ec6e5877680f303fc2e4866e80db003407f8eb31fa23f6c80d80570d250136006808b012a1052019c0950116003420a80328083251c49c4033856a0254041806d00660bf402082852c7a1c0c199804d154d010601982fd00da003412f8239057a025400080832c7a18fc142837d0e060ccc0208aad009b06fc3c840418cc21d0c34e9630806701b415e82b5012a022c02094cb0065010618a800d01062af41f280852082013484e8041084e3d52026c315010616141be800d010a0004323828727a22b0ca9d842707ba2afa019c31500da003412f8239012a022c0008661009a1ffc95b8e09053e0a8c072800d0066000407f83e5010a410403c8c1f0ee21dcc3e487b5075e232432394c9211d01360008661062a013403682bd001a097c04a808b018a1f6c95b886b111e01fa062c0010cc2044c0858239001a00cc04180ff1c120a8c0e980e50b0a0214820857906fa01e460f93830ee62be457487b501e2577c61b83af1272191c063828680ff0c5403682bd0002020c2c2837d00fe2ab49c195db050e02de9e88e4280ff01b418a9041012a0f9408982bd001a062412f82b50002020ca68807f00d22c0c04ec7470be101fe18a800d010a013400080831bf6540438c96c903762bfc3a0857d0a7e109c57e8af50aa62c0a036c00d04be08e415e82b5012a022c000808304c202b445f807f0cc20a7c3ed92b710d620ec3ff888f013a01340858113014a4bd4a4b85a3136207b4036836d2a8a0c7455494d115910276006803305fa02dc04e8fd1051e406204ec0010cc2027484e923f2c3e0c2c2f6409d85fa000404180ff051e426c8478ea1013a0a1c252853b01de0314a68898927a22bfa077c77d0efe1f243b98bdd115a4f1205bc00d11b901fe006825f117e02b415e82b5012a022c0418abd016e56e46f682fd0bde35fc07a836f06fa02b4041807f084e54ec5638ac30ea2087c31a868d0e0101fe60f800d006603fc03f87750ee61e043da80ef075e0a3c7e840ef810603fc40c908f1d42027414380c527a206fc9ae8ac2816f003412f82b5012a020c026810b0226029497a94970b4626c40f6806d06da551418e8aba815300346e08340812b0f44087408b801a3b6482d8095011602a48ca8427232102a60068ed920b6025404588d50151016e041805a8153003476c905b012a022c2098259217e015c07f80b31c5a07c46cf40958b924662045d05b011645cc146827f232e02b487b408b812a42fc12c91950116416c0068ed9015238b40068ed920b6022c04a90bf04b24654054803501fe08dc3dd877903e201fa054c083005242b42594095a0b6003476c808301fe56ac045805b85e212cc716404181fe206401e401f801a104c02d80950152087c15a82bd062621247d4804125ea0744006801f2919010620982b506260102054c41300b602541898849001a020c15a8fa9026e193400d82791ea90256362942900b600347d4864c80b72e3c006c29317620032020c5ef2c7a0df480081ca801b02a412b8083001a025412e82bd0246236408a8111056a01041d886cb0e4e17bc076839500b6194472d963c80b7)) (q (ReplayFast.packedGroup 6 0xafc6af843d0866018c047829913fa0cca108c0990cae18bcaba8d1d05b20c4c97788d90d0e2e3cb31881b0f8a095ca8d817503ce4c041c9839705d212c2087c6bd07a2043c13682111c5a59541a1421187a209b408785d109ce0844a36973708fa1b0c2cb82cc84230d8c00b402d894200b20adc8b503ae348209cc6550481048604b929480770654155843880730bd412e8039007e04ec7168e451d0e274201cc13b1c5a00c482d909f04ba426c00286b3114e227c3b7864904ae40a445b8595209a04e484b841b030642141ac94d50eb60eb4050882302e9001671680050072426484f9095213616ec6cd83c70d32048444e88a5113e056c3ca88150c92147428f88bb211e0bf46cc909d04ae40a411485db0bfe1ec4320862309ee00ec9524039800a18dc002803f1c5a224c3dd8795007248bc8cc8c45246d00e601f8e8711250016716901b202a405c8088fd10b76366c44e88a7107e1ef444994b5000a00e408d84cd29961ea203fc21100fd0e3642684d31041000600094f2805b0004016411f8002047a058c00101610d5600088f4805700ac1aa42d380020b4a08ec00102390e0600088d286ff0004a88435180560d421bdc0010e75080e000820286e3000438f419b8056066a1b7c02b09850d8e000855486b700ac1fe435380020f3a190c001064107f601581fc868700041d0433980021cba194c0010e69069600081a4863b000439043158002200a188c0010a450c2e015853880cb0004032405f8002017a067c001019d0c1600089f483b300ac0ec42fb8056283217cc0010ce9045e015811681d700ac07542f580021b8216fc0011e990b6e00094308363000401581b085970004ada42c58002420a0a6c02b02990b0601589be857f00ac4e242bd8002421a15dc02b0ca10ae6015905c856f000478742b58056181a151c02b13050a6601589ea852f00ac6834177800205da055c00101550a360008faa851700047d142818056287a13fc02b189109de0158a2e84e700044e14261800235c20dec0010379096e0008500846b00ac11a424980024bb2120c02b1c0908e60158a14846700ac493423180562772117c02b11c1088e00088d6819b00040664019805600620d3c02b034d087e015860a842f000430942078056254a100c00114b5078600095e883bf0004afc41d3800257ba0e8c0012a25072e0009514838f000491341c1800222e20dfc02b125106d60158566832f00ac48b419380024c3a0c8c00125d10626000931482fb00ac319417b80562422065c0010195034600080d082eb000416241658002088a0a9c00114a5053e0008a66829700044794141800223da099c00114d504ae0008a6c8253000453b412380022a0a08ac0011491044e01585b482230004532410d80022a62085c001152d04260008a8681ff000455140f9800229f2078c001154103be0008a9281db000453940d3800229e2064c00114fd031e0008a90818b000452240bb800229a205bc00114e102b60008a5681530004528409d8002295204ac0011485022e0008a5881070004531407f8002298203dc001150101e60008aa480db0004525406980022a2202dc001151501660008a9c80a3000453a404d8002293a021c001153d00ae000802a80830a5c831403d873e078200fc031003d00de1e092ff0b8500ce8d38301227100b611186de803f007c019802d06fe1c340d281b51969007e01b8a8f09fa0104607967d196200dc547801f195a2dec1be92670f461e1ca0d8c9f0f3a21443fa8033007a0864b2b893518b61b8c975853d06c64a4c3e78261178a30ec163843f24ea16c2020c397006500f60198397007a00dc291801f195a2dec1be967d196202d4933879f10ca2c2c1049657005a303ca76813f1d6a3fcc0c28576807b00dc547801f2cfa595c01684fd1f6100de15e803380022a3cb3e8cb118e61d1400f8cad16f6595c0cf8d58805b00b4547855b19322decb3e8cb1003e32b40618737059500b65bd855b1932008607f80bb01a20bf200fd67d004231cc00f80ff095e303c27e802d03da078c17e81bd1c5900b62a8802118e64db400f84fd0e9a1ba407f870503be0bf2010c021075a26aa010ccb12a764d7429d802116f60fbc64c84531ada133c65386270a1e064c58540219962007c1098745076a201c3c48c9f09fa506a00fc001151d0036146828b1f2d0006019811b003e000425a800d0086022c7628185212d000600082fd0066046c24180210116010c0068f07030a38f2010c03302360b0400082fd090211c400f800d01f21a0494f8216803f022c021801f030a425c045830d0086007c0c29236803f00340458ec5061a3c22000c08b001a0084762800105e20c2c2238eb280030004010800d005a3b12000c00d0042007c07c8f070c8e0002010c04301160614010402d806607a2010c01f008600cc08d800d03e2425c223804b05e258cc90d84b501f25cba00fc00d003e097c02d80210066046c00682c11d8a3c0c25a84710fe211cc94f8efa8043007c02d80210066046c2119231003e016c01080330236108c91b800d003e097c02d80330236008401b802d1ae61eec40a842305821704238847320a24a7c90d402d80660034a8640218066046c07f803d006e00b402b807b0ef61dcc40b87b51ae6008484f402d96ea40a200fc1130216) (q (ReplayFast.packedGroup 6 0x193c32a80890182026401e8c9100fe016604c8069076a201c4358017173e035402c972701e1035605c898701be333439b8cd080d31d14674403d86fa00541cb85f700fe01ac32786550112030431f803d02de56a423b403d80d6193c32a801501320e5c0ba85e3022655bc2fb839506fa18fc33f816f112e21aca998b6d1902314c6428c3300d2037c0b1803c811301ac04c80d480ff026431f80cd042a047a024c0992b52057c0bb401780fe005c02480150dd2026443095a902ed012600b806b01321ba437f80e1002a0e5c0ba938f00924ca42f584110112097a024c4330876152c0248089034e2332070c01501320e5c0ba806b0c9e207c1ca827b04b2005c08b807f01c213543748535267a0aba070c07f00d60c6c35694628183187c120401780d6030404c801701ab0ae447d40178182173403f80170c1a059a00bc00500d611c404c8443034a05d400a82f1064e02cc027885d002e004a060c0c1095e0052060c06b0caa193c06082410dd202640ba800500fe11c412f8e1305be0c1412589cf1282044c00a85310a6a1a9c178832300521234645941705c5030604c800500d6207c327813904be384c16f82bd002a0c9c09d814d061231540dc407f8a9e01aa012c21500fe0c82011c0d1021d005e25a8ec0802b005400b967d00d611c4011841301aa096407080c1004a0b32070d67d002e008c06a825900d611c400a815f013205dcb7184130202030206ac25d002d027e00a84c48047005c0118443002a59f4035809f04b2001423881dd0183131408d845d1aea413484b909f1d8a0bfc814409f87a202cc166409383520772011d67d2c0201ac112819a80334b7437a40178962005604980170032005417585a50e96008c477821b055a1a52049c0170032005417586a705ce02640358ef9060a250412c80c080bf0014198825e802f005c011c019002a0bac02f92890045017e04c82d8802f006400a82eb0132005c10d938105b1005e00c801505d616940358017000a097c15c8330802f01ac00c92890ab64e8a00ac01500be005c238968f1d05005e096801925123a0c00b849709cd017eb3e806b025a00649448b2280bb25ec60e8fd2803359f4035805d003219543278113049e38ac0f281310a4d006600c805d024259f403586ad0047156c011405d803259f4035809905be05d402f80972dc64b749cf8169045a17d41a386c900ba277c379405f813259f40ba806b02be05dc02ec39905ca1bac32a864f04621bfc3c58112803300643a5809f0afd008e27180d509cd0066002802300ba18c4959968302da097c1728f33003204f202ec00500ba4a54035849d09363d9c02f825f171e0934049905310ea597a049c0932b8e06e484b92372e8a47aa02fc05d1ece001494a8099088623ec3fd95c70ded01760358495093a126c04c81751fce3cb2011c06b0572001402e805f00460acc07040238c62026413c801b00461502070c6312662001404c817503923fbca7b8c3d032a059202fc05d0c62001404c805f02ea3a1416f81c90b9a110c11a95c71d6d017e04c82b3126e0694060405d800a01ac04c805f1fde1b9435386ad0ab6097c02e80e1058a0c1415e894101c64b740ca8379284d038e0b2899f0c5a0fa427140e1856621d46de405d800a026402f8fef04be1ab416f926d252a017202fc06b00be03842cf855b203a20f451a81371aa1038602f806b013205d432a855b203a145449087a080bf001403580991de223ec12f805f058a0e6416f830506aa1bac37f82bb13b1017e03583b907760acc355824f067a1fdc32a81128057018c16d4005805601ac04c86550ab6193c37f86f901d6017c07087cb072a0da419185ad29520012070c06b0ab60d4409e8e2d04aa026401586ff00d61be407580e10962156c1a880e329aa0bf423782b720de3e0c46c40e181c200ac37c86ff00d6193c32a94530ce6018c16040e381c2017c04c802b0dfe01ac37c80eb0c9e195400d825705660da407988eb0ce60b02070c06b00be026401586f902ea1f2c37f80eb06e224d432a864f04ae08d4070942709610386035855b013205d402f87cb01c1017e015809900be05d41cb837b00d6156c070c3511c5a04f202fc02b0516071c02f831104ae026437f806b0df203ac2ad835105663d3c17e80e10e6651d415b88d904ca0dfca1480ce81c30acc01586ff00d61be418882fd0ab60d443278655057608e406781b880bf1be437f806b0c9e19549988c1b27420aa415982bb04720594483402b80d60264142817504ba00ac40d845728a6018c0d880c0805700ac12e826c805702640358655050a097432781750482156c23881c70532388c070805f00de013c16d802b08de018c0d681f705e2004c22e40e1853201ac32a825d0c9e09042ad80e101c61eaa142c06b0c9e167c0e382b329aa09e414242ab8132079c07d930102e90a660e394d5050909b6a7480c081e701ac23888d905de38b4b1f80f2842320dcb3d410f86860bf2035c0d100d6173436c82fd01570d8c23a80ee80d7026432b862f2aea3474068810f05fa01ac36c874709ea057c12e966908120774139406b81a20bf404c86570c5e347415f957505b2043c1088db3015612e44a0826d04ba10d4271838909f61a94770830b276a1ff4035426d81a2043c04c86570c5e0bf410884b91a3a) (ReplayFast.packedGroup 6 0xf44128802b213e097484d963f1c5a0752015c1bb07a20114015806105b6001484e8103085e426c097818b99b6088c23f412f87361a82081c3d10c3101860dd83d1008a00ac0819095212e427c2e3806100c640a4842950b0d0611c40fc402b882600ac68940458206425484b81bb07a201140bc818d03160c1c36f84710366427c34c85c707a6204c43c884f0d6a146426281ab2109040e081812f09ba0bc40dd909f00de104c002909d08fe42d4b9841bba13e046c01480b30d7a09742168c71212e426c842870f110221e479986b283670974128407d8fae04a2029c89b102e1dec09f81bb03664ebc029807c8023004400d8087040d071614d80d4806300c416941c380620dc20dcc031062906de0188304836300c417c41ad80620b7a0d4c0310589069e01882bc834b00c43c741538062054a0cdc031169905ee0188bf682ef00c45784175806231aa0b9c031175d05be0188ac482cf00c458d416380622cb20b0c031173505760188b2881a700c4069415b806232420a8c031184905360188ab6829300c45ed4079806201e209dc031177104e60188b54826f00c4592413180622462096c031123504ae0188ce8824300c4580411f80622e42089c031173d043e0188c20821705f431e8112821305ec1a04107983a157c8594103831a062c0de4101801a3ca2052c0a505c2525a07dcfbf2b620ac2079ced901d703ac002905b051e1d84a6a82fc81e30c5c7f940eb800a465a066c0050102087c9724021827a008446f80310199039e08982e5052d0356018817480432ff40958021168103366018b411802000c095813d0e8e070c4f0853b26f501ae06a813c80131b6406a84ff04ba0024ac8806b019a0a1a070c4231c79035600484130e8e0054b0086d709ea1c1436280d501c2155c16b834b00420a1a071c0d105f9038603887470dae1afc36280152c021c1413e819529ee01c43a386d70d8a580438284f50826027c1be855705ae046c0ee864d0846384ca8591911c7a458486b832b048503563a386d70d8a1b6400a96010e0a089427a80d504fa0b5c7f8825d1dae3b6408d8f091e0e193434d82f72a161adc17e40d588261d1c36b86c5002a580438284f50db2155c12e8ed901ce3c02004c06b01a20024057c0b905f9002600480d5002a06da004c031015e027c1be839500124ec406ac32d019f0344066c0bd05f900265cd8b6d277e2e2c0048216815f02bc100856f0006144c03b83b70a7615dc43487870172040a057c09f06fa144ca9d807704020d2436c8b6f0bee0844214810701ae0fb478e8b68813f00142604099a6024b4c0f1870a811302e43a0815a80ff05a41d5406b8ab60d42034c5c71b35017e178809e80b34b2c0014027804e0ca2027c45f052d01261c38266807b07dc0ee40258c1a0dba00ec6730ce21a1a002d67d00070014001806b0dd6193c32a80150de21be456d4005802a00f437f8049007a1bfc00a806b0c9e000c32a8099003a05d4378805902a205640ab87a702ca00942688113000a013c5034025803a016400a815702ca01ac04c817502a205643d3803d0dfe1d1c32780030caa1bc401285a5000a142c027c31f02e6119a002c099003a05d4125800504bd009600286ff0e8e1c9400a806b0c9e02641788471056a097c02f8fbf004a013c42e405f803a01ac04c800504be0af4392828080b300f437f8327002900f6035864f0006195413f8099003a05d42ad82330e121e2c28a8673060a00f439c805e807b007400a806b013205d432a8515000600f418d9570807b01ac1ee8f8f00050096001806b0c9e195400a801d0de20264034878e803b00541cb930103ce01ac04c81a505f61f2c3a686550ab6000c2ba8177080a0014057825e802f14b4a344003802e1be437f800300d6026400a8397072a05d407d8673003a12fc27c89a6803b02640ba867301f61f1410b848d1b65005e001806b0ab602641558017002a0a7401281772dc600743e2845702990096001806b0556005c2ad829d000a12fc70982dc802f01ac15586550c9e156c1208167053a5af2001c003002a56a40ab80050329000e001806b0ab6193c32a8015004a01fc178801708e2026401e8921053a05dc002805902ea01a4ab782472b4e228c3d08ee109b25a0c749804f029101a631f81d31872033ca0a821c80b3026405781a504bd00f6035855b0c9e1954012807f01320e040dc400380d602642ad864f0caa009403f8017000601a401e80d500f100f603580250111000e03580990ab6193c32a802500fe005c02c803d19c632345cd80f119ba2ca40cf82b3040a02e40b0800317ad00f604c806b0ab6193c32a802500fe033401e8078819b01ac044c55b0c9e1954044807f8e62090201ec09900b2546403580b9002e00f41c3807f1df231aa03fc0991921016601280990b3e324201ecce7033e14fc746402580d6005404c837d072e00f417d802500fe0164648408981322e7a012c0cd004901fe035837d002a0e5c01e82fb002e0224647807f02122da463f80c18a7e4dea03fc0170c7e274c32f847700fe4d6a044c06b06fa00f417d80170c7e1d0c9c188070ffe20143d287f510f60224b3f8015072a0df45c58c630216332c0ce80b92526071416384f2811318fc2928015002e54ec9ae815d00ff56a4344403d86fa00541cb85f700d6)))) (q (q (ReplayFast.packedGroup 6 0x7c03880650a7632cc3a080c7000a2df49cd8c750a420acc0d840a1800e097a032ccb3018e084c00f8741268a50245e382b3018e084c00f8741268a502463a8155116100b60f8807c800f59f4003401384ee0082005c1011ef1001e003800b054a03541c98118800f001c0018d7c8017000cb1e8007800e01cc02c80d5054a002c35e85848017001c039805901aa0a9412b8259035a1b64002874907b630146b28423087a0dd2003c013000e004c002804b03a209640e080d100ca0354152824b035a069c0db800b0ba6042c0be80a10dea0004b3e80052636055c01640a18d5a156c271401384ae0654b3e800301a211c403280d5054a092c12b8259035206b40db800b0db2028405182f5138236cc00990e88147014c068951d028a139cab3836b0c7902860b28053035a06dc944868b0a6d019612c800b056601641dd83b900a6028c0f781f500ca0284054824f015a19ac06882cb014e1c0c2e9834512d902b602c805307760ee42b582610a4d02a603684bb04c21e4a051c05900a60ee41dd806d0566028c0ff833b097625e2051c05900a60ee44a3806d014606bc068854f01a2028c165800b014f127c110800280a70c8c04a400b800a095c05480ad091e046c05388bf07ca02a4056848f04b241f423880a7071a02f424980b5117e1d94a97876524fe205c3cb80850e3236240bf89730016051c0298142817b22fc79340b7a5960352053c8bf000a58f405381c0815b22fcb1e40a9800a22fc068963c80fb0144143405980fa12cc10c81bd02d6012c06580d100b21d3440f855b01524cbc07e407d872e01f2054c3d107ba02ca04ece2d00410256aa2802080fb064c96c80030b0901ce48e8327004101b6b3e800307261bac00092d4801f0144b3e807d026e05340ae8003009a02e40cf853f0e6e0484007816701be01b469e400f82ba000c255804d01721cdc090853f033e084c098812d050e156c036852124ce34f4955935102ee1e7406c80db00e61fe437192932756214444a94c90a5220bc092800e80fb59f4001882902c501b61c38be902ed01aeb3e8b2a80a3013423880ce809b0254026828701a2030c17e404dacfa02a4028806d009a25ac04a404d80d6013404a853f2cfa02a2028c09500d601340cf81530586000c05487412e4e218c3fa855b0a420454371838727be0142035d67d000620a404e406992ce4df40ec405185660312010d67d0041008e150829f01ca0912010c0230042000c4b440318e82084c9a289d7258e02f4931886710c6219443794090e361c5c32f865d0cb634843fa88510fa220c40eb81db01b2036c039848709120f1421285bd00d201ac29484511c9a20bc18c80310f5a0b540d080510d4501ae4ba87dd08a101a6113822b052901462de8425078a01443de80312cb20a54115835d001e01ac228882b0f9221e4406806910ee049a035c529098e22740344051905e229c22880690a5100c63e687bd04d6596414a402180420eec0018051015a02dc0108393015a04cc018807d00d60a3428240ad81a601460568021072601ac018874100fa0df4028937b0a7e2fcc9ec82b3175501461be813300a20674371972712ca218c21f87f527be206c08840ad80420e4c018807d06fa01ac09482b3027a02b4076413d8e8204f405c937b01be506c29f878317e601245d5413d82660144088972701d201244314129804200c4035807d0776000c06980ed0cbe1f9405bc365016d034e035807d06fa00c49bd80030dd200841dd8994815b2fc49ec8ba8806301f40358021056605cc06980dd006208249f38783072601240bd407d833602b4010837d07262cfc094807d169104a601180210776000c1b2410f8a66137c253407d83460acc597402186fa01ac00180210e8a1f4c403886b0f4a1e2441d935d0a76043c09e8ad300fa05440568b470252506c9df843f016a0cdc1014151ae4e01441e18c18827b000c414813c825302b40cd9377168d043e1be806b00424d7429d8399021e4e24011410f95a6000c7e6813c80fb00c40cd9267021d01ae035807d05662eb203ec1291696081403e83ad02a24f9c3cd878317ea214c04cd2b70dd60262035c06b02be04f2035c12900d630320c4cadb0e0d056e7ba8fc51e6e3f047cb8eab061a42a20a2c97709cd04be02d93d502b5029607589ad007e0294209811b1fa24cdc84f40a5807e001463886d901d610b40528fd1135a421484d802b03061c3c17e809711061e541ee81890289029684b803f81d630740028413014a00fc0978b7523f104be8028c1d2982337c4e8859104ae1ee44f190e4807f02940758413085a48dc9199209202600fc16840a5814a04bc00282890db2062c0758c1d027a0c9c1cb80eb04ae10b480d841301aa0a6c8068fdb00ea0b420c5c12f202d029609780eb183a1b6409e8323000a0a2420980a516ea401a052c13d000a104c134900904ae3f6466f8e6300ea0a0c14d80a51fc104be0758183183a1b6401f8005051201c44e88325012e1eec0b1809d0f2a1d0c9cd814480730f4401c846482070e5c4b44061822602e403c40459292035201cc3d1031500ae022811b299600ac12e909b213e011408d90971fa216ec8478039085a4214387887d110220fc43c94c7209a0bd484c890f0d66425417886668073011408d802b213e00e47e8404584ba) (q (ReplayFast.packedGroup 6 0x2412e83dd0059015602e919080973ccc0148e2c8093116c0874045800a1d54408830f19d500f602693d9001d00be6ba811a804b027c07f401f84a60424ab7862a80370e5c0104009acfa012406a802f0036007c00280070012009401096850e8e0edcb00839904fa00f412e860d0c2a011436e8690808b3d3c339826f045d00f6004801b000a0edc13e96010e8e5a1400f800704be1e1446c40258012006c1499590801300f402480d50036007c12e860d044a0024022806f01f6016c0ee8e2d09fe0082004c01b00920974017801f0096018418d802503e200240264025804a007c02a842302350186012801f00aa108c017802900a5012e010804b09890156002825d01ea012412e801b01aa00bc00f800500b6184402980211b9e13fc0cc838d255a543411b87b910f212d43598ef2804b012406a802f00360014012803d04ba015402d8611004213fc03081cf1d8e3bbc77e84b480c30974002808480b7001c0e082250b19015601e825d004a00141fc404b80923a140174025804a006c00283b70042012401780bd123d00960028f55000e0124038801b04be00bc025831b0049012e0298193000a2452024c04900b201bc00d80550ea6001436a86bf0d82012c2e99311003e5504367966311b1015612e801b0ea613d4112804b003e0acc800809280970954024c02f0772006c3a9804900a60d9c2a384991ece25e2024c04900361d4c029806f00da1b641128f6709fe20e2024c01b013a00bc1c883b905e200f400f8005000e0124025951b0d8a09744a7805507160acc1ff4055803e034423881ea8097027446884e8809300bc029801b013a0e443a9800703da04d44da82250f2500f636c801a805f00bc024800704be00bc00d8007069e01cc11280d50047012c19c400d800a0034005829120fd007618f82f30041006e00e800704be007400d8195003e09540ee802301aa007400d8195003e09540028a2d2a1a0a3c02a82fc8037006c00289690156038a00dc01d003e006c02d800501ea001401e83530109016e01180d5003e0df400d81b928a6018402d804d041a4e0c403886b11b659f407f406180ee2c0c9df8b1c80ab001c0c981c11e9e333a00dc01d00ca001c011825f00aa0354424801b003a007c0308ed9144e4642030c0070046007412f8849003e00145f581d300c201dc04293e90326424a032c02301aa0074003825f1092006c02a801f000a01940e9806100ee03d2032c00519f9006e003951b03f6414c00d8db902e101860e981a517d60df406a8005000e2c0c03e93bf00d608741ca93791e9e14ec284401d810e018400e8311038e0a2c011967d02ca01941b68367072a06d404a4087803a0c44037c0052c79007612e802301aa007c0028007011a01bc19c801d05ea4cba037c0052c7a008c04380d5054e02c4030802300ca0d9c029406585fa02ac1be800525ee59f425282490a764d740978b7080c300bc024c06f00e5010e00290691ef20a3c8d8402f800a35f2011c2b3003e001c9658061005e03fc05d81410296020c33087e501de012406b81d701d20434021930106fa0e5c1c988c50042048c131855b00460134048807b133e0b24875853f00c9008e13182090cc21d044768513041e218c76d818706c217e42fd92b70c86008c1678766808719843f280ef04121d0400281e304322b64026804311da144c29f88651db61e7c991813f0133040c01040498cc21d0404c81e304320ee402688ed10c64adc02482a1133a048a04cc6610fca03bc3a093010726048c024886311da5c9c026806580ca010a017c01f2596028c030802f04922e7410293d927ce31a43c18393013100be00f92cb0146037403080050e82084c4238c4f281215ec29d8521014e00bc9ec8af2814f00141098741281215ec29d85210cc203741e4859f04320df405381a30f364f645cc80650155029e5b18c612e4e065c40f8c66814701845ec8b3b0e8202e49e58ac70b3e08641be937b0a8614fc5e58bd500cb207c0cb40618256052403c80dd04260014030811328d21e0c3c3804910d205d41c985210b3e14ec00785130aed007eb3e801e8067063c019401f803e097436c8064803f019400280a30142007c1598753069e070c05388c717d2031400080c2818b00840028be90386159426240c3804200140568ceb079a4964187830d06be204479884e10d3237cc7a440a7838600144638021015201642ad80a6815b0f6467540a784e60bf200fc065013e028403280a30a76007c1be80ad014e185401284e101aa0014003874703fa09c40e0815b05ae09ca012c053000a1d1c30d8225032a00942b581650f26273413085472c7902b60518005004202b406195451d0a26b479340c3803e1914323802100ca001c27080bd2196030c14780010669030e0108bc9018a418c81780c32101031601080c5208a3e4c34d84851be5031601082f71d76408c82480c380ae0fcc56e40bd800a3a1405ac0012c7902b60108005000e02a427080ad20c240b476490b320fe08ec85540ad800a008405691a7031e3a140008754815b0084002830d060244e4742800119d502a6083906101e2469a053c6470fd9028e0328005076d019600f8005000e32cc06380650a76028c5be82b713fe150c3748c9b2822097c2fb88490e1a0d941b983bb194201149c4827a8147) (ReplayFast.packedGroup 6 0x440058179038a004c016825d04b206640ca8f690012185c30f800d002a05a4715806900a2009a00ac05b000229745b840138012002c04b80a08023002c02480088017004400580090c3e005402b967d000213aa005c01100be1b64004801f000e097c07580572cfa002c2754011acfa0054001804b001200e40e28007007e00b430b860f009e007402a80130022279401e80648027010c02a81710022004a027c1f11a0601f201fc00704be00e6b3e829301d6007401c8009000a097400f8257038a017472780612a42013c0c98d7c8073002412e80a4801b104c0798033007e00bc0068960801f0a6c007400d801a00e2010c189004101ae17880be80d30bc41a3406785e22102032c385004100463158010809f0044027802080c70bc4230406184e2004202ec8a30041016e17888c080af0bc40ef4055802255bc010405385e2072a028c26f0021011614d827480870c6c010403f801a416201ec159004100ee0068f24806b00347e94033801a4182018c00d208900be0069024805700348314029801a41aa00fc6d90142025c075801f03be59f40008856803f057c050808f04ae025c06a80eb005259f4052831b0ba6007c00e4029801a028404b80eb07a200ac84b80291fa20bf40c18190803b074c0008066803300c47f94015a0b6003600a80d10019005601d8014801b0014022802f005a0034950803e802b11c401e400d800a00fc23880d1006a0054178803b033208dc3dd8815007e006401d801d008a00d400a82f1033208dc3dc87ef001a09648c0914d219a47ec19588e6803b007400a82f116ea00ec08d401d8076014c0288259003a0a6c01a801505e24b7c3d98357001a046c211919121ae010c8b0401d801a0074209801501aa070c1dd8391006615b40f9405180760142029c03b005e077201ec03d0029010e02b832b047d00fe00a803b007900ce08d84231e350066b7c94991c790056010803f002a006402c80328033008400682f3004200fc00a8033001a00bc2598193003100fe00695448067003419a828f00650036006803b805a0112006c009082600340108005007e00bc01d8052801b00fc0048413000a0bc40178b7500760034021405381360c3419f4047a6022794af1403f807e0c6c02383b9077602fc01f8059007e0c6c010805f19d60c343aa4047807e0c6c010805f1ec2011c94480b509c5011e01f80451ec2096400480470c2e183c01f802f1292546c18d839901ce03dc1bb4047863a011601780a08083187c004403f808a00fc0028047004205b40204047800a0664017838d05e208dc3dd8815291e046a022c02f008e0084308804508460152023c03f008e046a028c02f171d011e17884b508e20342022cc1d01e23f2201fc03f05e2307400a8044807f001408d803f096a03845ba403f805e4a8425a402f805e00fc010800900e203cc1df818e808330747f98317008101160548ff3062e0a3c7bb402f807e055c017803f008a0f44002804700520472022c05104ba00fc17882db00c623645ba80b2805f01141ee847105e20114209802e808b097401f82db00c611c417880b307a2011201fc00904ba00fa028c2f105d9011646c8d74807b0bc40f440178566005a01dc19901a211c400380730326158460283db1aca1d2402b818512e5008e1598010800302bc001802300024cba011c00901a200ec06a8023000e0ce41f08d02801701cc00180b9001200ecaca870d007a03540058023800e008a005c09b0fc2001c4fc830304be0cfc016823b001500f606a829b0826001c047825d00e60ce44c5838309c227e43f080750ab2002a01dc0090172000c3a68be900760114383846b00b200f2022c00317d20e5c0228053014a49647514045872e00841dc874d00b2011c19a80bf284e01146ce403b80760e5c01080090566003c09f801106fa000c3a680b9000e081412f860f0c2e0a8c29d8991039900ee001874d0012001c38386e70dca00ea01ec8a10566345201dc11704bd005e06a800f8076000c00787cb127e167c00b81050042025c94a96e300b2509c056400f8076000c0078ab500fa000c008803d0e7a2bba007c00f009a004412d874128124d1429d8521019a003c026801115e64f6455c4049ab52008201dc03b1422014201dc75705864c741434011816e0042018d191030203ca00bc61f2e6e025c60a803a80230354008800317d1004602d80312cfa005c024801117b10116010800702d201fc1a38261008901260038048802f59f4002804d02de2b0c5538017070e4dec29d83b680b7016c025967d17b1016e0bc80170097057c0044031977604ec0a7967d00062edc04f803106fa1ba4040853b26f62cc2024c417001100c6598809f06fa59f45db804b029d004606a8149002e02ecb3e80030432167c59d837d26f6002429d85430a7e1d3cb71801117962f5402c8049037d005e05d967d0062008402d8c1302922b1c59d8741027e001c004838f01720224a8d876b0a863d7c5ea8bcb002e0d6c5e7405b967602ec56381490e8200c4010813f065e2f4402d8bc10e9a0e3c044876b0a862f545e586e900d100c6178805b017659f40018149178212bc0818bcb13fa191c018405b875a0352025c13b01822ed2016c00907a200b4b718029009653a4010402d800a0f44025802109fe00b40148d7c805b))) (q (ReplayFast.packedGroup 3 0xd340089190801b003c000800c802f05e4009c0170015003e00580090006008c0078013069a006402c8015801603ac2098005000e000c019802f0056097c3218645045208f4016833f19d600ec67f83b9077601ac01b869b0061004e00580090046003c000800700962e745ab88472a363f7a006c11300820032008c00b022605842d9850f023d003600581132e0a04e2001c00b2596000c00682590016006c3a6804717d20082006c00b0046000c00680110db201e433080830fca026407740118016006c012400d8016008c00180010db20024007820b001a006c089874128124314386400d80022e72005d67d0006) (q (ReplayFast.packedGroup 2 0x1ea001c009002e002c0008003009a0d34011800f002200341c7813f001600140018029006a0e4c031804500cd00460058003000201341a680090a1e001c02985b301f1001e0058001000e546c7b381e0801f002c00080ff1ece0322006c00b0002022c7b380828003002c965800d001e000400480030026) (ReplayFast.packedGroup 1 0x8003009601e2001c00b2596002c00480010006464401180130032001c02c815f002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35524 : (runProg 6 (evenMask 217) (s35524,get4 s35524 0) p35524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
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
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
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
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h60 h78 h82 h84 h86 h88 h92 h104 h106 h108 h122 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35524 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R Z7127 u122 122),(R u1 Z3 1)⟩,⟨Z758,(R Z4582 u60 60),(R Z7768 u122 122),Z758⟩,⟨Z1799,Z5538,Z1799,Z1799⟩,⟨(R Z2670 u20 20),(R (R (R Z6467 u40 40) u92 92) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R Z167 u20 20),Z3797,(R (R Z7256 u82 82) u122 122),(R Z167 u20 20)⟩,⟨(R u22 Z1082 22),(R Z4836 u60 60),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1942,Z5728,Z1942,Z1942⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z6652 u40 40) u104 104) u122 122),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z374 u24 24),Z4071,Z7434,(R Z374 u24 24)⟩,⟨Z1297,Z5009,Z1297,Z1297⟩,⟨Z2235,(R Z5982 u92 92),Z2235,Z2235⟩,⟨(R u126 Z3219 126),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨Z580,Z4376,(R Z7650 u92 92),Z580⟩,⟨Z1503,(R Z5159 u78 78),Z1503,Z1503⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6196 u82 82),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3375,Z6986,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R Z7173 u82 82),(R u65 Z27 65)⟩,⟨(R u79 Z794 79),(R Z4644 u60 60),(R (R Z7801 u40 40) u104 104),(R u79 Z794 79)⟩,⟨Z1832,Z5578,Z1832,Z1832⟩,⟨Z2694,Z6536,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z221 65),Z3845,(R (R Z7278 u82 82) u108 108),(R u65 Z221 65)⟩,⟨(R Z1153 u24 24),Z4898,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1972 u104 104),(R Z5766 u60 60),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2932 49),Z6716,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4116 u60 60),(R (R (R Z7473 u40 40) u104 104) u122 122),(R u1 Z415 1)⟩,⟨(R (R Z1337 u92 92) u122 122),Z5044,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2303,Z6022,Z2303,Z2303⟩,⟨(R u127 Z3248 127),(R Z6902 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4426,(R (R Z7679 u92 92) u108 108),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5419,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),(R (R Z6232 u82 82) u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3454,(R Z7004 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,(R Z7200 u82 82),(R u1 Z44 1)⟩,⟨(R Z939 u20 20),(R Z4724 u60 60),(R (R (R Z7831 u40 40) u104 104) u122 122),(R Z939 u20 20)⟩,⟨Z1873,(R Z5623 u60 60),Z1873,Z1873⟩,⟨Z2756,Z6580,Z2756,Z2756⟩⟩,⟨⟨(R u22 Z266 22),Z3976,(R Z7339 u92 92),(R u22 Z266 22)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4957,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2029,Z5811,Z2029,Z2029⟩,⟨(R u127 Z3049 127),(R Z6754 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z480,(R Z4170 u78 78),(R Z7587 u122 122),Z480⟩,⟨(R Z1388 u92 92),(R Z5104 u78 78),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2357,Z6070,Z2357,Z2357⟩,⟨(R u63 Z3272 63),Z6930,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z690,Z4484,(R (R Z7712 u40 40) u104 104),Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5462 u60 60),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z6307,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3500,(R Z7029 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R (R Z7236 u82 82) u92 92),(R u65 Z117 65)⟩,⟨Z1023,(R Z4764 u78 78),Z1023,Z1023⟩,⟨Z1912,(R Z5678 u60 60),Z1912,Z1912⟩,⟨(R u63 Z2815 63),(R (R Z6631 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4018,(R Z7383 u108 108),(R u15 Z314 15)⟩,⟨Z1267,Z4985,Z1267,Z1267⟩,⟨(R u106 Z2180 106),(R Z5860 u60 60),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3137 63),(R (R Z6828 u92 92) u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4332,(R (R (R Z7613 u40 40) u104 104) u108 108),(R u15 Z519 15)⟩,⟨Z1468,(R Z5135 u78 78),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6142 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3325,(R Z6970 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),Z4536,(R (R Z7741 u40 40) u104 104),(R u15 Z741 15)⟩,⟨Z1751,Z5511,Z1751,Z1751⟩,⟨(R u49 Z2610 49),Z6416,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3555,Z7072,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3619,Z7135,(R u1 Z7 1)⟩,⟨(R u15 Z762 15),Z4600,(R (R (R Z7777 u40 40) u104 104) u108 108),(R u15 Z762 15)⟩,⟨Z1812,Z5545,Z1812,Z1812⟩,⟨(R u84 Z2680 84),(R (R Z6476 u92 92) u108 108),(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u84 Z177 84),Z3811,(R (R Z7260 u82 82) u108 108),(R u84 Z177 84)⟩,⟨(R u22 Z1086 22),Z4855,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z1950 u40 40),Z5743,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u88 Z2889 88),(R Z6670 u122 122),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4080,(R (R Z7446 u40 40) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨Z1301,Z5017,Z1301,Z1301⟩,⟨(R Z2240 u108 108),Z5994,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 (R Z3226 u122 122) 126),(R (R (R Z6868 u40 40) u104 104) u122 122),(R u126 (R Z3226 u122 122) 126),(R u126 (R Z3226 u122 122) 126)⟩⟩,⟨⟨Z590,Z4388,(R Z7656 u92 92),Z590⟩,⟨(R u22 Z1511 22),(R (R Z5163 u60 60) u78 78),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2509 49),(R (R (R Z6205 u40 40) u82 82) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,Z6990,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R (R (R Z7181 u40 40) u82 82) u104 104),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4686 u60 60),(R (R (R Z7818 u40 40) u104 104) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1843 u40 40),(R Z5584 u60 60),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2719 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R (R Z7284 u82 82) u108 108),(R u65 Z232 65)⟩,⟨(R u88 Z1159 88),(R Z4907 u78 78),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z1976 u104 104),(R Z5777 u60 60),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6726 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4136 u78 78),(R Z7567 u92 92),(R u65 Z434 65)⟩,⟨Z1341,Z5051,Z1341,Z1341⟩,⟨Z2318,(R Z6034 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3252 127),(R Z6907 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4448,Z7688,(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5423,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),Z6256,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,Z7010,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R Z7217 u82 82),(R u65 Z65 65)⟩,⟨(R u84 Z949 84),Z4739,(R Z7852 u122 122),(R u84 Z949 84)⟩,⟨Z1892,(R Z5648 u60 60),Z1892,Z1892⟩,⟨(R u22 Z2772 22),Z6590,(R u22 Z2772 22),(R u22 Z2772 22)⟩⟩,⟨⟨Z286,Z3992,(R (R Z7355 u40 40) u104 104),Z286⟩,⟨Z1236,Z4968,Z1236,Z1236⟩,⟨(R Z2104 u42 42),(R Z5826 u60 60),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3057 127),(R Z6762 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4180 u78 78),Z7591,(R Z484 u42 42)⟩,⟨Z1393,(R Z5110 u78 78),Z1393,Z1393⟩,⟨(R (R Z2373 u42 42) u62 62),Z6078,(R (R Z2373 u42 42) u62 62),(R (R Z2373 u42 42) u62 62)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z6936,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z694,Z4498,(R (R Z7716 u40 40) u104 104),Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5477,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),(R (R Z6323 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3519,(R Z7040 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R (R (R Z7241 u40 40) u82 82) u104 104),(R u65 Z128 65)⟩,⟨Z1037,(R Z4811 u60 60),Z1037,Z1037⟩,⟨Z1919,(R Z5703 u60 60),Z1919,Z1919⟩,⟨(R u127 Z2840 127),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4030,Z7412,(R u15 Z320 15)⟩,⟨Z1283,Z4991,Z1283,Z1283⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z5869 u60 60),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6837,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4340,(R Z7618 u108 108),(R u79 Z544 79)⟩,⟨Z1479,(R Z5140 u78 78),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6154,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3331,(R Z6974 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z745 79),Z4544,(R (R Z7748 u40 40) u104 104),(R u79 Z745 79)⟩,⟨(R u106 Z1756 106),Z5518,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2624 113),(R Z6430 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3578,Z7096,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R (R Z7152 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),Z4612,(R (R (R Z7781 u40 40) u104 104) u122 122),(R u15 Z766 15)⟩,⟨Z1817,Z5554,Z1817,Z1817⟩,⟨(R u84 Z2686 84),(R (R Z6492 u92 92) u122 122),(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u84 Z184 84),Z3827,(R Z7266 u82 82),(R u84 Z184 84)⟩,⟨(R u22 Z1096 22),(R Z4866 u60 60),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1958,(R Z5750 u60 60),Z1958,Z1958⟩,⟨(R u88 Z2900 88),(R (R Z6688 u108 108) u122 122),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u88 Z391 88),Z4092,Z7459,(R u88 Z391 88)⟩,⟨Z1305,Z5023,Z1305,Z1305⟩,⟨Z2251,(R (R Z6003 u40 40) u104 104),Z2251,Z2251⟩,⟨(R u63 Z3232 63),(R Z6884 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4404,(R (R (R (R Z7668 u40 40) u92 92) u104 104) u108 108),(R Z613 u108 108)⟩,⟨Z1527,(R Z5180 u78 78),Z1527,Z1527⟩,⟨(R u49 Z2515 49),(R Z6210 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,(R (R Z6994 u40 40) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R Z7189 u82 82),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4698,(R (R (R Z7823 u40 40) u104 104) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1860,Z5599,Z1860,Z1860⟩,⟨(R u113 Z2733 113),Z6564,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R (R Z7291 u82 82) u122 122),(R u65 Z239 65)⟩,⟨Z1181,(R Z4912 u78 78),Z1181,Z1181⟩,⟨(R Z1998 u40 40),Z5783,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R (R Z2986 u42 42) u60 60) u62 62),Z6738,(R (R (R Z2986 u42 42) u60 60) u62 62),(R (R (R Z2986 u42 42) u60 60) u62 62)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4146 u78 78),(R (R (R Z7571 u40 40) u92 92) u104 104),(R u65 Z446 65)⟩,⟨Z1355,(R Z5090 u78 78),Z1355,Z1355⟩,⟨Z2342,Z6043,Z2342,Z2342⟩,⟨(R u127 Z3256 127),(R Z6911 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z677,Z4460,Z7695,Z677⟩,⟨(R Z1628 u24 24),(R Z5429 u60 60),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2537 113),Z6272,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3467,(R (R Z7018 u40 40) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R (R Z7222 u82 82) u108 108),Z88⟩,⟨(R u84 Z953 84),Z4747,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1897,Z5655,Z1897,Z1897⟩,⟨(R u126 Z2790 126),(R (R Z6602 u40 40) u104 104),(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4000,(R Z7365 u108 108),(R (R Z297 u78 78) u86 86)⟩,⟨Z1247,Z4973,Z1247,Z1247⟩,⟨(R u106 Z2112 106),Z5832,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3068,Z6782,Z3068,Z3068⟩⟩,⟨⟨(R u106 Z495 106),Z4316,Z7597,(R u106 Z495 106)⟩,⟨Z1406,(R Z5116 u78 78),Z1406,Z1406⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z6098 u122 122),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨(R u127 Z3296 127),(R Z6941 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4514,Z7727,(R u15 Z726 15)⟩,⟨Z1712,(R Z5497 u60 60),Z1712,Z1712⟩,⟨(R u113 Z2573 113),(R Z6346 u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3528,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z3765,(R (R Z7247 u82 82) u122 122),Z141⟩,⟨Z1065,Z4817,Z1065,Z1065⟩,⟨Z1924,Z5713,Z1924,Z1924⟩,⟨(R u127 Z2850 127),(R (R Z6642 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4040,(R Z7423 u92 92),(R u79 Z335 79)⟩,⟨Z1288,Z4999,Z1288,Z1288⟩,⟨Z2191,Z5954,Z2191,Z2191⟩,⟨(R u127 Z3164 127),Z6846,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4354,(R (R Z7626 u108 108) u122 122),(R u79 Z555 79)⟩,⟨Z1490,(R (R Z5146 u60 60) u78 78),Z1490,Z1490⟩,⟨Z2466,(R Z6172 u82 82),Z2466,Z2466⟩,⟨Z3351,(R Z6978 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z749 79),Z4556,(R (R Z7752 u40 40) u104 104),(R u79 Z749 79)⟩,⟨Z1783,Z5524,Z1783,Z1783⟩,⟨(R u113 Z2635 113),(R Z6448 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3586,(R Z7107 u92 92),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R (R Z7156 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z790 79),Z4634,(R Z7795 u122 122),(R u79 Z790 79)⟩,⟨Z1822,Z5561,Z1822,Z1822⟩,⟨Z2690,Z6512,Z2690,Z2690⟩⟩,⟨⟨Z189,Z3832,(R (R (R Z7274 u40 40) u82 82) u104 104),Z189⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z4881 u60 60),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z1968,Z5758,Z1968,Z1968⟩,⟨(R u49 Z2920 49),(R Z6710 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z4109,(R (R (R Z7469 u40 40) u104 104) u108 108),Z406⟩,⟨Z1314,(R Z5027 u60 60),Z1314,Z1314⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6010 u108 108),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u63 Z3240 63),(R (R Z6894 u40 40) u104 104),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4412,(R (R (R (R Z7672 u40 40) u92 92) u104 104) u122 122),(R (R Z617 u92 92) u108 108)⟩,⟨(R (R Z1547 u78 78) u86 86),(R (R Z5185 u60 60) u78 78),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R u113 Z2525 113),(R Z6222 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3434,(R Z7000 u122 122),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R Z7193 u82 82),(R u1 Z40 1)⟩,⟨Z917,Z4712,(R (R Z7827 u40 40) u104 104),Z917⟩,⟨(R Z1868 u108 108),Z5613,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2744 113),Z6572,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3885,Z7296,(R u22 Z261 22)⟩,⟨(R u88 Z1216 88),(R (R Z4919 u60 60) u78 78),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2024 u104 104),Z5803,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z2991 u42 42) u60 60) u62 62),(R Z6749 u82 82),(R (R (R Z2991 u42 42) u60 60) u62 62),(R (R (R Z2991 u42 42) u60 60) u62 62)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4156 u78 78),(R Z7576 u92 92),(R u65 Z452 65)⟩,⟨Z1366,(R Z5098 u78 78),Z1366,Z1366⟩,⟨Z2347,Z6058,Z2347,Z2347⟩,⟨(R u127 Z3260 127),(R (R Z6916 u82 82) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z683,Z4472,(R Z7704 u122 122),Z683⟩,⟨(R u88 Z1646 88),Z5451,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2542 49),Z6298,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3493,Z7025,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3742,(R (R Z7228 u82 82) u92 92),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4755 u78 78),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1905,Z5663,Z1905,Z1905⟩,⟨Z2806,Z6622,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z302 15),Z4010,(R (R Z7379 u40 40) u104 104),(R u15 Z302 15)⟩,⟨Z1259,(R Z4977 u60 60),Z1259,Z1259⟩,⟨Z2135,Z5854,Z2135,Z2135⟩,⟨(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R (R Z6822 u40 40) u92 92) u104 104),(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R (R Z3121 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u106 Z505 106),Z4324,(R Z7604 u122 122),(R u106 Z505 106)⟩,⟨(R (R Z1420 u20 20) u60 60),(R Z5127 u78 78),(R (R Z1420 u20 20) u60 60),(R (R Z1420 u20 20) u60 60)⟩,⟨(R u126 Z2388 126),Z6118,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3317,Z6961,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z734 15),Z4522,Z7733,(R u15 Z734 15)⟩,⟨(R Z1736 u42 42),(R Z5504 u60 60),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2597 49),Z6406,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3540,Z7058,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3773,(R Z7251 u82 82),(R Z162 u20 20)⟩,⟨(R Z1072 u86 86),Z4823,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1932,Z5720,Z1932,Z1932⟩,⟨Z2860,(R (R Z6647 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z344 79),(R Z4044 u60 60),(R Z7428 u92 92),(R u79 Z344 79)⟩,⟨Z1293,Z5004,Z1293,Z1293⟩,⟨Z2214,(R Z5964 u82 82),Z2214,Z2214⟩,⟨(R u126 Z3212 126),(R Z6855 u122 122),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨Z565,(R Z4362 u60 60),(R Z7641 u92 92),Z565⟩,⟨Z1497,(R Z5153 u78 78),Z1497,Z1497⟩,⟨Z2477,(R (R Z6186 u82 82) u92 92),Z2477,Z2477⟩,⟨Z3357,Z6982,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z753 79),Z4572,(R Z7760 u108 108),(R u79 Z753 79)⟩,⟨Z1789,(R Z5530 u60 60),Z1789,Z1789⟩,⟨Z2653,(R Z6456 u92 92),Z2653,Z2653⟩,⟨Z3595,(R Z7114 u92 92),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R (R Z7130 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z759 15),(R Z4584 u60 60),(R (R Z7769 u40 40) u104 104),(R u15 Z759 15)⟩,⟨Z1800,Z5539,Z1800,Z1800⟩,⟨(R (R Z2671 u20 20) u60 60),(R (R (R Z6468 u40 40) u92 92) u104 104),(R (R Z2671 u20 20) u60 60),(R (R Z2671 u20 20) u60 60)⟩⟩,⟨⟨Z172,Z3799,(R Z7257 u82 82),Z172⟩,⟨(R u22 Z1083 22),(R Z4847 u60 60),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1943,(R Z5730 u60 60),Z1943,Z1943⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6656 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4074,(R (R Z7437 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨Z1298,(R Z5010 u60 60),Z1298,Z1298⟩,⟨(R Z2236 u108 108),(R Z5984 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3223 126),(R (R Z6865 u40 40) u104 104),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨Z581,Z4378,(R (R Z7651 u92 92) u122 122),Z581⟩,⟨(R u22 Z1505 22),(R Z5160 u78 78),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2503 u108 108),(R Z6198 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3392,(R Z6987 u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3654,(R Z7175 u82 82),(R u65 Z28 65)⟩,⟨(R Z810 u78 78),Z4676,(R (R (R Z7802 u40 40) u104 104) u122 122),(R Z810 u78 78)⟩,⟨Z1833,(R Z5579 u60 60),Z1833,Z1833⟩,⟨Z2700,Z6540,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z225 65),Z3847,(R Z7281 u82 82),(R u65 Z225 65)⟩,⟨(R Z1154 u24 24),(R Z4899 u60 60),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1973 u104 104),Z5774,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2935,(R Z6719 u92 92),Z2935,Z2935⟩⟩,⟨⟨(R u1 Z420 1),(R Z4130 u78 78),(R Z7478 u122 122),(R u1 Z420 1)⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),(R Z5045 u60 60),(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨Z2304,(R Z6026 u122 122),Z2304,Z2304⟩,⟨(R u127 Z3249 127),(R Z6904 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4432,(R (R Z7680 u92 92) u108 108),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5420,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z6235,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3455,Z7007,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R (R Z7201 u82 82) u122 122),(R u1 Z45 1)⟩,⟨(R Z940 u20 20),(R Z4733 u78 78),(R (R (R Z7832 u40 40) u104 104) u122 122),(R Z940 u20 20)⟩,⟨Z1874,(R Z5630 u60 60),Z1874,Z1874⟩,⟨(R u22 Z2757 22),(R Z6582 u108 108),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u22 Z267 22),(R Z3978 u78 78),(R (R Z7346 u40 40) u104 104),(R u22 Z267 22)⟩,⟨(R u88 Z1228 88),Z4962,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2083,(R Z5812 u60 60),Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R Z6755 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4174 u78 78),Z7588,(R Z481 u42 42)⟩,⟨(R Z1389 u92 92),(R Z5105 u78 78),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2363,(R (R Z6074 u40 40) u104 104),Z2363,Z2363⟩,⟨(R u63 Z3273 63),Z6933,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z691,Z4490,(R (R (R Z7713 u40 40) u104 104) u108 108),Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5464,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z6310,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,Z7034,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R (R (R Z7237 u82 82) u92 92) u122 122),(R u65 Z118 65)⟩,⟨(R u22 Z1025 22),(R (R Z4766 u60 60) u78 78),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1913,Z5683,Z1913,Z1913⟩,⟨(R u63 Z2826 63),(R (R Z6632 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4020,(R Z7389 u108 108),(R u15 Z315 15)⟩,⟨Z1268,Z4987,Z1268,Z1268⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z5863,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R u63 Z3140 63),Z6829,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4334,(R (R Z7614 u40 40) u104 104),(R u15 Z531 15)⟩,⟨Z1470,(R (R Z5136 u60 60) u78 78),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6143 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3326,(R Z6971 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),Z4538,Z7742,(R u79 Z742 79)⟩,⟨(R u106 Z1752 106),Z5512,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2621 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3560,(R (R Z7075 u40 40) u104 104),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R Z7136 u122 122),(R u1 Z9 1)⟩,⟨(R u15 Z763 15),Z4604,(R (R Z7778 u40 40) u104 104),(R u15 Z763 15)⟩,⟨Z1813,Z5546,Z1813,Z1813⟩,⟨Z2681,(R Z6482 u92 92),Z2681,Z2681⟩⟩,⟨⟨(R u84 Z179 84),Z3813,(R Z7263 u82 82),(R u84 Z179 84)⟩,⟨(R u22 Z1093 22),(R Z4857 u60 60),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1955,(R Z5745 u60 60),Z1955,Z1955⟩,⟨(R u88 Z2892 88),(R Z6672 u122 122),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u88 Z382 88),Z4084,(R Z7448 u108 108),(R u88 Z382 88)⟩,⟨Z1302,Z5018,Z1302,Z1302⟩,⟨Z2241,Z5996,Z2241,Z2241⟩,⟨(R u126 Z3227 126),(R Z6876 u108 108),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨Z593,Z4392,(R (R (R Z7660 u40 40) u92 92) u104 104),Z593⟩,⟨Z1512,(R Z5168 u78 78),Z1512,Z1512⟩,⟨(R u49 Z2510 49),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3399,(R Z6991 u122 122),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R (R Z7183 u82 82) u108 108),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4688 u60 60),(R (R Z7819 u40 40) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1847,Z5588,Z1847,Z1847⟩,⟨(R u113 Z2727 113),Z6548,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R (R Z7285 u82 82) u108 108),(R u65 Z233 65)⟩,⟨(R u88 Z1161 88),(R Z4908 u78 78),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1977,Z5779,Z1977,Z1977⟩,⟨(R u113 Z2956 113),Z6729,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4140 u78 78),(R Z7568 u92 92),(R u65 Z437 65)⟩,⟨Z1343,(R Z5052 u60 60),Z1343,Z1343⟩,⟨Z2319,(R Z6036 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3253 127),(R Z6908 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4452,(R (R Z7690 u40 40) u104 104),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5426,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),Z6264,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,(R Z7015 u122 122),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,(R Z7218 u82 82),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),Z4740,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1893,(R Z5650 u60 60),Z1893,Z1893⟩,⟨(R Z2774 u62 62),Z6594,(R Z2774 u62 62),(R Z2774 u62 62)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3994,(R Z7357 u108 108),(R (R Z294 u78 78) u86 86)⟩,⟨Z1238,Z4969,Z1238,Z1238⟩,⟨(R Z2107 u42 42),Z5828,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3061 127),(R (R Z6763 u82 82) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4182 u60 60) u78 78),(R Z7592 u108 108),(R Z485 u42 42)⟩,⟨Z1395,(R Z5111 u78 78),Z1395,Z1395⟩,⟨(R u106 Z2375 106),Z6086,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6937,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z695,Z4502,(R (R (R Z7717 u40 40) u104 104) u122 122),Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5479 u60 60),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),(R (R Z6324 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3524,(R (R Z7041 u82 82) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R (R Z7243 u82 82) u108 108),(R u65 Z129 65)⟩,⟨Z1049,Z4814,Z1049,Z1049⟩,⟨Z1920,(R Z5705 u60 60),Z1920,Z1920⟩,⟨(R u127 Z2846 127),(R (R Z6638 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4034,Z7419,(R u79 Z328 79)⟩,⟨Z1285,Z4992,Z1285,Z1285⟩,⟨(R (R u106 Z2187 106) u122 122),Z5914,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6839,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4346,(R Z7622 u122 122),(R u79 Z545 79)⟩,⟨Z1480,(R Z5143 u78 78),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6158,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3333,(R (R (R Z6975 u40 40) u92 92) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u79 Z746 79),(R Z4546 u60 60),(R (R (R Z7749 u40 40) u104 104) u108 108),(R u79 Z746 79)⟩,⟨Z1761,(R Z5519 u60 60),Z1761,Z1761⟩,⟨(R u113 Z2632 113),Z6438,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3581,(R (R Z7100 u40 40) u104 104),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R (R (R Z7153 u40 40) u104 104) u108 108),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R Z4616 u60 60),(R Z7782 u108 108),(R u15 Z767 15)⟩,⟨Z1818,Z5555,Z1818,Z1818⟩,⟨Z2687,Z6494,Z2687,Z2687⟩⟩,⟨⟨Z185,Z3829,(R Z7270 u82 82),Z185⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z4874 u60 60),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z1959,Z5755,Z1959,Z1959⟩,⟨(R u88 Z2903 88),(R Z6698 u122 122),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u88 Z393 88),Z4098,(R Z7460 u122 122),(R u88 Z393 88)⟩,⟨Z1306,Z5024,Z1306,Z1306⟩,⟨Z2260,(R (R Z6004 u40 40) u104 104),Z2260,Z2260⟩,⟨(R u63 Z3234 63),Z6886,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4406,(R (R (R Z7669 u40 40) u92 92) u104 104),(R (R Z614 u92 92) u108 108)⟩,⟨(R u126 Z1530 126),(R (R Z5181 u60 60) u78 78),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u49 Z2518 49),(R Z6212 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,Z6995,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,(R (R Z7190 u82 82) u92 92),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4700,(R (R (R Z7824 u40 40) u104 104) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5604,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2738 113),(R Z6566 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z244,Z3880,(R (R Z7292 u82 82) u122 122),Z244⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4915 u78 78),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2001 u40 40),(R Z5784 u60 60),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R (R Z2988 u42 42) u60 60) u62 62),(R (R Z6741 u40 40) u104 104),(R (R (R Z2988 u42 42) u60 60) u62 62),(R (R (R Z2988 u42 42) u60 60) u62 62)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4148 u78 78),(R Z7572 u92 92),(R u65 Z447 65)⟩,⟨Z1356,(R Z5092 u78 78),Z1356,Z1356⟩,⟨Z2343,Z6050,Z2343,Z2343⟩,⟨(R u127 Z3257 127),(R (R Z6912 u82 82) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z678,(R Z4462 u60 60),Z7697,Z678⟩,⟨Z1629,(R Z5441 u60 60),Z1629,Z1629⟩,⟨(R u113 Z2538 113),(R Z6276 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3488,(R (R Z7019 u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R Z7225 u82 82),(R u1 Z89 1)⟩,⟨Z961,Z4748,Z961,Z961⟩,⟨Z1899,Z5659,Z1899,Z1899⟩,⟨(R u126 Z2793 126),(R (R Z6603 u40 40) u104 104),(R u126 Z2793 126),(R u126 Z2793 126)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4002,(R (R Z7370 u40 40) u104 104),(R (R Z298 u78 78) u86 86)⟩,⟨Z1248,Z4974,Z1248,Z1248⟩,⟨(R u106 Z2113 106),(R Z5833 u60 60),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z6786 u40 40) u104 104),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z499,Z4318,(R (R Z7598 u40 40) u104 104),Z499⟩,⟨(R (R Z1416 u20 20) u60 60),(R Z5118 u78 78),(R (R Z1416 u20 20) u60 60),(R (R Z1416 u20 20) u60 60)⟩,⟨(R u126 Z2382 126),(R Z6100 u122 122),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 Z3297 127),(R Z6945 u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4516,(R Z7729 u122 122),(R u15 Z728 15)⟩,⟨(R Z1733 u42 42),Z5499,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6348 u122 122),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3531,(R (R Z7048 u82 82) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z152,Z3767,(R Z7248 u82 82),Z152⟩,⟨Z1069,Z4818,Z1069,Z1069⟩,⟨Z1929,Z5714,Z1929,Z1929⟩,⟨(R u127 Z2852 127),(R (R Z6643 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4041 u60 60),(R Z7424 u92 92),(R u79 Z340 79)⟩,⟨Z1289,(R Z5000 u60 60),Z1289,Z1289⟩,⟨Z2193,Z5958,Z2193,Z2193⟩,⟨(R u127 Z3165 127),(R Z6847 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4356,(R (R (R Z7636 u40 40) u92 92) u104 104),(R u79 Z556 79)⟩,⟨Z1494,(R Z5148 u78 78),Z1494,Z1494⟩,⟨Z2467,(R Z6174 u82 82),Z2467,Z2467⟩,⟨Z3352,(R Z6979 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z750 79),Z4558,(R (R (R Z7753 u40 40) u104 104) u122 122),(R u79 Z750 79)⟩,⟨Z1786,Z5527,Z1786,Z1786⟩,⟨(R u113 Z2636 113),(R Z6450 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3587,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R (R (R Z7157 u40 40) u104 104) u122 122),(R u65 Z24 65)⟩,⟨(R u79 Z791 79),Z4636,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u79 Z791 79)⟩,⟨Z1826,(R Z5564 u60 60),Z1826,Z1826⟩,⟨(R u84 Z2691 84),(R Z6530 u122 122),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z194,Z3837,(R (R (R Z7275 u40 40) u82 82) u104 104),Z194⟩,⟨Z1129,(R Z4892 u60 60),Z1129,Z1129⟩,⟨Z1969,(R Z5759 u60 60),Z1969,Z1969⟩,⟨(R u49 Z2921 49),(R Z6712 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4111,(R (R Z7470 u40 40) u104 104),(R u1 Z408 1)⟩,⟨Z1320,Z5033,Z1320,Z1320⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z6012 u108 108),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u63 Z3241 63),(R Z6896 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z618,(R Z4413 u60 60),(R (R Z7673 u92 92) u108 108),Z618⟩,⟨Z1553,(R Z5187 u78 78),Z1553,Z1553⟩,⟨(R u113 Z2526 113),(R Z6226 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3437,Z7001,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3686,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u1 Z41 1)⟩,⟨Z934,(R Z4714 u60 60),(R (R Z7828 u40 40) u104 104),Z934⟩,⟨(R (R Z1869 u104 104) u108 108),Z5614,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2745 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z262,Z3895,Z7305,Z262⟩,⟨(R u88 Z1218 88),Z4952,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2025 u104 104),(R Z5805 u60 60),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3018,(R Z6751 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z459,(R Z4158 u78 78),(R (R Z7577 u92 92) u122 122),Z459⟩,⟨Z1381,(R (R Z5100 u60 60) u78 78),Z1381,Z1381⟩,⟨Z2348,Z6062,Z2348,Z2348⟩,⟨(R u127 Z3261 127),Z6917,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z684,Z4476,(R (R Z7705 u40 40) u104 104),Z684⟩,⟨(R u88 Z1647 88),(R Z5452 u60 60),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2543 49),Z6299,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3495,(R Z7026 u122 122),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3745,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u1 Z104 1)⟩,⟨(R u84 Z1006 84),(R Z4757 u78 78),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1906,Z5669,Z1906,Z1906⟩,⟨(R u63 Z2808 63),(R Z6626 u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4012,(R (R Z7380 u40 40) u104 104),(R u15 Z305 15)⟩,⟨Z1262,Z4980,Z1262,Z1262⟩,⟨(R u106 Z2167 106),(R Z5855 u60 60),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z3122 u92 92) u108 108),(R (R Z6824 u92 92) u108 108),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R Z506 u78 78),Z4326,(R Z7607 u108 108),(R Z506 u78 78)⟩,⟨Z1447,(R Z5128 u78 78),Z1447,Z1447⟩,⟨(R u126 (R u106 Z2391 106) 126),(R Z6122 u92 92),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3318,Z6962,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),Z4524,(R (R Z7734 u40 40) u104 104),(R u15 Z735 15)⟩,⟨(R Z1737 u42 42),(R Z5506 u60 60),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2598 49),Z6410,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3542,(R (R Z7061 u40 40) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3774,(R (R Z7252 u82 82) u108 108),(R Z164 u20 20)⟩,⟨(R Z1074 u86 86),(R Z4824 u60 60),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1933,Z5721,Z1933,Z1933⟩,⟨(R Z2880 u40 40),(R (R Z6648 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4052 u78 78),(R (R Z7429 u92 92) u108 108),(R u79 Z346 79)⟩,⟨Z1294,Z5006,Z1294,Z1294⟩,⟨Z2229,Z5970,Z2229,Z2229⟩,⟨(R u126 Z3213 126),(R (R Z6856 u40 40) u104 104),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z567,(R Z4364 u60 60),(R Z7644 u92 92),Z567⟩,⟨Z1499,(R Z5154 u78 78),Z1499,Z1499⟩,⟨(R Z2478 u40 40),(R (R Z6188 u82 82) u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3359,Z6983,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z754 79),Z4576,(R Z7761 u108 108),(R u79 Z754 79)⟩,⟨Z1796,Z5532,Z1796,Z1796⟩,⟨Z2659,(R Z6460 u92 92),Z2659,Z2659⟩,⟨Z3596,(R Z7116 u92 92),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R Z7132 u108 108),(R u1 Z5 1)⟩,⟨(R u15 Z760 15),Z4590,Z7774,(R u15 Z760 15)⟩,⟨Z1808,(R Z5540 u60 60),Z1808,Z1808⟩,⟨(R (R Z2672 u20 20) u60 60),(R Z6472 u92 92),(R (R Z2672 u20 20) u60 60),(R (R Z2672 u20 20) u60 60)⟩⟩,⟨⟨(R u84 Z173 84),Z3800,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u84 Z173 84)⟩,⟨(R u22 Z1084 22),Z4849,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1944,Z5739,Z1944,Z1944⟩,⟨(R (R Z2885 u24 24) u40 40),Z6662,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4075,(R Z7439 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1299,Z5012,Z1299,Z1299⟩,⟨(R Z2237 u108 108),Z5990,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 (R Z3224 u122 122) 126),(R (R Z6866 u40 40) u104 104),(R u126 (R Z3224 u122 122) 126),(R u126 (R Z3224 u122 122) 126)⟩⟩,⟨⟨Z585,Z4382,(R (R (R Z7653 u40 40) u92 92) u104 104),Z585⟩,⟨Z1506,(R Z5161 u78 78),Z1506,Z1506⟩,⟨(R Z2504 u104 104),(R Z6200 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3393,Z6988,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R (R Z7176 u82 82) u92 92),(R u65 Z29 65)⟩,⟨Z811,Z4680,Z7806,Z811⟩,⟨Z1834,Z5581,Z1834,Z1834⟩,⟨(R u49 Z2706 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3848,(R (R Z7282 u82 82) u122 122),(R u65 Z226 65)⟩,⟨(R u88 Z1156 88),(R Z4901 u60 60),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z1974 u104 104),Z5775,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2952 113),Z6720,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4132 u78 78),(R Z7479 u108 108),(R u1 Z426 1)⟩,⟨(R (R Z1339 u82 82) u122 122),Z5048,(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨Z2315,(R Z6028 u122 122),Z2315,Z2315⟩,⟨(R u127 Z3250 127),(R (R Z6905 u82 82) u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4440,(R (R (R Z7681 u92 92) u108 108) u122 122),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5421,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),Z6244,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,(R Z7008 u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3704,(R (R Z7215 u82 82) u92 92),(R u65 Z62 65)⟩,⟨(R Z941 u20 20),Z4736,(R Z7834 u108 108),(R Z941 u20 20)⟩,⟨Z1879,(R Z5645 u60 60),Z1879,Z1879⟩,⟨(R u22 Z2766 22),(R Z6584 u108 108),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨Z269,(R Z3980 u78 78),Z7349,Z269⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4963,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2095,(R Z5814 u60 60),Z2095,Z2095⟩,⟨(R u127 Z3051 127),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4176 u78 78),Z7589,(R Z482 u42 42)⟩,⟨(R Z1390 u92 92),(R Z5106 u78 78),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2369 u42 42) u62 62),(R (R Z6075 u40 40) u104 104),(R (R Z2369 u42 42) u62 62),(R (R Z2369 u42 42) u62 62)⟩,⟨(R u63 Z3274 63),(R Z6934 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z692,Z4492,(R (R Z7714 u40 40) u104 104),Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5470,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),Z6314,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3506,(R Z7036 u122 122),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R Z7238 u82 82),(R u65 Z126 65)⟩,⟨(R u22 Z1027 22),Z4799,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1917,Z5698,Z1917,Z1917⟩,⟨(R u127 Z2834 127),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4026,(R (R Z7391 u108 108) u122 122),(R u15 Z317 15)⟩,⟨Z1274,Z4988,Z1274,Z1274⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5864 u60 60),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6830,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4336,(R (R Z7615 u40 40) u104 104),(R u79 Z539 79)⟩,⟨Z1471,(R Z5138 u78 78),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6144 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,(R Z6972 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),Z4540,(R Z7743 u108 108),(R u79 Z743 79)⟩,⟨(R u106 Z1753 106),Z5516,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2622 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3566,Z7080,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R (R Z7138 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z764 15),Z4606,(R (R Z7779 u40 40) u104 104),(R u15 Z764 15)⟩,⟨Z1814,Z5547,Z1814,Z1814⟩,⟨(R u84 Z2682 84),(R Z6488 u92 92),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u84 Z181 84),Z3823,(R (R Z7264 u82 82) u122 122),(R u84 Z181 84)⟩,⟨(R u22 Z1094 22),Z4859,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1956,Z5747,Z1956,Z1956⟩,⟨Z2896,(R Z6678 u108 108),Z2896,Z2896⟩⟩,⟨⟨(R u88 Z385 88),Z4086,Z7451,(R u88 Z385 88)⟩,⟨Z1303,(R Z5019 u60 60),Z1303,Z1303⟩,⟨Z2247,Z5998,Z2247,Z2247⟩,⟨(R u126 (R Z3228 u122 122) 126),(R (R Z6877 u108 108) u122 122),(R u126 (R Z3228 u122 122) 126),(R u126 (R Z3228 u122 122) 126)⟩⟩,⟨⟨Z602,Z4400,(R Z7665 u92 92),Z602⟩,⟨(R u22 Z1514 22),(R (R Z5170 u60 60) u78 78),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2511 49),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3403,Z6992,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,(R Z7186 u82 82),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4694,(R (R Z7820 u40 40) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1848,(R Z5596 u60 60),Z1848,Z1848⟩,⟨(R u113 Z2731 113),(R Z6552 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R (R (R Z7286 u82 82) u108 108) u122 122),(R u65 Z237 65)⟩,⟨(R u88 Z1162 88),(R Z4910 u78 78),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1989,Z5780,Z1989,Z1989⟩,⟨(R u113 Z2958 113),(R Z6731 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4142 u78 78),(R Z7569 u92 92),(R u65 Z440 65)⟩,⟨Z1344,(R Z5054 u60 60),Z1344,Z1344⟩,⟨Z2326,Z6040,Z2326,Z2326⟩,⟨(R u127 Z3254 127),(R Z6909 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4456,Z7691,(R u79 Z660 79)⟩,⟨Z1606,Z5427,Z1606,Z1606⟩,⟨(R u113 Z2535 113),(R (R Z6266 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3464,(R (R Z7016 u40 40) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3726,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u65 Z68 65)⟩,⟨(R u84 Z951 84),Z4742,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1894,Z5653,Z1894,Z1894⟩,⟨(R u126 Z2781 126),(R Z6598 u122 122),(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R Z295 u78 78),Z3996,Z7360,(R Z295 u78 78)⟩,⟨Z1239,Z4970,Z1239,Z1239⟩,⟨(R Z2108 u42 42),Z5829,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3062 127),(R (R Z6772 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z488,(R (R Z4184 u60 60) u78 78),Z7595,Z488⟩,⟨Z1397,(R Z5112 u78 78),Z1397,Z1397⟩,⟨(R u126 Z2377 126),Z6090,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z6939 u40 40) u104 104),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z696,(R Z4506 u60 60),(R Z7725 u108 108),Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5484,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2568 113),(R Z6330 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3525,(R Z7042 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R Z7245 u82 82),(R u65 Z130 65)⟩,⟨Z1063,Z4815,Z1063,Z1063⟩,⟨Z1922,Z5708,Z1922,Z1922⟩,⟨(R u127 Z2847 127),(R (R Z6639 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4036,Z7421,(R u79 Z331 79)⟩,⟨Z1286,Z4993,Z1286,Z1286⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R Z5927 u40 40) u104 104),(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R u127 Z3162 127),(R (R Z6841 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4348,(R Z7623 u108 108),(R u79 Z550 79)⟩,⟨Z1481,(R Z5144 u78 78),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6166 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3335,(R Z6976 u92 92),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z747 79),(R Z4548 u60 60),(R (R Z7750 u40 40) u104 104),(R u79 Z747 79)⟩,⟨Z1765,Z5521,Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z6442,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3582,(R Z7102 u108 108),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R (R Z7154 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z768 15),Z4628,(R Z7789 u108 108),(R u15 Z768 15)⟩,⟨Z1820,Z5556,Z1820,Z1820⟩,⟨(R u84 Z2688 84),(R (R Z6506 u40 40) u104 104),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u84 Z186 84),Z3830,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u84 Z186 84)⟩,⟨(R (R u22 Z1099 22) u24 24),Z4878,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z1960,Z5756,Z1960,Z1960⟩,⟨(R Z2906 u104 104),Z6702,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u88 Z396 88),Z4100,(R (R Z7461 u40 40) u104 104),(R u88 Z396 88)⟩,⟨Z1307,Z5025,Z1307,Z1307⟩,⟨(R (R Z2263 u42 42) u60 60),Z6006,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u63 Z3235 63),(R Z6889 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4408,(R (R (R Z7670 u40 40) u92 92) u104 104),(R (R Z615 u92 92) u108 108)⟩,⟨(R u126 Z1533 126),(R Z5183 u78 78),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u49 Z2520 49),(R (R Z6214 u82 82) u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3418,(R Z6996 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R Z7191 u82 82),(R u1 Z38 1)⟩,⟨(R u22 Z882 22),(R Z4704 u60 60),(R (R (R Z7825 u40 40) u104 104) u108 108),(R u22 Z882 22)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5605,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2739 113),(R Z6568 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z247,Z3881,Z7294,Z247⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4917 u78 78),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2002 u40 40),(R Z5786 u60 60),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2989 u42 42) u60 60),Z6744,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4152 u78 78),(R (R Z7573 u92 92) u108 108),(R u65 Z449 65)⟩,⟨Z1361,(R Z5093 u78 78),Z1361,Z1361⟩,⟨Z2344,Z6052,Z2344,Z2344⟩,⟨(R u127 Z3258 127),(R Z6914 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z679,(R Z4464 u60 60),(R (R Z7698 u40 40) u104 104),Z679⟩,⟨(R Z1630 u24 24),Z5449,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2540 113),Z6280,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3489,(R (R Z7020 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3738,(R (R Z7226 u82 82) u122 122),(R u1 Z90 1)⟩,⟨Z969,(R Z4749 u60 60),Z969,Z969⟩,⟨Z1900,Z5660,Z1900,Z1900⟩,⟨(R u126 Z2796 126),(R (R Z6604 u40 40) u104 104),(R u126 Z2796 126),(R u126 Z2796 126)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4006,(R (R Z7377 u40 40) u104 104),(R (R Z299 u78 78) u86 86)⟩,⟨Z1254,Z4975,Z1254,Z1254⟩,⟨(R u106 Z2115 106),(R Z5835 u60 60),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z3119 u92 92) u122 122),Z6791,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u106 Z500 106),Z4320,Z7599,(R u106 Z500 106)⟩,⟨(R (R Z1418 u20 20) u60 60),(R Z5124 u78 78),(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨(R u106 Z2385 106),(R Z6102 u82 82),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3298 127),(R Z6959 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4518,Z7730,(R u15 Z730 15)⟩,⟨(R Z1734 u42 42),(R Z5501 u60 60),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2594,(R Z6402 u92 92),Z2594,Z2594⟩,⟨Z3536,(R Z7051 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z154,Z3769,(R Z7249 u82 82),Z154⟩,⟨(R Z1070 u86 86),Z4821,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1930,(R Z5715 u60 60),Z1930,Z1930⟩,⟨Z2855,(R (R Z6644 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),(R Z4042 u60 60),(R Z7425 u92 92),(R u79 Z341 79)⟩,⟨Z1290,Z5002,Z1290,Z1290⟩,⟨Z2197,Z5960,Z2197,Z2197⟩,⟨(R u127 Z3166 127),(R (R Z6849 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4358,(R (R Z7638 u92 92) u108 108),(R u79 Z557 79)⟩,⟨Z1495,(R Z5149 u78 78),Z1495,Z1495⟩,⟨(R Z2475 u40 40),(R Z6182 u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3353,(R Z6980 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z751 79),Z4560,(R Z7754 u108 108),(R u79 Z751 79)⟩,⟨Z1787,Z5528,Z1787,Z1787⟩,⟨Z2645,(R Z6452 u92 92),Z2645,Z2645⟩,⟨Z3589,(R Z7112 u92 92),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R Z7165 u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z792 79),Z4638,(R (R Z7799 u40 40) u104 104),(R u79 Z792 79)⟩,⟨Z1827,Z5572,Z1827,Z1827⟩,⟨(R u84 Z2692 84),(R Z6532 u122 122),(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R u1 Z201 1),Z3842,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u1 Z201 1)⟩,⟨(R Z1150 u24 24),Z4895,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1970,Z5762,Z1970,Z1970⟩,⟨(R u49 Z2927 49),Z6713,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4112,(R (R Z7471 u40 40) u104 104),(R u1 Z411 1)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5034 u60 60),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2295,Z6014,Z2295,Z2295⟩,⟨(R u63 Z3244 63),Z6899,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4415 u60 60),(R Z7674 u92 92),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5188 u60 60) u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6228 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,(R (R Z7002 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,(R Z7196 u82 82),(R u1 Z42 1)⟩,⟨Z935,(R Z4716 u60 60),(R (R (R Z7829 u40 40) u104 104) u122 122),Z935⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5615 u60 60),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2750,(R (R Z6576 u40 40) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u22 Z263 22),Z3915,(R (R Z7325 u40 40) u104 104),(R u22 Z263 22)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4955,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2027 u104 104),Z5807,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3037 63),(R (R Z6752 u82 82) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z460,(R Z4160 u78 78),(R Z7583 u108 108),Z460⟩,⟨Z1382,(R Z5102 u78 78),Z1382,Z1382⟩,⟨Z2350,Z6066,Z2350,Z2350⟩,⟨(R u127 Z3263 127),Z6921,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z688,Z4478,Z7706,Z688⟩,⟨(R Z1655 u92 92),Z5455,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2544 49),(R Z6302 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3496,(R Z7027 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3746,(R (R Z7232 u82 82) u92 92),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4758 u78 78),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1907,(R Z5670 u60 60),Z1907,Z1907⟩,⟨(R u63 Z2811 63),(R Z6628 u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4014,(R (R Z7381 u40 40) u104 104),(R u15 Z308 15)⟩,⟨Z1264,Z4981,Z1264,Z1264⟩,⟨(R u106 Z2169 106),Z5857,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u122 122),(R Z6825 u92 92),(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R (R Z3123 u92 92) u108 108) u122 122)⟩⟩,⟨⟨Z512,Z4328,(R Z7611 u122 122),Z512⟩,⟨Z1452,(R Z5130 u78 78),Z1452,Z1452⟩,⟨Z2401,(R Z6124 u92 92),Z2401,Z2401⟩,⟨Z3320,(R (R Z6964 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z738 15),Z4532,(R Z7736 u108 108),(R u15 Z738 15)⟩,⟨(R u106 Z1749 106),Z5509,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2607 49),Z6412,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3543,Z7069,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3793,(R Z7254 u82 82),(R Z165 u20 20)⟩,⟨Z1075,Z4832,Z1075,Z1075⟩,⟨Z1934,(R Z5723 u60 60),Z1934,Z1934⟩,⟨(R Z2881 u24 24),(R (R (R Z6650 u40 40) u104 104) u122 122),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z349,Z4062,(R Z7432 u92 92),Z349⟩,⟨Z1295,Z5007,Z1295,Z1295⟩,⟨Z2230,Z5978,Z2230,Z2230⟩,⟨(R u126 Z3217 126),(R Z6858 u108 108),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨Z573,Z4370,(R (R (R Z7645 u40 40) u92 92) u104 104),Z573⟩,⟨Z1500,(R (R Z5155 u60 60) u78 78),Z1500,Z1500⟩,⟨(R Z2479 u40 40),(R Z6192 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3372,Z6984,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z755 79),Z4580,(R (R Z7762 u108 108) u122 122),(R u79 Z755 79)⟩,⟨Z1797,Z5533,Z1797,Z1797⟩,⟨(R Z2668 u60 60),(R Z6464 u92 92),(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3613,(R (R Z7117 u92 92) u122 122),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,Z7134,(R u1 Z6 1)⟩,⟨(R u15 Z761 15),Z4592,(R (R Z7776 u40 40) u104 104),(R u15 Z761 15)⟩,⟨Z1809,Z5542,Z1809,Z1809⟩,⟨(R (R Z2673 u20 20) u60 60),(R (R Z6474 u92 92) u108 108),(R (R Z2673 u20 20) u60 60),(R (R Z2673 u20 20) u60 60)⟩⟩,⟨⟨(R u84 Z175 84),Z3810,(R Z7259 u82 82),(R u84 Z175 84)⟩,⟨(R u22 Z1085 22),Z4851,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z1948 u40 40),(R Z5741 u60 60),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2886,(R Z6669 u122 122),Z2886,Z2886⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4076,Z7442,(R (R Z378 u24 24) u40 40)⟩,⟨Z1300,Z5013,Z1300,Z1300⟩,⟨(R Z2238 u108 108),Z5992,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 (R Z3225 u122 122) 126),(R (R Z6867 u40 40) u104 104),(R u126 (R Z3225 u122 122) 126),(R u126 (R Z3225 u122 122) 126)⟩⟩,⟨⟨Z588,Z4384,(R (R Z7655 u92 92) u108 108),Z588⟩,⟨(R u22 Z1508 22),(R Z5162 u78 78),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6202 u82 82),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3395,Z6989,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R Z7177 u82 82),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4684,(R Z7817 u122 122),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1838,(R Z5582 u60 60),Z1838,Z1838⟩,⟨(R u49 Z2707 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3849,(R (R Z7283 u82 82) u108 108),(R u65 Z227 65)⟩,⟨(R u88 Z1158 88),(R Z4906 u78 78),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1975,Z5776,Z1975,Z1975⟩,⟨(R u113 Z2953 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z429,(R Z4134 u78 78),(R Z7481 u108 108),Z429⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),(R Z5049 u60 60),(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨Z2317,Z6030,Z2317,Z2317⟩,⟨(R u127 Z3251 127),(R Z6906 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4446,(R (R Z7687 u92 92) u122 122),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5422,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6248 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,(R (R Z7009 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,(R Z7216 u82 82),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),Z4737,(R (R Z7847 u108 108) u122 122),(R u84 Z948 84)⟩,⟨Z1885,Z5647,Z1885,Z1885⟩,⟨(R u22 Z2769 22),Z6588,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z277,Z3990,Z7351,Z277⟩,⟨Z1235,(R Z4964 u60 60),Z1235,Z1235⟩,⟨Z2102,Z5824,Z2102,Z2102⟩,⟨(R u127 Z3056 127),(R (R Z6759 u82 82) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4178 u78 78),(R (R Z7590 u40 40) u104 104),(R Z483 u42 42)⟩,⟨(R Z1392 u92 92),(R Z5107 u78 78),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2370 u42 42),(R (R Z6076 u40 40) u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6935,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z693,Z4494,(R (R Z7715 u40 40) u104 104),Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5471 u60 60),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z6322 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3517,(R Z7038 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R Z7240 u82 82),(R u65 Z127 65)⟩,⟨(R u22 Z1032 22),Z4801,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1918,(R Z5700 u60 60),Z1918,Z1918⟩,⟨(R u127 Z2837 127),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4028,(R Z7411 u92 92),(R u15 Z318 15)⟩,⟨Z1282,(R Z4989 u60 60),Z1282,Z1282⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),(R Z5866 u60 60),(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z6832 u40 40) u104 104),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4338,(R (R (R Z7617 u40 40) u104 104) u122 122),(R u79 Z543 79)⟩,⟨Z1478,(R Z5139 u78 78),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6152 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3328,(R Z6973 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z744 79),Z4542,(R Z7747 u122 122),(R u79 Z744 79)⟩,⟨(R u106 Z1755 106),Z5517,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2623 113),(R (R Z6424 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3575,(R Z7095 u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R (R Z7145 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u15 Z765 15),Z4608,(R (R Z7780 u40 40) u104 104),(R u15 Z765 15)⟩,⟨Z1815,Z5548,Z1815,Z1815⟩,⟨(R u84 Z2683 84),(R (R Z6490 u92 92) u122 122),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u84 Z183 84),Z3826,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u84 Z183 84)⟩,⟨(R u22 Z1095 22),Z4865,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1957,(R Z5748 u60 60),Z1957,Z1957⟩,⟨(R u88 Z2898 88),(R (R Z6686 u108 108) u122 122),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z390,Z4088,(R (R Z7454 u40 40) u104 104),Z390⟩,⟨Z1304,Z5021,Z1304,Z1304⟩,⟨Z2249,(R (R Z6002 u40 40) u104 104),Z2249,Z2249⟩,⟨(R u126 (R Z3229 u122 122) 126),(R Z6882 u122 122),(R u126 (R Z3229 u122 122) 126),(R u126 (R Z3229 u122 122) 126)⟩⟩,⟨⟨(R Z612 u92 92),Z4402,(R (R (R Z7667 u40 40) u92 92) u104 104),(R Z612 u92 92)⟩,⟨(R u22 Z1517 22),(R Z5179 u78 78),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2514 49),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3410,Z6993,Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z35,Z3670,(R (R Z7187 u82 82) u122 122),Z35⟩,⟨(R u113 (R u65 Z853 65) 113),Z4696,(R (R (R Z7822 u40 40) u104 104) u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1854,Z5598,Z1854,Z1854⟩,⟨(R u113 Z2732 113),Z6558,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3868,(R Z7290 u82 82),(R u65 Z238 65)⟩,⟨Z1167,(R Z4911 u78 78),Z1167,Z1167⟩,⟨Z1990,(R Z5781 u60 60),Z1990,Z1990⟩,⟨(R Z2961 u122 122),(R Z6736 u92 92),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4144 u78 78),(R Z7570 u92 92),(R u65 Z441 65)⟩,⟨Z1349,(R Z5088 u78 78),Z1349,Z1349⟩,⟨Z2329,Z6042,Z2329,Z2329⟩,⟨(R u127 Z3255 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z669 u78 78),Z4458,(R Z7692 u108 108),(R Z669 u78 78)⟩,⟨(R Z1627 u24 24),Z5428,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2536 113),(R (R Z6268 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,(R (R (R Z7017 u40 40) u104 104) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,(R Z7221 u82 82),(R u65 Z70 65)⟩,⟨(R u84 Z952 84),Z4746,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1896,Z5654,Z1896,Z1896⟩,⟨(R u126 Z2787 126),(R Z6600 u122 122),(R u126 Z2787 126),(R u126 Z2787 126)⟩⟩,⟨⟨(R Z296 u86 86),Z3998,(R (R Z7363 u40 40) u104 104),(R Z296 u86 86)⟩,⟨Z1242,Z4971,Z1242,Z1242⟩,⟨(R u106 Z2110 106),(R Z5830 u60 60),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3063 127),(R Z6781 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4314,(R Z7596 u122 122),(R u106 Z489 106)⟩,⟨Z1400,(R (R Z5113 u60 60) u78 78),Z1400,Z1400⟩,⟨(R u106 Z2379 106),Z6094,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3295 127),Z6940,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z697,(R Z4508 u60 60),(R (R Z7726 u108 108) u122 122),Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5486 u60 60),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2570 113),Z6338,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3527,(R Z7043 u82 82),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z139,Z3764,(R Z7246 u82 82),Z139⟩,⟨Z1064,Z4816,Z1064,Z1064⟩,⟨Z1923,Z5711,Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R (R Z6640 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4038,(R Z7422 u122 122),(R u79 Z334 79)⟩,⟨Z1287,Z4998,Z1287,Z1287⟩,⟨Z2189,(R Z5951 u122 122),Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R Z6843 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4350,(R Z7624 u108 108),(R u79 Z551 79)⟩,⟨Z1482,(R Z5145 u78 78),Z1482,Z1482⟩,⟨Z2454,(R Z6168 u122 122),Z2454,Z2454⟩,⟨Z3341,(R (R Z6977 u92 92) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z748 79),Z4554,(R (R Z7751 u40 40) u104 104),(R u79 Z748 79)⟩,⟨Z1770,Z5522,Z1770,Z1770⟩,⟨(R u113 Z2634 113),(R Z6446 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3585,(R Z7106 u122 122),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R (R Z7155 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z789 79),Z4630,(R (R Z7790 u108 108) u122 122),(R u79 Z789 79)⟩,⟨Z1821,(R Z5557 u60 60),Z1821,Z1821⟩,⟨(R u84 Z2689 84),(R (R Z6507 u40 40) u104 104),(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u84 Z187 84),Z3831,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u84 Z187 84)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4879,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z1967,Z5757,Z1967,Z1967⟩,⟨Z2912,(R Z6706 u122 122),Z2912,Z2912⟩⟩,⟨⟨(R Z401 u104 104),Z4108,(R (R Z7468 u40 40) u104 104),(R Z401 u104 104)⟩,⟨Z1308,Z5026,Z1308,Z1308⟩,⟨(R Z2264 u42 42),Z6008,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u63 Z3238 63),Z6891,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4410,(R (R (R Z7671 u40 40) u92 92) u104 104),(R (R Z616 u92 92) u108 108)⟩,⟨(R u126 Z1539 126),(R Z5184 u78 78),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u49 Z2524 49),(R (R Z6216 u82 82) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,Z6999,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3682,(R Z7192 u82 82),(R u1 Z39 1)⟩,⟨(R Z888 u20 20),Z4710,(R (R (R (R Z7826 u40 40) u104 104) u108 108) u122 122),(R Z888 u20 20)⟩,⟨(R Z1867 u104 104),(R Z5606 u60 60),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2743 113),Z6570,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z256,Z3882,(R Z7295 u92 92),Z256⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4918 u78 78),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2015,(R Z5794 u60 60),Z2015,Z2015⟩,⟨(R (R Z2990 u42 42) u62 62),Z6746,(R (R Z2990 u42 42) u62 62),(R (R Z2990 u42 42) u62 62)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4154 u78 78),(R Z7574 u92 92),(R u65 Z450 65)⟩,⟨Z1364,(R Z5094 u78 78),Z1364,Z1364⟩,⟨Z2345,(R Z6056 u92 92),Z2345,Z2345⟩,⟨(R u127 Z3259 127),(R Z6915 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z680,Z4470,Z7699,Z680⟩,⟨(R Z1631 u24 24),Z5450,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2541,(R Z6292 u122 122),Z2541,Z2541⟩,⟨Z3491,(R (R (R Z7021 u40 40) u104 104) u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R (R Z7227 u82 82) u92 92),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4754 u78 78),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1901,(R Z5661 u60 60),Z1901,Z1901⟩,⟨(R Z2802 u86 86),Z6618,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z300,Z4008,(R (R (R Z7378 u40 40) u104 104) u108 108),Z300⟩,⟨Z1257,Z4976,Z1257,Z1257⟩,⟨(R u106 Z2116 106),Z5853,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R Z6811 u40 40) u104 104),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u106 Z501 106),Z4322,(R Z7600 u108 108),(R u106 Z501 106)⟩,⟨(R (R Z1419 u20 20) u60 60),(R (R Z5125 u60 60) u78 78),(R (R Z1419 u20 20) u60 60),(R (R Z1419 u20 20) u60 60)⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z6104 u82 82),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨(R u127 Z3300 127),Z6960,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4520,(R Z7732 u122 122),(R u15 Z732 15)⟩,⟨Z1735,Z5503,Z1735,Z1735⟩,⟨(R u49 Z2595 49),(R Z6404 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3538,(R (R Z7052 u82 82) u122 122),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z159,Z3771,(R (R (R Z7250 u40 40) u82 82) u104 104),Z159⟩,⟨(R Z1071 u86 86),Z4822,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1931,Z5719,Z1931,Z1931⟩,⟨Z2859,(R (R Z6646 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),(R Z4043 u60 60),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u79 Z343 79)⟩,⟨Z1292,Z5003,Z1292,Z1292⟩,⟨Z2198,(R Z5962 u82 82),Z2198,Z2198⟩,⟨(R u126 Z3211 126),Z6854,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨Z562,Z4360,(R Z7639 u92 92),Z562⟩,⟨Z1496,(R Z5151 u78 78),Z1496,Z1496⟩,⟨(R Z2476 u40 40),(R Z6184 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3355,(R (R Z6981 u92 92) u122 122),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z752 79),Z4568,Z7757,(R u79 Z752 79)⟩,⟨Z1788,Z5529,Z1788,Z1788⟩,⟨Z2647,(R Z6454 u92 92),Z2647,Z2647⟩,⟨Z3591,(R (R Z7113 u92 92) u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R (R Z7166 u108 108) u122 122),(R u65 Z26 65)⟩,⟨(R u79 Z793 79),Z4640,(R (R Z7800 u40 40) u104 104),(R u79 Z793 79)⟩,⟨Z1828,Z5577,Z1828,Z1828⟩,⟨(R u84 Z2693 84),Z6534,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3843,(R (R (R (R Z7277 u40 40) u82 82) u104 104) u122 122),(R u1 Z213 1)⟩,⟨(R Z1151 u24 24),(R Z4896 u60 60),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z1971 u104 104),Z5765,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2930 49),(R Z6714 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4114 u60 60),(R (R Z7472 u40 40) u104 104),(R u1 Z414 1)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u122 122),Z5042,(R (R (R Z1336 u82 82) u92 92) u122 122),(R (R (R Z1336 u82 82) u92 92) u122 122)⟩,⟨Z2300,Z6018,Z2300,Z2300⟩,⟨(R u63 Z3247 63),(R Z6901 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4422,(R (R Z7678 u92 92) u108 108),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5190 u60 60) u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),(R (R Z6230 u82 82) u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,Z7003,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3697,(R (R Z7197 u82 82) u108 108),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),(R Z4722 u60 60),(R (R Z7830 u40 40) u104 104),(R Z938 u20 20)⟩,⟨Z1871,Z5621,Z1871,Z1871⟩,⟨Z2753,Z6578,Z2753,Z2753⟩⟩,⟨⟨(R u22 Z264 22),Z3974,(R (R (R Z7336 u40 40) u92 92) u104 104),(R u22 Z264 22)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4956,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2028 u104 104),(R Z5809 u60 60),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3045 127),(R Z6753 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z471,(R Z4168 u78 78),Z7584,Z471⟩,⟨Z1387,(R Z5103 u78 78),Z1387,Z1387⟩,⟨Z2352,Z6068,Z2352,Z2352⟩,⟨Z3264,(R (R Z6925 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z689,Z4482,Z7710,Z689⟩,⟨Z1659,Z5460,Z1659,Z1659⟩,⟨(R u49 Z2545 49),(R Z6303 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3498,(R Z7028 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3747,(R (R (R Z7233 u82 82) u92 92) u108 108),(R u65 Z116 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z4759 u78 78),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z1911,Z5676,Z1911,Z1911⟩,⟨(R u63 Z2814 63),(R (R Z6630 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4016,(R (R (R Z7382 u40 40) u104 104) u122 122),(R u15 Z309 15)⟩,⟨Z1265,Z4982,Z1265,Z1265⟩,⟨(R u106 Z2171 106),(R Z5858 u60 60),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3124,(R Z6827 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),Z4330,(R (R Z7612 u40 40) u104 104),(R u15 Z518 15)⟩,⟨Z1465,(R Z5134 u78 78),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6130,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3324,Z6969,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z739 15),Z4534,Z7739,(R u15 Z739 15)⟩,⟨Z1750,Z5510,Z1750,Z1750⟩,⟨(R u49 Z2609 49),Z6414,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3553,(R Z7070 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3794,(R Z7255 u82 82),(R Z166 u20 20)⟩,⟨(R u22 Z1081 22),Z4834,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1941,Z5727,Z1941,Z1941⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6651 u40 40) u104 104) u122 122),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z4064,(R (R Z7433 u92 92) u122 122),Z353⟩,⟨Z1296,Z5008,Z1296,Z1296⟩,⟨Z2231,Z5980,Z2231,Z2231⟩,⟨(R u126 Z3218 126),(R (R Z6863 u40 40) u104 104),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨Z579,Z4374,(R (R Z7647 u92 92) u108 108),Z579⟩,⟨(R u22 Z1502 22),(R Z5157 u78 78),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6194 u82 82),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3373,(R (R Z6985 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z757 79),(R Z4581 u60 60),Z7766,(R u79 Z757 79)⟩,⟨Z1798,Z5537,Z1798,Z1798⟩,⟨(R (R Z2669 u20 20) u60 60),(R (R (R Z6466 u40 40) u92 92) u104 104),(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3614,(R (R Z7121 u40 40) u104 104),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35524 ok35524)
