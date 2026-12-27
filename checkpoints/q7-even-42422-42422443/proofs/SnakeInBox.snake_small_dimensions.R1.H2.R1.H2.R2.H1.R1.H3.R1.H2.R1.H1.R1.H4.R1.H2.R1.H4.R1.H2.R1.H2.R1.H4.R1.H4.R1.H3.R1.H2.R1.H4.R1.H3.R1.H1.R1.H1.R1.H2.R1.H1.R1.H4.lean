import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s35171 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 129753513033766) (lf 57349)) (node (lf 2214830105) (lf 1135030264486920288) (lf 2214830105) (lf 2214830105)) (node (lf 120410416455883) (lf 1008926175378800730) (lf 120410416455883) (lf 120410416455883)) (node (lf 9298240007368016167116) (lf 8707610875103090622472) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 909834881834975292) (lf 79791760533807327459983364)) (node (lf 1400973) (lf 783712100156669976) (lf 1400973) (lf 1400973)) (node (lf 14161584277) (lf 8855446067257749012544) (lf 14161584277) (lf 14161584277)) (node (lf 16443547829) (lf 747674507984289804) (lf 16443547829) (lf 16443547829))) (node (node (lf 13892968591) (lf 123158389325848) (lf 9003074072938827055186) (lf 13892968591)) (node (lf 135802102669479) (lf 1080977167783411736) (lf 135802102669479) (lf 135802102669479)) (node (lf 2072781) (lf 105015306240036) (lf 2072781) (lf 2072781)) (node (lf 17249050861) (lf 101165002326036) (lf 17249050861) (lf 17249050861))) (node (node (lf 48932092846089) (lf 927843788759089210) (lf 48932092846089) (lf 48932092846089)) (node (lf 1728707) (lf 981883686490947630) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 13556768842) (lf 7449927751) (lf 7449927751)) (node (lf 3391763) (lf 891820483057057828) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1597575) (lf 3391821) (lf 8560172049193664806954) (lf 1597575)) (node (lf 1335331) (lf 6862891436130552741904) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 9298059833138968330294) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040714415) (lf 8560117987306438590472) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 3506557) (lf 134148203937852) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 918829986595848216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 9298239989218691383372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 891789696731414540) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 918841536836894748) (lf 3422724115) (lf 3422724115)) (node (lf 12953526455) (lf 918833290499686428) (lf 12953526455) (lf 12953526455)) (node (lf 1585337444088922144) (lf 134153237332004) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105535) (lf 909808494495481876) (lf 2105535) (lf 2105535))) (node (node (lf 14698111123) (lf 963875879145439267) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768226848834) (lf 8855301942174068244526) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584161893) (lf 15839518828) (lf 7584161893) (lf 7584161893)) (node (lf 3473695) (lf 720932) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3211609) (lf 909824987169898546) (lf 4630683653)) (node (lf 1035927981531652258) (lf 864790094165835792) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1695823) (lf 8265060181606887161914) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837160) (lf 8707754990291166740488) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9887797112474236461066) (lf 864780748316999696) (lf 9002956971651933814852) (lf 9887797112474236461066)) (node (lf 102816619602099) (lf 864791188308672536) (lf 102816619602099) (lf 102816619602099)) (node (lf 1549291054346862616) (lf 1004410478170505224) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 140753999036600) (lf 111060070252556) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1220629) (lf 918829992434565166) (lf 1220629) (lf 1220629)) (node (lf 35738222026781) (lf 7600923335263932383260) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 1004418177570586674) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 945847186716147748) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361549) (lf 918844286085726280) (lf 10537361549) (lf 10537361549)) (node (lf 8486466157489704943750) (lf 1008906384169500726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266891) (lf 76974940848136) (lf 8255266891) (lf 8255266891)) (node (lf 3309867) (lf 9002776811174164250662) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 107764488110136) (lf 10134560903)) (node (lf 1400875) (lf 7600923328666862616592) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 8043699256020504772672) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 666609713080860684) (lf 2007157) (lf 2007157))) (node (node (lf 1140973575) (lf 13087703064) (lf 127556905664586) (lf 1140973575)) (node (lf 101167217918100) (lf 981890277923356696) (lf 101167217918100) (lf 101167217918100)) (node (lf 1843419) (lf 909832137485139980) (lf 1843419) (lf 1843419)) (node (lf 16846119099) (lf 909808493555646484) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 117660831875158) (lf 1237015) (lf 1237015)) (node (lf 11806208975238779568160) (lf 8855355975473992138780) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852630117) (lf 13154902084) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 882806686598234148) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614215221262) (lf 963883583041880142) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 110514274869385) (lf 1080969475765698624) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314408036) (lf 765686706262540296) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506491) (lf 91265371176998) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 90119) (lf 3211591) (lf 9003056034351061729318) (lf 90119)) (node (lf 2214797329) (lf 783705503086870544) (lf 2214797329) (lf 2214797329)) (node (lf 129206375243915) (lf 1135039059573309552) (lf 129206375243915) (lf 129206375243915)) (node (lf 7584211023) (lf 93467615510536) (lf 7584211023) (lf 7584211023))) (node (node (lf 900799099506311300) (lf 3228021) (lf 1098986069003108412) (lf 900799099506311300)) (node (lf 1433647) (lf 864776894657298456) (lf 1433647) (lf 1433647)) (node (lf 2007189) (lf 7896125307828606435400) (lf 2007189) (lf 2007189)) (node (lf 16443547829) (lf 8560036924712169029644) (lf 16443547829) (lf 16443547829))) (node (node (lf 10035172900632860393480) (lf 131954482479128) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7010591510958326464662) (lf 1135030259721961496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794719) (lf 122608700391460) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 945837291111677972) (lf 1056887) (lf 1056887))) (node (node (lf 84628054252196339615170568) (lf 1008913531397734458) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 97926681079912863791333380) (lf 6863008546213539004462) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 1098989372571549770) (lf 16040927463) (lf 16040927463)) (node (lf 3326229) (lf 1044942872669356068) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3408207) (lf 129753781469226) (lf 1335443)) (node (lf 417827) (lf 8855139796094808195088) (lf 417827) (lf 417827)) (node (lf 1495237412451287052) (lf 7896134305132256542774) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13577380161132323242088) (lf 9127297032) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476885643) (lf 3506559) (lf 891820484265033796) (lf 11476885643)) (node (lf 16174817455) (lf 1135002771930857496) (lf 16174817455) (lf 16174817455)) (node (lf 999917328870719638) (lf 9298239994716249522262) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577650871) (lf 76971720015884) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 981874339434151964) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 7084369465202851627036) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 14966636582) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 127553281785876) (lf 2056383) (lf 2056383))) (node (node (lf 8043618171440365453450) (lf 981890282822516800) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118211393167559) (lf 8265042160611307880494) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175145191) (lf 115455096979538) (lf 16175145191) (lf 16175145191)) (node (lf 3195173) (lf 1062964968028782628) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 127555295051826) (lf 13221568645)) (node (lf 3825524773) (lf 981883684477681680) (lf 3825524773) (lf 3825524773)) (node (lf 12322920488879339945998) (lf 8855446063959214129210) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896979) (lf 9002920909869565952008) (lf 7986896979) (lf 7986896979))) (node (node (lf 112709673787531) (lf 918823943845543952) (lf 8707908145663846449220) (lf 112709673787531)) (node (lf 133602810945683) (lf 1008906378532012056) (lf 133602810945683) (lf 133602810945683)) (node (lf 12765696389844703002650) (lf 12818907144) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8389615675) (lf 127552744914956) (lf 8389615675) (lf 8389615675))) (node (node (lf 1243008891927830546) (lf 1008913530592428078) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1423205656265465914) (lf 8855301932278463594524) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1990891) (lf 882810542673657912) (lf 1990891) (lf 1990891)) (node (lf 2105585) (lf 1098969576328445988) (lf 2105585) (lf 2105585))) (node (node (lf 10537312397) (lf 981894683016511560) (lf 10537312397) (lf 10537312397)) (node (lf 40136939708425) (lf 900822192135667770) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 8707493781512778776584) (lf 15906726091) (lf 15906726091)) (node (lf 3506479) (lf 97867675353126) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355835527) (lf 3539303) (lf 9002893914660080746552) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 8855301925681393827856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470512451469747699730) (lf 7896134310629814681664) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1675407238955417700) (lf 81373255860236) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5301723147) (lf 105564055535640) (lf 1062960569982320714) (lf 5301723147)) (node (lf 134152566751380) (lf 918844280247222296) (lf 134152566751380) (lf 134152566751380)) (node (lf 1794253) (lf 945832893937762316) (lf 1794253) (lf 1794253)) (node (lf 68727732084797) (lf 1044916484390027284) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 5838675991) (lf 138550546030716) (lf 5838675991) (lf 5838675991)) (node (lf 11806492703664705568800) (lf 8265105201110486532124) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564517) (lf 945863680263340100) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 101160975794212) (lf 3326217) (lf 3326217))) (node (node (lf 1564833) (lf 1135020366734786638) (lf 1564833) (lf 1564833)) (node (lf 110514207752328) (lf 963880283500363848) (lf 110514207752328) (lf 110514207752328)) (node (lf 13429788193594314358860) (lf 882780298319003656) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3277117) (lf 107763280150566) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 101166478721066) (lf 1106053)) (node (lf 6509830161) (lf 864770297587499024) (lf 6509830161) (lf 6509830161)) (node (lf 129207314768011) (lf 7379562420672666271798) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449731119) (lf 7231925392399170682888) (lf 7449731119) (lf 7449731119))) (node (node (lf 109960827576452) (lf 3252619) (lf 13556596796) (lf 109960827576452)) (node (lf 11142328850567594852390) (lf 1008892084880637976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48934106587207) (lf 8855365006862502707272) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798679) (lf 97865930522636) (lf 7986798679) (lf 7986798679))) (node (node (lf 1224996691971768328) (lf 783712101566103580) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9076653868811560468630) (lf 7527055294175667142684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 1826852) (lf 1843423) (lf 1843423)) (node (lf 1007679) (lf 107762072190996) (lf 1007679) (lf 1007679))) (node (node (lf 3959660571) (lf 900827140743299136) (lf 3959660571) (lf 3959660571)) (node (lf 15369576645) (lf 9297978763947629002798) (lf 15369576645) (lf 15369576645)) (node (lf 16040911047) (lf 1564760) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 13288128548) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3162451) (lf 7231952437086679138354) (lf 872488965)) (node (lf 1315106069256880132) (lf 7084333429808762830864) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130305886871749) (lf 7600923351756606799930) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657395039200723048) (lf 7305793433487435923464) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1155085) (lf 734172510832263184) (lf 7748542345840383574084) (lf 1155085)) (node (lf 131954281660560) (lf 109963242962968) (lf 131954281660560) (lf 131954281660560)) (node (lf 53332287348809) (lf 74773166325768) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248985321) (lf 7748515293456293724172) (lf 17248985321) (lf 17248985321))) (node (node (lf 12013707411) (lf 1080971123422527516) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109995) (lf 8855256896282189807644) (lf 138001260109995) (lf 138001260109995)) (node (lf 876579) (lf 1044940128319766570) (lf 876579) (lf 876579)) (node (lf 1958111) (lf 1062930883168370708) (lf 1958111) (lf 1958111))) (node (node (lf 33537050976269) (lf 1008913531800387648) (lf 33537050976269) (lf 33537050976269)) (node (lf 118210990497927) (lf 7896134300734210031662) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789388489) (lf 1099008064269221996) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326245) (lf 1062977062656868388) (lf 3326245) (lf 3326245)))) (node (node (node (lf 882786900221427845) (lf 3539291) (lf 882806686598266936) (lf 882786900221427845)) (node (lf 7046897703) (lf 7084369458605781860368) (lf 7046897703) (lf 7046897703)) (node (lf 131405532717199) (lf 7600959383852160712768) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 129751499767816) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537279629) (lf 1008913528579162128) (lf 127556637229126) (lf 10537279629)) (node (lf 8929061901273753084066) (lf 900822184887795736) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16846119123) (lf 1004418174752014344) (lf 16846119123) (lf 16846119123)) (node (lf 16980599027) (lf 8707809035685718540300) (lf 16980599027) (lf 16980599027))) (node (node (lf 99516339626131) (lf 102266662314042) (lf 99516339626131) (lf 99516339626131)) (node (lf 516155) (lf 7896107269240841109532) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 107764957872188) (lf 1990819) (lf 1990819)) (node (lf 17248821441) (lf 11408850980) (lf 17248821441) (lf 17248821441))) (node (node (lf 270351) (lf 1080973874818842696) (lf 270351) (lf 270351)) (node (lf 57730333745221) (lf 1080966177230815290) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846250187) (lf 7231790284410349322248) (lf 16846250187) (lf 16846250187)) (node (lf 3277107) (lf 7231952430489609371686) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7305658333200028598407) (lf 3260781) (lf 8707773031077955321912) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 8855337954478412857360) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 9298086860234290741312) (lf 14430134419) (lf 14430134419)) (node (lf 16443662517) (lf 891789696731217932) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731956875) (lf 112161125400600) (lf 134154512400466) (lf 9731956875)) (node (lf 93694038668630720082395158) (lf 1135017065582231576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14698520733) (lf 882810540257738772) (lf 14698520733) (lf 14698520733)) (node (lf 14020102025499227619388) (lf 8707610881700160389140) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12282159239) (lf 981884785264377910) (lf 12282159239) (lf 12282159239)) (node (lf 1597507) (lf 9298239962830412316700) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 1062957277017636932) (lf 15638241477) (lf 15638241477)) (node (lf 3293453) (lf 107756703416356) (lf 3293453) (lf 3293453))) (node (node (lf 1564827) (lf 1135024764781297750) (lf 1564827) (lf 1564827)) (node (lf 127556839309448) (lf 927853685504589900) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906726093) (lf 1044909887320260616) (lf 15906726093) (lf 15906726093)) (node (lf 3440961) (lf 108862791794726) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 1044928579018129450) (lf 1597573)) (node (lf 12953329809) (lf 1008885487810838544) (lf 12953329809) (lf 12953329809)) (node (lf 8634058123378647646346) (lf 8265006136212335362102) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 828737102253850632) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033271307) (lf 3219847) (lf 15570108476) (lf 5033271307)) (node (lf 16040452267) (lf 819750793317302296) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 8855446071655795523656) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023667) (lf 7453313345080875483148) (lf 2023667) (lf 2023667))) (node (node (lf 10805715085) (lf 864780749122306076) (lf 10805715085) (lf 10805715085)) (node (lf 3825655833) (lf 819754098697355292) (lf 3825655833) (lf 3825655833)) (node (lf 1843297) (lf 12818513956) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 8707745989688981749780) (lf 2105595) (lf 2105595))) (node (node (lf 10537361547) (lf 918841539252813888) (lf 10537361547) (lf 10537361547)) (node (lf 8412634141899923931268) (lf 7527136368864564609070) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 15570108511) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 1098987168514752548) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 107764085456946) (lf 1409392645)) (node (lf 56628540203047) (lf 8264925050528321617936) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906480325) (lf 9298023806540972556346) (lf 15906480325) (lf 15906480325)) (node (lf 16175194345) (lf 8560172030501967134728) (lf 16175194345) (lf 16175194345))) (node (node (lf 42332338626565) (lf 98965710725136) (lf 127556503011396) (lf 42332338626565)) (node (lf 11289668611578869858322) (lf 123157382692888) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1549291054346977352) (lf 860285394489851912) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 140753999134952) (lf 9002893890470824935436) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 12013756563) (lf 837765199141748782) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078634) (lf 8264979100320919928860) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925349) (lf 882810542271004722) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 91263491948580) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478020865789331144716) (lf 1135012667535654947) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8486466157489772093634) (lf 837769598329110582) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 630578718649188360) (lf 1925227) (lf 1925227)) (node (lf 3506473) (lf 7453250308979743342630) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 945857082320977976) (lf 4764803079)) (node (lf 7046733833) (lf 7379535378184181071888) (lf 7046733833) (lf 7046733833)) (node (lf 1071978770998050958) (lf 8855337980866691924032) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 1098953083654438920) (lf 16846315731) (lf 16846315731))) (node (node (lf 13758603405) (lf 89620666875928) (lf 1044943972181147718) (lf 13758603405)) (node (lf 101716973740181) (lf 900825483422728216) (lf 101716973740181) (lf 101716973740181)) (node (lf 16846119067) (lf 1098983321566609416) (lf 16846119067) (lf 16846119067)) (node (lf 16846315739) (lf 765693303332306964) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537312389) (lf 109964250480712) (lf 10537312389) (lf 10537312389)) (node (lf 1564859) (lf 7600977378459460927516) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 115455096930364) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 882803388063301668) (lf 3227907) (lf 3227907))) (node (node (lf 188431) (lf 1008918477656555596) (lf 188431) (lf 188431)) (node (lf 12101460469257547055112) (lf 927847088434823232) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1941613) (lf 666607517547266056) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 9002839861568947552294) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1677860873) (lf 3375473) (lf 129754720993336) (lf 1677860873)) (node (lf 15771984011) (lf 8855355968876922372112) (lf 15771984011) (lf 15771984011)) (node (lf 1728709) (lf 9298122889031309770816) (lf 1728709) (lf 1728709)) (node (lf 16980549861) (lf 1044912086343516172) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745222795) (lf 117658683621400) (lf 129757942218856) (lf 11745222795)) (node (lf 101717107957927) (lf 1008918473160097816) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843357) (lf 945837291984273428) (lf 1843357) (lf 1843357)) (node (lf 139105067245805) (lf 7453286327881157722132) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31337759285257) (lf 864793393975787578) (lf 31337759285257) (lf 31337759285257)) (node (lf 680003) (lf 900818893198131246) (lf 680003) (lf 680003)) (node (lf 1099008067021611204) (lf 13288333382) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3440913) (lf 5906071588) (lf 3440913) (lf 3440913))) (node (node (lf 1564815) (lf 1135026963804553306) (lf 1564815) (lf 1564815)) (node (lf 99739700883462732043010058) (lf 1080976072835465292) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177933) (lf 747672308961034248) (lf 16175177933) (lf 16175177933)) (node (lf 3547567) (lf 9002920926362240368678) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 134151559610406) (lf 90117)) (node (lf 2214830097) (lf 1135039058432458864) (lf 2214830097) (lf 2214830097)) (node (lf 129206509478091) (lf 1080983769416859738) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 9002758780282980319240) (lf 1957999) (lf 1957999))) (node (node (lf 110510650499207) (lf 3506545) (lf 13153894460) (lf 110510650499207)) (node (lf 1941675) (lf 98966515712024) (lf 1941675) (lf 1941675)) (node (lf 16443400341) (lf 9298167925027583557696) (lf 16443400341) (lf 16443400341)) (node (lf 2007221) (lf 7231871351402665394188) (lf 2007221) (lf 2007221))) (node (node (lf 7600842263877932630150) (lf 131948911812632) (lf 1099008059235991640) (lf 7600842263877932630150)) (node (lf 100617327796375) (lf 1080981565829988376) (lf 100617327796375) (lf 100617327796375)) (node (lf 1679517) (lf 122607492284452) (lf 1679517) (lf 1679517)) (node (lf 16980549869) (lf 882786895388966932) (lf 16980549869) (lf 16980549869))) (node (node (lf 84626873552489231146975240) (lf 963877535123947578) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1613893) (lf 1008905284255219758) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 945866985240674378) (lf 7986798663) (lf 7986798663)) (node (lf 3178773) (lf 13153894436) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3457357) (lf 111062083518506) (lf 1204363)) (node (lf 303139) (lf 7084252365015470014480) (lf 303139) (lf 303139)) (node (lf 59928551710733) (lf 7600977392753112088630) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855513644349823500462) (lf 9002839845076273135624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624254603) (lf 3539325) (lf 7453376426261984362564) (lf 13624254603)) (node (lf 1581231) (lf 927837185984806936) (lf 1581231) (lf 1581231)) (node (lf 103367511432038939215052822) (lf 9298239990318203011150) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880247) (lf 909804095509331980) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 927831143905607708) (lf 5570207763) (lf 5570207763)) (node (lf 12953526453) (lf 1008905283047260188) (lf 12953526453) (lf 12953526453)) (node (lf 12987084341976450662432) (lf 134155384815652) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056439) (lf 8707773011286746021908) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 963875884313002048) (lf 12550627467) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 9298023799943902789678) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258185) (lf 16376127604) (lf 7047258185) (lf 7047258185)) (node (lf 3490079) (lf 15570108452) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 9002920932959310135346) (lf 4630814725)) (node (lf 1035923583015338118) (lf 900818891184865296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 61028197556295) (lf 8855355991966666555450) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 111059801817096) (lf 1990771) (lf 1990771))) (node (node (lf 9887797112474035109892) (lf 864770297789153296) (lf 1044942872669519940) (lf 9887797112474035109892)) (node (lf 100617462112403) (lf 900819985864507416) (lf 100617462112403) (lf 100617462112403)) (node (lf 1794139) (lf 891817738707189768) (lf 1794139) (lf 1794139)) (node (lf 140753864818872) (lf 7748542315054057996300) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 15944596496403) (lf 963877534318641198) (lf 15944596496403) (lf 15944596496403)) (node (lf 68723839311931) (lf 7896071240443822080028) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 105015306551346) (lf 1990887) (lf 1990887)) (node (lf 2105597) (lf 91265370996772) (lf 2105597) (lf 2105597))) (node (node (lf 88521223348365) (lf 918844288233209928) (lf 88521223348365) (lf 88521223348365)) (node (lf 1646665) (lf 1080963978207559734) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 7748263089678137262088) (lf 7181262891) (lf 7181262891)) (node (lf 3326251) (lf 801731997163995174) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 882806687940509752) (lf 11208302727)) (node (lf 32438747488267) (lf 7896071233846752313360) (lf 32438747488267) (lf 32438747488267)) (node (lf 63228026183699) (lf 8265060184905422045248) (lf 63228026183699) (lf 63228026183699)) (node (lf 1675407238955417700) (lf 6124985642184786214924) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 3154255887) (lf 102265520603160) (lf 129755928952906) (lf 3154255887)) (node (lf 134152768102578) (lf 1008911876090232856) (lf 134152768102578) (lf 134152768102578)) (node (lf 15101288653) (lf 12818939916) (lf 15101288653) (lf 15101288653)) (node (lf 9298289549712696230074) (lf 9932406804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677910035) (lf 123157383241824) (lf 1677910035) (lf 1677910035)) (node (lf 11806492703664705601592) (lf 9298077833243826683932) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693637) (lf 13154115652) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 891813885987192868) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 1008919577168183374) (lf 1319067) (lf 1319067)) (node (lf 128106595147913) (lf 1135012671294242880) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429734148749317144652) (lf 801715503818375176) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3522875) (lf 1044926379994873894) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155655) (lf 3260743) (lf 801734196187250730) (lf 155655)) (node (lf 4362346521) (lf 98965710372880) (lf 4362346521) (lf 4362346521)) (node (lf 129207314800843) (lf 7084387493895012302902) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 8560054936911655288840) (lf 7584210991) (lf 7584210991))) (node (node (lf 900799099506311300) (lf 3277173) (lf 909835981346619452) (lf 900799099506311300)) (node (lf 25841409253391) (lf 900805692213133336) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443285653) (lf 8265060189303468556360) (lf 16443285653) (lf 16443285653)) (node (lf 2023543) (lf 9002758782482003574796) (lf 2023543) (lf 2023543))) (node (node (lf 1224988445433233416) (lf 138549404860440) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651925158) (lf 1135039055815114776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 108864469516324) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 81369766526996) (lf 1056879) (lf 1056879))) (node (node (lf 84628054252200188107210760) (lf 1080966176089964602) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11953940559313576148996) (lf 7527091332868290822190) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577798375) (lf 14094426194) (lf 16577798375) (lf 16577798375)) (node (lf 3375385) (lf 1062957271447273508) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597587) (lf 3457359) (lf 134151828045866) (lf 1597587)) (node (lf 1368227) (lf 9297861653864642740240) (lf 1368227) (lf 1368227)) (node (lf 1495254455082893324) (lf 8855446061760190873654) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 13577380161132323242088) (lf 74772696760328) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624369291) (lf 123158389325859) (lf 8707755023276515573828) (lf 13624369291)) (node (lf 1581201) (lf 100067638165528) (lf 1581201) (lf 1581201)) (node (lf 1108007568553951382) (lf 9298239996915272777818) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577896681) (lf 1098955282677465100) (lf 16577896681) (lf 16577896681))) (node (node (lf 82814444134824463330082835) (lf 1008895937198424092) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 94905178124558541550665754) (lf 7527091322972686172188) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 1004418176765280294) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 129752305074196) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 981890277923381312) (lf 1286173) (lf 1286173)) (node (lf 127007486189767) (lf 8855337970971087274030) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404873) (lf 1044950575089516626) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227941) (lf 1098993765584617508) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 129754318340146) (lf 10000375941)) (node (lf 2617548809) (lf 1008905282241953808) (lf 2617548809) (lf 2617548809)) (node (lf 12322920488879339913230) (lf 9298167921729048674362) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332403) (lf 115457848393736) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537246859) (lf 927831143100301328) (lf 8707773038774536716358) (lf 10537246859)) (node (lf 133603213631667) (lf 1080963973643681816) (lf 133603213631667) (lf 133603213631667)) (node (lf 12765696389844702937114) (lf 9127583752) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8255332443) (lf 129751768203276) (lf 8255332443) (lf 8255332443))) (node (node (lf 1243006692703223812) (lf 1080959579020197934) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1423205656064114716) (lf 9298023790048298139676) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1925315) (lf 12819300408) (lf 1925315) (lf 1925315)) (node (lf 2105569) (lf 93462515236900) (lf 2105569) (lf 2105569))) (node (node (lf 720662262378037388) (lf 1008916280780783688) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57730333745223) (lf 918836590645182522) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726059) (lf 666607514057605128) (lf 15906726059) (lf 15906726059)) (node (lf 3522863) (lf 8707664934791293583398) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 108863999754296) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 9298023783451228373008) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512453668770955282) (lf 8043708263219759530048) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 204517485224036) (lf 747674506507878412) (lf 204517485224036) (lf 204517485224036))) (node (node (lf 3154239495) (lf 105557613084696) (lf 1098989367538155594) (lf 3154239495)) (node (lf 134152768102548) (lf 981894675969933336) (lf 134152768102548) (lf 134152768102548)) (node (lf 2072795) (lf 105013292859412) (lf 2072795) (lf 2072795)) (node (lf 68727329366077) (lf 7231871355800711905300) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838921751) (lf 837769597188259894) (lf 5838921751) (lf 5838921751)) (node (lf 12953526433) (lf 8855401011470265925660) (lf 12953526433) (lf 12953526433)) (node (lf 6778560549) (lf 1004418178778546244) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 1044936275599491108) (lf 3178765) (lf 3178765))) (node (node (lf 1826977) (lf 981902379597906006) (lf 1826977) (lf 1826977)) (node (lf 1044945627757707400) (lf 1008916279774150728) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091627) (lf 891787497707962376) (lf 139104396091627) (lf 139104396091627)) (node (lf 3350935) (lf 8560172046994641551398) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 882798990016872490) (lf 1138821)) (node (lf 6510092321) (lf 900799095143333904) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478226456770) (lf 7527136373262611120182) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194347) (lf 97865662087176) (lf 16175194347) (lf 16175194347))) (node (node (lf 1138699) (lf 3277175) (lf 945866977925742652) (lf 1138699)) (node (lf 11142328850567594852366) (lf 1080949679992307736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426915254355) (lf 9298086864632337252424) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986798647) (lf 801717705391882252) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956877) (lf 98966986522652) (lf 9731956877) (lf 9731956877)) (node (lf 1515577) (lf 7895990175650529263644) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 115461539381284) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 7748515297854340235284) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 918839882200645667) (lf 6107144219) (lf 6107144219)) (node (lf 13490495621) (lf 7527109347266800336942) (lf 13490495621) (lf 13490495621)) (node (lf 16040911015) (lf 778328) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 945864778902454308) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3195219) (lf 101167015591986) (lf 1409359877)) (node (lf 1368103) (lf 7379481334988652527632) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 8043645209526441345082) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657395039200706664) (lf 7453367386077380771848) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 15944059559947) (lf 783715955024183312) (lf 909834882774548548) (lf 15944059559947)) (node (lf 1466419) (lf 112162266251288) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 122604673597448) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248985273) (lf 882782498684698636) (lf 17248985273) (lf 17248985273))) (node (node (lf 14161191059) (lf 1134996726765027356) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109979) (lf 7379535384781250838556) (lf 138001260109979) (lf 138001260109979)) (node (lf 942115) (lf 1098983323848310826) (lf 942115) (lf 942115)) (node (lf 1958079) (lf 765703198936973348) (lf 1958079) (lf 1958079))) (node (node (lf 10477894764999764770828) (lf 1080969471201902627) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 127007083520135) (lf 8855364992568851546158) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241481) (lf 5460866824533992112136) (lf 15638241481) (lf 15638241481)) (node (lf 3375401) (lf 1099005860212703268) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1105927) (lf 3318163) (lf 891813885987225656) (lf 1105927)) (node (lf 7046750217) (lf 7600878292670588829712) (lf 7046750217) (lf 7046750217)) (node (lf 131405532684431) (lf 7896107289032050409536) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 134149546344456) (lf 16443662515) (lf 16443662515))) (node (node (lf 13758505101) (lf 1080953530431176720) (lf 129755660517446) (lf 13758505101)) (node (lf 8929043885775664726162) (lf 918836583665713176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14698569883) (lf 122604674023432) (lf 14698569883) (lf 14698569883)) (node (lf 16980599019) (lf 1062926485121859596) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312403) (lf 105565196386339) (lf 10537312403) (lf 10537312403)) (node (lf 516151) (lf 8265042150715703230492) (lf 516151) (lf 516151)) (node (lf 1597603) (lf 108856349286460) (lf 1597603) (lf 1597603)) (node (lf 3162371) (lf 1044928579017981988) (lf 3162371) (lf 3162371))) (node (node (lf 778273) (lf 1135017070347386952) (lf 778273) (lf 778273)) (node (lf 48933166948361) (lf 1135009372759359546) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846250155) (lf 7305577260705321746440) (lf 16846250155) (lf 16846250155)) (node (lf 3309875) (lf 101166210285606) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1122313) (lf 3309933) (lf 115461069619256) (lf 1122313)) (node (lf 15772016811) (lf 9298059812248247402512) (lf 15772016811) (lf 15772016811)) (node (lf 16309248211) (lf 8043744292016778559552) (lf 16309248211) (lf 16309248211)) (node (lf 16980549875) (lf 9395535884) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956871) (lf 112163272884248) (lf 15570108504) (lf 9731956871)) (node (lf 93696104730989123407855654) (lf 927853678659469336) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980336797) (lf 909832138022010900) (lf 16980336797) (lf 16980336797)) (node (lf 14020102025499227553852) (lf 93468420816916) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14429642887) (lf 1008906383028650038) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 819754099905314862) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1098986074036666436) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 108856349261860) (lf 3326221) (lf 3326221))) (node (node (lf 1826971) (lf 1135024766928781398) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 963882482523619404) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 1062924286098178056) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473729) (lf 111061815083046) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 1062942977796046890) (lf 1138823)) (node (lf 15100813457) (lf 1080943082922508304) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 8855301946572114755638) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 7231952413996934955016) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033517067) (lf 3375485) (lf 15838576700) (lf 5033517067)) (node (lf 11745419407) (lf 837765192095219736) (lf 11745419407) (lf 11745419407)) (node (lf 65426915254295) (lf 9298167929425630068808) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023655) (lf 101164465455116) (lf 2023655) (lf 2023655))) (node (node (lf 10805715081) (lf 878307490923020316) (lf 10805715081) (lf 10805715081)) (node (lf 4362543129) (lf 837768497206870044) (lf 4362543129) (lf 4362543129)) (node (lf 1585337444088922200) (lf 6376063012) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 2105591) (lf 108861583835156) (lf 2105591) (lf 2105591))) (node (node (lf 12550643867) (lf 927847081589604387) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 7896071250339426730030) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 15571083368) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359007) (lf 13556596772) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 882803389405626418) (lf 2483134469)) (node (lf 100617059360903) (lf 8855220860888101011472) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758931085) (lf 7527172404258653405242) (lf 13758931085) (lf 13758931085)) (node (lf 16175177961) (lf 8707745983091911983112) (lf 16175177961) (lf 16175177961))) (node (node (lf 42333143965709) (lf 819744752043212816) (lf 129755526299716) (lf 42333143965709)) (node (lf 11289920815357227327522) (lf 131953475846168) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12691792317210438467608) (lf 860288693024784392) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153056760913526968) (lf 7453376395475658784780) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14161240211) (lf 864786796906020910) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078618) (lf 8855274910680699322396) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990885) (lf 1004410480989077554) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 882796790993436708) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478020867438799912972) (lf 1135012670153392192) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 7896134315035445444742) (lf 864791196093382710) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742795) (lf 7231754255613330292744) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 93469628776486) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 101160975827000) (lf 4764917767)) (node (lf 7046897673) (lf 9297996761853464100880) (lf 7046897673) (lf 7046897673)) (node (lf 1071978770998018190) (lf 9298059838636526469184) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 8707908112678497615880) (lf 16846315699) (lf 16846315699))) (node (node (lf 7526974222789667537028) (lf 107212852920344) (lf 1062958370959065158) (lf 7526974222789667537028)) (node (lf 134702591025331) (lf 918839882200645656) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410684874907) (lf 1099000913752653832) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 81367887282196) (lf 16846315707) (lf 16846315707))) (node (node (lf 12147990677) (lf 112162266251299) (lf 12147990677) (lf 12147990677)) (node (lf 1564855) (lf 7896125283639350624284) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 127556167467068) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 11945787428) (lf 3260675) (lf 3260675))) (node (node (lf 778263) (lf 1008918479804039244) (lf 778263) (lf 778263)) (node (lf 12101532535098123534344) (lf 963875885453852736) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 68727060930667) (lf 8559955857719852957704) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473719) (lf 882796790993616934) (lf 3473719) (lf 3473719)))) (node (node (node (lf 40133852274697) (lf 3408241) (lf 134152767569976) (lf 40133852274697)) (node (lf 129205167055019) (lf 7896134284241535614992) (lf 129205167055019) (lf 129205167055019)) (node (lf 2007251) (lf 8265123235300205346880) (lf 2007251) (lf 2007251)) (node (lf 2072821) (lf 6272640659568023879692) (lf 2072821) (lf 2072821))) (node (node (lf 13892706443) (lf 117660831105048) (lf 134155988795496) (lf 13892706443)) (node (lf 101717107957911) (lf 1080976068271767576) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980385997) (lf 1004418175557320724) (lf 16980385997) (lf 16980385997)) (node (lf 16980599029) (lf 97866467393556) (lf 16980599029) (lf 16980599029))) (node (node (lf 48929945329673) (lf 878307492936286266) (lf 48929945329673) (lf 48929945329673)) (node (lf 1614019) (lf 918833291707645998) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 14966898758) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 127550328635428) (lf 3457297) (lf 3457297))) (node (node (lf 1826959) (lf 1080987066810892384) (lf 1826959) (lf 1826959)) (node (lf 99740291179273090748661770) (lf 1135019268364009548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980484325) (lf 91268592222216) (lf 16980484325) (lf 16980484325)) (node (lf 3178821) (lf 115459861659686) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 1044926379995103270) (lf 155653)) (node (lf 4362346525) (lf 1135039060579942512) (lf 4362346525) (lf 4362346525)) (node (lf 113813212455051) (lf 1080987067951743072) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211051) (lf 765686707470549000) (lf 7584211051) (lf 7584211051))) (node (node (lf 110510650499205) (lf 3539313) (lf 945863679390810172) (lf 110510650499205)) (node (lf 1941645) (lf 819740897712504856) (lf 1941645) (lf 1941645)) (node (lf 2007237) (lf 9298239982621621616704) (lf 2007237) (lf 2007237)) (node (lf 139104664461493) (lf 7453232280287582666764) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1187857) (lf 131952334995480) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 1135024762163740696) (lf 135801968418983) (lf 135801968418983)) (node (lf 2072733) (lf 105015708942372) (lf 2072733) (lf 2072733)) (node (lf 1153060609606975724) (lf 891794094777925652) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 84628054144109948558278664) (lf 981886984287633466) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11953940561512800755778) (lf 1080962878293278766) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6912794663) (lf 1044946177043005514) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 945863679390810148) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3490125) (lf 11409227818) (lf 1335435)) (node (lf 319523) (lf 7379400270195359711248) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 8265060179407863906358) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 882780298319200264) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 3359103) (lf 108864805060676) (lf 11476787339)) (node (lf 1433745) (lf 1008901980485435416) (lf 1433745) (lf 1433745)) (node (lf 118211661586583) (lf 8855446079352376918102) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 9395732492) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570224147) (lf 963859940924637212) (lf 5570224147) (lf 5570224147)) (node (lf 105565532897460) (lf 1080962877085319196) (lf 105565532897460) (lf 105565532897460)) (node (lf 140752589668512) (lf 1004400584578973734) (lf 140752589668512) (lf 140752589668512)) (node (lf 2056431) (lf 115458653700116) (lf 2056431) (lf 2056431))) (node (node (lf 14698111115) (lf 963877535526600768) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 7527172397661583638574) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161865) (lf 16375513183) (lf 7584161865) (lf 7584161865)) (node (lf 3522847) (lf 15838576676) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3293529) (lf 115460666966066) (lf 9463472261)) (node (lf 1035927981061849222) (lf 918833289694380048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 43435743043599) (lf 9298077849736501100602) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679251) (lf 8560199052099731406856) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887797112474236461060) (lf 878307490117713936) (lf 1062957271447437380) (lf 9887797112474236461060)) (node (lf 133602945179827) (lf 918834384642424856) (lf 133602945179827) (lf 133602945179827)) (node (lf 12765696389844703002698) (lf 1004411577682149384) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2056315) (lf 909804096448970764) (lf 2056315) (lf 2056315))) (node (node (lf 15944596496389) (lf 981880387217866798) (lf 15944596496389) (lf 15944596496389)) (node (lf 68723570860061) (lf 8043645193033766928412) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 1044940128856637490) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 1044926379994693668) (lf 17249050865) (lf 17249050865))) (node (node (lf 10805813397) (lf 927851487487967304) (lf 10805813397) (lf 10805813397)) (node (lf 48933166964805) (lf 1135007173736103990) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960235) (lf 630578720528236552) (lf 16040960235) (lf 16040960235)) (node (lf 3359023) (lf 7231925408891845099558) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 8560172056890246201400) (lf 13355786375)) (node (lf 58827831894059) (lf 8043645186436697161744) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470512453668972421186) (lf 8855355995265201438784) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 204517485224050) (lf 7231790286609372577804) (lf 204517485224050) (lf 204517485224050))) (node (node (lf 5301739535) (lf 107214866432024) (lf 134153975529546) (lf 5301739535)) (node (lf 1098979476296319124) (lf 1080969471201902616) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16980386011) (lf 9396019212) (lf 16980386011) (lf 16980386011)) (node (lf 2072701) (lf 945837291111481364) (lf 2072701) (lf 2072701))) (node (node (lf 1677910023) (lf 123158390014048) (lf 1677910023) (lf 1677910023)) (node (lf 96718788228421268288241696) (lf 8855364982673246896156) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693605) (lf 14966882372) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 12348489764) (lf 3211529) (lf 3211529))) (node (node (lf 1319063) (lf 1008919579315667022) (lf 1319063) (lf 1319063)) (node (lf 128106595131529) (lf 918844287226576968) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788193594314408012) (lf 828737101985251336) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3178813) (lf 1062940778772791334) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 97867943788586) (lf 155659)) (node (lf 6509830169) (lf 819734300642705424) (lf 6509830169) (lf 6509830169)) (node (lf 120410416439435) (lf 7379535399074901999670) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960495) (lf 9002776794681489833992) (lf 7449960495) (lf 7449960495))) (node (node (lf 109960357789828) (lf 3309941) (lf 13288128572) (lf 109960357789828)) (node (lf 61026049810471) (lf 918820090991050776) (lf 61026049810471) (lf 61026049810471)) (node (lf 134154513055892) (lf 8855355999663247949896) (lf 134154513055892) (lf 134154513055892)) (node (lf 7986896983) (lf 765688906493804556) (lf 7986896983) (lf 7986896983))) (node (node (lf 1224996691971784716) (lf 138551552344088) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651925142) (lf 810743600907665436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 1564708) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 1098959680723976212) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252200188107194376) (lf 1135009371618508858) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11953940561512599404548) (lf 8264961095818015064110) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257863) (lf 14093639762) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 1098986069003108388) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 1062942977796276266) (lf 7158066364012550996100)) (node (lf 1400995) (lf 810743600102359056) (lf 1400995) (lf 1400995)) (node (lf 1495254455082844172) (lf 7379562422871689527354) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1657386792662171752) (lf 1044909887320457224) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13624500363) (lf 123156241842243) (lf 9002902928456405270596) (lf 13624500363)) (node (lf 1974465) (lf 102266661453848) (lf 1974465) (lf 1974465)) (node (lf 1108007568553853078) (lf 1004384089891045384) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577896633) (lf 7305793435686459179020) (lf 16577896633) (lf 16577896633))) (node (node (lf 10134659219) (lf 1008913529384468508) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 7600878299267658596380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 882810541734133802) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 134150351650836) (lf 2023647) (lf 2023647))) (node (node (lf 33537051025421) (lf 981891934036115520) (lf 33537051025421) (lf 33537051025421)) (node (lf 113812943986823) (lf 9298059828740921819182) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257865) (lf 1098993765584617535) (lf 15638257865) (lf 15638257865)) (node (lf 3260709) (lf 127550328864804) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 134152364916786) (lf 13221601413)) (node (lf 7046750245) (lf 1080962876280012816) (lf 7046750245) (lf 7046750245)) (node (lf 131405532717255) (lf 9298239979323086733370) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 9127526408) (lf 7718199347) (lf 7718199347))) (node (node (lf 13758472331) (lf 963877532305375248) (lf 9002920943954426413126) (lf 13758472331)) (node (lf 133603213598867) (lf 1135007169977434136) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825607806998102042) (lf 14966390792) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8255266907) (lf 134149814779916) (lf 8255266907) (lf 8255266907))) (node (node (lf 1243008891726479364) (lf 1135002774548742190) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1423205656265465884) (lf 7527172387765978988572) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1925283) (lf 12348809272) (lf 1925283) (lf 1925283)) (node (lf 2105537) (lf 882798990016725028) (lf 2105537) (lf 2105537))) (node (node (lf 270363) (lf 1080973869248479267) (lf 270363) (lf 270363)) (node (lf 48933166964745) (lf 963872586918969402) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 6124985639985762959368) (lf 16040943819) (lf 16040943819)) (node (lf 3162419) (lf 9002812839971183280166) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355901063) (lf 3178861) (lf 7748524324844804292664) (lf 13355901063)) (node (lf 90068884532267569981440010) (lf 7527172381168909221904) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698602707) (lf 8265069192104676802624) (lf 14698602707) (lf 14698602707)) (node (lf 16980549875) (lf 76969840771084) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301723143) (lf 107215269134360) (lf 14093582418) (lf 5301723143)) (node (lf 1499191) (lf 1008916274136809496) (lf 1499191) (lf 1499191)) (node (lf 1794205) (lf 81370236092436) (lf 1794205) (lf 1794205)) (node (lf 14020102025499227619436) (lf 91269397528596) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12282159251) (lf 864791194952532022) (lf 12282159251) (lf 12282159251)) (node (lf 17248559289) (lf 8855446047466539712540) (lf 17248559289) (lf 17248559289)) (node (lf 15906709733) (lf 122608700555332) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 1062950674377408548) (lf 3244301) (lf 3244301))) (node (node (lf 1269911) (lf 1008923977362178134) (lf 1269911) (lf 1269911)) (node (lf 1044945627757707400) (lf 1080973873812209736) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175177963) (lf 9127100424) (lf 16175177963) (lf 16175177963)) (node (lf 3375425) (lf 8707745999584586399782) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 909820588183748650) (lf 1204357)) (node (lf 10805813393) (lf 918813493921251344) (lf 10805813393) (lf 10805813393)) (node (lf 8043708269824413548682) (lf 7896071254737473241142) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194343) (lf 8707664918298619166728) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812045835) (lf 3449251) (lf 14093533244) (lf 1812045835)) (node (lf 11142328850567594819598) (lf 1134992876326060056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587159) (lf 9298122893429356281928) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 7231952416195958210572) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956873) (lf 819744752848519196) (lf 9731956873) (lf 9731956873)) (node (lf 4362543159) (lf 8264925057125391384604) (lf 4362543159) (lf 4362543159)) (node (lf 1827031) (lf 115455096930340) (lf 1827031) (lf 1827031)) (node (lf 909407) (lf 882786896731209748) (lf 909407) (lf 909407))) (node (node (lf 6107389979) (lf 918839888039215168) (lf 6107389979) (lf 6107389979)) (node (lf 15369609413) (lf 8264979110216524578862) (lf 15369609413) (lf 15369609413)) (node (lf 16577781959) (lf 1826904) (lf 16577781959) (lf 16577781959)) (node (lf 3473693) (lf 108857557303332) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3277139) (lf 11945869362) (lf 2483101701)) (node (lf 3691372583) (lf 7527055287578597376016) (lf 3691372583) (lf 3691372583)) (node (lf 15906480331) (lf 8265006138411358617658) (lf 15906480331) (lf 15906480331)) (node (lf 132507192107241) (lf 107761266884616) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 42332338626571) (lf 98965710462992) (lf 115461874925636) (lf 42332338626571)) (node (lf 32439284424723) (lf 113261777895448) (lf 32439284424723) (lf 32439284424723)) (node (lf 48934106505241) (lf 1004393985495842824) (lf 48934106505241) (lf 48934106505241)) (node (lf 16443580601) (lf 8560172032700990390284) (lf 16443580601) (lf 16443580601))) (node (node (lf 12013723795) (lf 98967724777518) (lf 12013723795) (lf 12013723795)) (node (lf 138001260044443) (lf 7527109337371195686940) (lf 138001260044443) (lf 138001260044443)) (node (lf 106994141370981130044981282) (lf 860288695843356722) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 801731996492808228) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478020867438799962132) (lf 1080969474624847936) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 127008023109831) (lf 8855401021365870575662) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145161) (lf 630578717038575624) (lf 16175145161) (lf 16175145161)) (node (lf 3424553) (lf 765703200144965670) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 909828284765143096) (lf 1543577607)) (node (lf 3825508361) (lf 8043600150440423374864) (lf 3825508361) (lf 3825508361)) (node (lf 1071978770998051014) (lf 8043681241621995257920) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 8707809033486695284744) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246853) (lf 1134996725959720976) (lf 134153707094086) (lf 10537246853)) (node (lf 8929061900174174208146) (lf 1080966172666970136) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16846119115) (lf 1044940126038065160) (lf 16846119115) (lf 16846119115)) (node (lf 16980599003) (lf 1098955282677694476) (lf 16980599003) (lf 16980599003))) (node (node (lf 12147925139) (lf 105565197197376) (lf 12147925139) (lf 12147925139)) (node (lf 516143) (lf 8855337961075482624028) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 1564732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 1062942977795899428) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 963882483530252364) (lf 221207) (lf 221207)) (node (lf 57729259970569) (lf 900825490670551104) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 81372987424776) (lf 15772246187) (lf 15772246187)) (node (lf 3326259) (lf 828753596807315494) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1140924423) (lf 3342701) (lf 12348751928) (lf 1140924423)) (node (lf 12550758539) (lf 7896125277042280857616) (lf 12550758539) (lf 12550758539)) (node (lf 14698569875) (lf 8265105220901695832128) (lf 14698569875) (lf 14698569875)) (node (lf 139104664576181) (lf 945832893064970252) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745239183) (lf 113260637044760) (lf 15838576728) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 963882476215304216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843405) (lf 9932890132) (lf 1843405) (lf 1843405)) (node (lf 14020088513050675347516) (lf 8560054943508725055508) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14429905047) (lf 1080963977066709046) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 837768498414829614) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1099000917779185732) (lf 15906676933) (lf 15906676933)) (node (lf 3375377) (lf 111055640952868) (lf 3375377) (lf 3375377))) (node (node (lf 1237135) (lf 1008926176385433690) (lf 1237135) (lf 1237135)) (node (lf 50033081294923) (lf 981896881033134156) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177957) (lf 1098953083654012936) (lf 16175177957) (lf 16175177957)) (node (lf 3506497) (lf 7748542329347709157414) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1098971775351881770) (lf 1204359)) (node (lf 15101075617) (lf 1134986279256260624) (lf 15101075617) (lf 15101075617)) (node (lf 1679437) (lf 9298023804341949300790) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 101164197019656) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 3391869) (lf 16375513148) (lf 9597722763)) (node (lf 16040452263) (lf 864786790262095896) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151174) (lf 9298239987019668127816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023639) (lf 8707691942095406694412) (lf 2023639) (lf 2023639))) (node (node (lf 720655664502898824) (lf 900827138327379996) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 106115288719541) (lf 864790094971142172) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585320401457315872) (lf 127556167467044) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 2105583) (lf 7748524305053594992660) (lf 2105583) (lf 2105583))) (node (node (lf 14698127515) (lf 927847087293972544) (lf 14698127515) (lf 14698127515)) (node (lf 47834058006599) (lf 8043645202929371578414) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 15839256684) (lf 1908841) (lf 1908841)) (node (lf 3408159) (lf 945866977925742628) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 8560172053591711318066) (lf 4630618117)) (node (lf 127005875364007) (lf 9297942718657935556624) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886822541) (lf 7896107285733515526202) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248952557) (lf 9002893888271801679880) (lf 17248952557) (lf 17248952557))) (node (node (lf 9887580933094851559428) (lf 837759150552727568) (lf 134153572876356) (lf 9887580933094851559428)) (node (lf 11289920813158002606098) (lf 138550545711128) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1549291054346977304) (lf 105012487749640) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 140753999134904) (lf 108861046964236) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 14161436819) (lf 878307492130979886) (lf 14161436819) (lf 14161436819)) (node (lf 1126004372998013082) (lf 7379562406379015110684) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876163) (lf 11946156082) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 909818389160312868) (lf 8657969249) (lf 8657969249))) (node (node (lf 86322065875085) (lf 1135012667535679552) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486430125394151096454) (lf 900819993112412214) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 7305541231908302716936) (lf 7315742763) (lf 7315742763)) (node (lf 3244331) (lf 8560054953404329705510) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 1062950674377441336) (lf 4765048839)) (node (lf 1333122668064718856) (lf 7379562399781945344016) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 8781650092016033906830) (lf 7600977398250670227520) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 9003056017858387312648) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 95668450738200) (lf 9003074066341757288518) (lf 1171471)) (node (lf 134702322573461) (lf 927847081589604376) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407790235) (lf 76972189581324) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 882786895388770324) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147925125) (lf 112162266251331) (lf 12147925125) (lf 12147925125)) (node (lf 1564847) (lf 8043699236229295472668) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 134153237332028) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 945853783786012708) (lf 3285391) (lf 3285391))) (node (node (lf 516111) (lf 1135019267223158860) (lf 516111) (lf 516111)) (node (lf 12101532535098123517960) (lf 981890283963367488) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 68727060930661) (lf 8707529810309797806088) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506487) (lf 909818389160493094) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4899086345) (lf 3441009) (lf 8707908139066776682552) (lf 4899086345)) (node (lf 129204361715851) (lf 9298086833846011674640) (lf 129204361715851) (lf 129204361715851)) (node (lf 1728661) (lf 8855419045659984740416) (lf 1728661) (lf 1728661)) (node (lf 16980549813) (lf 6567788564747913576460) (lf 16980549813) (lf 16980549813))) (node (node (lf 11745222791) (lf 119859854393368) (lf 134156257230956) (lf 11745222791)) (node (lf 135802102669491) (lf 1135019264605519896) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101173917) (lf 1044940126843371540) (lf 15101173917) (lf 15101173917)) (node (lf 16980599021) (lf 7748434233061047418900) (lf 16980599021) (lf 16980599021))) (node (node (lf 48932092846101) (lf 900822190994817082) (lf 48932092846101) (lf 48932092846101)) (node (lf 1630403) (lf 927840490962403374) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1044943978019749958) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 129749620326436) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627507527822) (lf 1080987068958376032) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233316286277107722) (lf 1080981570393604182) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906676941) (lf 747672310840082440) (lf 15906676941) (lf 15906676941)) (node (lf 3195205) (lf 11140792358) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 8707908129171172032550) (lf 286725)) (node (lf 6509830173) (lf 702640708586242064) (lf 6509830173) (lf 6509830173)) (node (lf 120410282221707) (lf 1135030263480287328) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211047) (lf 7231889363602151653384) (lf 7584211047) (lf 7584211047))) (node (node (lf 79174032212100) (lf 3178869) (lf 1044942872669356092) (lf 79174032212100)) (node (lf 15839084684) (lf 837755296490422296) (lf 15839084684) (lf 15839084684)) (node (lf 1613973) (lf 7600977402648716738632) (lf 1613973) (lf 1613973)) (node (lf 16980549813) (lf 91268860657676) (lf 16980549813) (lf 16980549813))) (node (node (lf 9346855575561) (lf 131948912074776) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968320663) (lf 1080987063388209176) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135030266031079580) (lf 107764957872164) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 1056891) (lf 9932603412) (lf 1056891) (lf 1056891))) (node (node (lf 84628054252200188107210772) (lf 1008908582051905594) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11953832472922519257092) (lf 1135006073821823022) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118569510) (lf 1062960575552520266) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3293461) (lf 107758045659172) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3359055) (lf 127554758180906) (lf 1597579)) (node (lf 352291) (lf 7526974222785304559632) (lf 352291) (lf 352291)) (node (lf 1495254455082893380) (lf 8855355989767643299894) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 62129856946281) (lf 909801896486076424) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624270987) (lf 3383707) (lf 7748524331441874059332) (lf 13624270987)) (node (lf 1974447) (lf 1080959575597105176) (lf 1974447) (lf 1974447)) (node (lf 1108007568553951430) (lf 9298167937122211463254) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781943) (lf 945832893065166860) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 963877533110681628) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 1135006072613863452) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 12819152934) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 9932832788) (lf 2056415) (lf 2056415))) (node (node (lf 14698373275) (lf 981890277923356707) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 8043681231726390607918) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960349040712) (lf 16376389748) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178789) (lf 16375513124) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3342681) (lf 11946098738) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 963869285968166928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920488879339946054) (lf 9298086856935755857978) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852679219) (lf 8707773004689676255240) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940491) (lf 900827137522073616) (lf 1098986069003272260) (lf 9731940491)) (node (lf 133603213615283) (lf 927841584031383576) (lf 133603213615283) (lf 133603213615283)) (node (lf 12765570287405265141786) (lf 909832137216704520) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8389615707) (lf 9395961868) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182728842672787832836) (lf 1008901984982138926) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723839311901) (lf 8265006121918684200988) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892515) (lf 1098983324385181746) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 1062940778772611108) (lf 17249050817) (lf 17249050817))) (node (node (lf 10805813389) (lf 963880284506996808) (lf 10805813389) (lf 10805813389)) (node (lf 57729259987013) (lf 864793395116638266) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846266603) (lf 8559919828922833928200) (lf 16846266603) (lf 16846266603)) (node (lf 3457327) (lf 7453286337776762372134) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 8707746009480191049784) (lf 11208351879)) (node (lf 10994736881380318601250) (lf 8265006115321614434320) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12470404365078690807826) (lf 9298077853035035983936) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 204517015437412) (lf 7453151215494289850380) (lf 204517015437412) (lf 204517015437412))) (node (node (lf 3154239499) (lf 105557411520536) (lf 8707809069770579001418) (lf 3154239499)) (node (lf 1098979476296319124) (lf 1135012667535654936) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101288605) (lf 14966423564) (lf 15101288605) (lf 15101288605)) (node (lf 68727732084845) (lf 81369766330388) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3691192343) (lf 131953476264048) (lf 3691192343) (lf 3691192343)) (node (lf 11806492703664705601568) (lf 9298086840443081441308) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564549) (lf 945863679390810175) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 945857082320945188) (lf 3293449) (lf 3293449))) (node (node (lf 1319055) (lf 1080977171206242382) (lf 1319055) (lf 1319055)) (node (lf 127556839325892) (lf 927851486481334344) (lf 127556839325892) (lf 127556839325892)) (node (lf 13429788191944845590604) (lf 74770817515528) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3244349) (lf 1098969576328626214) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 828755793951522858) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 837748699420622864) (lf 4362346513) (lf 4362346513)) (node (lf 129206509461643) (lf 7527109351664846848054) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449927727) (lf 801715504489578504) (lf 7449927727) (lf 7449927727))) (node (node (lf 109960827576454) (lf 3342709) (lf 1098987168514752572) (lf 109960827576454)) (node (lf 11142112669538808283150) (lf 963856087935844376) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1761367) (lf 9298077857433082495048) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 7305712370893166362636) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224996691971784712) (lf 783715955829489692) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653869361651826838) (lf 6715398554930970476572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 778276) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 7305793440084505690132) (lf 1007727) (lf 1007727))) (node (node (lf 1269787) (lf 900825489529700416) (lf 1269787) (lf 1269787)) (node (lf 13758963909) (lf 8855256906177794457646) (lf 13758963909) (lf 13758963909)) (node (lf 15638257831) (lf 14966997074) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 909835981346619428) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3539279) (lf 828760191998033970) (lf 1089541)) (node (lf 1466531) (lf 6715398548333900709904) (lf 1466531) (lf 1466531)) (node (lf 13758980293) (lf 7527136375461634375738) (lf 13758980293) (lf 13758980293)) (node (lf 1657395039200723052) (lf 1098953083654209544) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7453250302387237781643) (lf 107212047581200) (lf 111063828348996) (lf 7453250302387237781643)) (node (lf 1974417) (lf 105565196386328) (lf 1974417) (lf 1974417)) (node (lf 9076798001593970114710) (lf 105012487553032) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577798329) (lf 107761535320076) (lf 16577798329) (lf 16577798329))) (node (node (lf 10403094675) (lf 1080953531236483100) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 8043600157037493141532) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 11409285162) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 1044916484390453268) (lf 2023615) (lf 2023615))) (node (node (lf 33537319477269) (lf 1008911880586788928) (lf 33537319477269) (lf 33537319477269)) (node (lf 127008023060679) (lf 8855355985369596788782) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175145189) (lf 127556167467096) (lf 16175145189) (lf 16175145189)) (node (lf 3309861) (lf 129749620555812) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 8707809056576439468082) (lf 13221666949)) (node (lf 3825524745) (lf 1135006071808557072) (lf 3825524745) (lf 3825524745)) (node (lf 113813078204559) (lf 7527172407557188288576) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 127552476479496) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940485) (lf 1008895936393117712) (lf 13288276038) (lf 9731940485)) (node (lf 6863008549520194945170) (lf 864793387331960856) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569931) (lf 945830694914506760) (lf 14698569931) (lf 14698569931)) (node (lf 8255135803) (lf 945832893468000268) (lf 8255135803) (lf 8255135803))) (node (node (lf 1243008891927830532) (lf 100067639058486) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 532543) (lf 7600959364060951412764) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 14966784056) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 909820588183601188) (lf 17248952545) (lf 17248952545))) (node (node (lf 270359) (lf 1080973869248479299) (lf 270359) (lf 270359)) (node (lf 57729259986953) (lf 1008908583192756282) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 666607515668217864) (lf 16040943787) (lf 16040943787)) (node (lf 3227955) (lf 828753594928267302) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 111063023042616) (lf 13356032135)) (node (lf 12550791339) (lf 8265042144118633463824) (lf 12550791339) (lf 12550791339)) (node (lf 16309215443) (lf 8855365002464456196160) (lf 16309215443) (lf 16309215443)) (node (lf 2007283) (lf 882782497342259212) (lf 2007283) (lf 2007283))) (node (node (lf 5301985295) (lf 109964249595928) (lf 127557442535506) (lf 5301985295)) (node (lf 31339772796967) (lf 1080973869248479256) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980336845) (lf 860285395295158292) (lf 16980336845) (lf 16980336845)) (node (lf 114852675792889672658419772) (lf 8560036929110215540756) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429642899) (lf 963877534855512118) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231119008) (lf 9298167905236374257692) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443580645) (lf 1044942878508122180) (lf 16443580645) (lf 16443580645)) (node (lf 3260685) (lf 1098979471933243428) (lf 3260685) (lf 3260685))) (node (node (lf 1269903) (lf 1080981571400237142) (lf 1269903) (lf 1269903)) (node (lf 127556839325832) (lf 1135017069340753992) (lf 127556839325832) (lf 127556839325832)) (node (lf 16980484331) (lf 74772696563720) (lf 16980484331) (lf 16980484331)) (node (lf 3408193) (lf 9002893904764476096550) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 11408998442) (lf 1335429)) (node (lf 12953329821) (lf 981863889643962384) (lf 12953329821) (lf 12953329821)) (node (lf 8634004080183119200394) (lf 8043645207327418089526) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194319) (lf 9002812823478508863496) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885787659) (lf 3187075) (lf 720956) (lf 2885787659)) (node (lf 11745452199) (lf 98967723819032) (lf 11745452199) (lf 11745452199)) (node (lf 65426915254343) (lf 8855419050058031251528) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798700558169410289718) (lf 7305739392490930634764) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 9731940489) (lf 837759151358033948) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558553) (lf 8855220867485170778140) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827023) (lf 122609640030244) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 8560172037099036901396) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361555) (lf 918839882200670272) (lf 10537361555) (lf 10537361555)) (node (lf 13758931077) (lf 7379562416274619760686) (lf 13758931077) (lf 13758931077)) (node (lf 16577781927) (lf 15570821224) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 1062958370958917668) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3293523) (lf 97862440943666) (lf 4630585349)) (node (lf 30239724199943) (lf 7895990169053459496976) (lf 30239724199943) (lf 30239724199943)) (node (lf 13758980237) (lf 8855301948771138011194) (lf 13758980237) (lf 13758980237)) (node (lf 16175194349) (lf 882780299661443080) (lf 16175194349) (lf 16175194349))) (node (node (lf 15944059559941) (lf 98966986424336) (lf 13154058308) (lf 15944059559941)) (node (lf 63225878470707) (lf 117659824472088) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332287234073) (lf 860280996443275272) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248886969) (lf 8707745985290935238668) (lf 17248886969) (lf 17248886969))) (node (node (lf 14161207443) (lf 819750800632234030) (lf 14161207443) (lf 14161207443)) (node (lf 855786745484361882) (lf 7600896313666168111132) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892581) (lf 105015306321970) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 828753594659684388) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478020867438799962124) (lf 1080971125838446656) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 118211393151111) (lf 8855446057362144362542) (lf 118211393151111) (lf 118211393151111)) (node (lf 1080992019110461640) (lf 6124949611188743929864) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457321) (lf 7231889380094826070054) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 12348522552) (lf 2617319431)) (node (lf 7046897701) (lf 7084387473004291375120) (lf 7046897701) (lf 7046897701)) (node (lf 999912930287337614) (lf 8265042170506912530496) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 1062924286098604040) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758472325) (lf 1135014318145765392) (lf 8707809067571555745862) (lf 13758472325)) (node (lf 8929061901273685835922) (lf 1135009369000722456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14698504347) (lf 1062954524547579912) (lf 14698504347) (lf 14698504347)) (node (lf 16980598971) (lf 747678904554389524) (lf 16980598971) (lf 16980598971))) (node (node (lf 99516339626117) (lf 105565196410944) (lf 99516339626117) (lf 99516339626117)) (node (lf 1581247) (lf 9298059818845317169180) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 778300) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 828760191729549348) (lf 3219847) (lf 3219847))) (node (node (lf 221199) (lf 981896882039767116) (lf 221199) (lf 221199)) (node (lf 57730333745161) (lf 918839889180065856) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 7748299118475156291592) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359031) (lf 8560118003799113007142) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1140924421) (lf 3285391) (lf 127555697705016) (lf 1140924421)) (node (lf 15772115115) (lf 8265060158517142978576) (lf 15772115115) (lf 15772115115)) (node (lf 8929206034056095482002) (lf 8855401031261475225664) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662517) (lf 76971719819276) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892722831) (lf 113262784528408) (lf 16375513176) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 981896874993221656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2072801) (lf 14966489108) (lf 2072801) (lf 2072801)) (node (lf 14020102025498824900668) (lf 7305712375291212873748) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 963870385950048390) (lf 1135007172595253302) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 614467) (lf 864790096179101742) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 13289119814) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 491556) (lf 3408145) (lf 3408145))) (node (node (lf 1564823) (lf 1080983770423492698) (lf 1564823) (lf 1564823)) (node (lf 50032947060747) (lf 1008918478797406284) (lf 50032947060747) (lf 50032947060747)) (node (lf 16980517101) (lf 6789149491433807593480) (lf 16980517101) (lf 16980517101)) (node (lf 3522881) (lf 8707773021182350671910) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 107763548586026) (lf 1335431)) (node (lf 1008911880453062800) (lf 810733704497561616) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 59928551710789) (lf 7896107283534492270646) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 828737104132898824) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 3416479) (lf 127550328864828) (lf 10403029131)) (node (lf 96218744414351) (lf 900815587817930776) (lf 96218744414351) (lf 96218744414351)) (node (lf 103366625961301253300994070) (lf 8265105227498765598796) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023607) (lf 882782497342455820) (lf 2023607) (lf 2023607))) (node (node (lf 1204243) (lf 918823944650850332) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 900818891990171676) (lf 12416639157) (lf 12416639157)) (node (lf 12987084341976450662432) (lf 129749620613156) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105567) (lf 8707754996888236507156) (lf 2105567) (lf 2105567))) (node (node (lf 12550627475) (lf 927848738507571264) (lf 12550627475) (lf 12550627475)) (node (lf 47834057990151) (lf 8265006131814288850990) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584161895) (lf 15838576735) (lf 7584161895) (lf 7584161895)) (node (lf 3440927) (lf 14093533220) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3178841) (lf 7453376416366379712562) (lf 2483200005)) (node (lf 819750800901554310) (lf 819754097892048912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062962225558880396) (lf 9298059835337991585850) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17248952553) (lf 108860778528776) (lf 17248952553) (lf 17248952553))) (node (node (lf 9887797105876965343236) (lf 864770297587589136) (lf 8707809066472044118084) (lf 9887797105876965343236)) (node (lf 11289920815357025861650) (lf 837769590141796376) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1549287205854838808) (lf 882810539452432392) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 135256306679992) (lf 8707754992490189996044) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7748434236364146507923) (lf 900827139535339566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 7527136358968959959068) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 945860937054306354) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 11140382756) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361557) (lf 1135014321366990912) (lf 10537361557) (lf 10537361557)) (node (lf 8486466154191170060422) (lf 918834391621926966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960523) (lf 7453115184498247565320) (lf 7449960523) (lf 7449960523)) (node (lf 3260715) (lf 8707628905994274553894) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 7453367412465659838520) (lf 9597689991)) (node (lf 1333122668064702472) (lf 7527136352371890192400) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 1728595) (lf 7896125303430559924288) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 9003074032256896827400) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973579) (lf 107214061027352) (lf 13556711498) (lf 1140973579)) (node (lf 134702591025301) (lf 963875879145439256) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956382669815962) (lf 882810539720867852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 891794094777729044) (lf 16846250171) (lf 16846250171))) (node (node (lf 810733704834072708) (lf 112163273736268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1581121) (lf 8265060165114212745244) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 1004411581708681284) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 101159096746020) (lf 3293443) (lf 3293443))) (node (node (lf 778255) (lf 1135019269370642508) (lf 778255) (lf 778255)) (node (lf 128106595147973) (lf 1008911881727639616) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930637) (lf 747672307484622856) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359035) (lf 11140562982) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4899151881) (lf 3457393) (lf 891820483057057852) (lf 4899151881)) (node (lf 8633913991695749628042) (lf 9298239956233342550032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443400389) (lf 9298140903429819285568) (lf 16443400389) (lf 16443400389)) (node (lf 2007269) (lf 6789149493632830849036) (lf 2007269) (lf 2007269))) (node (node (lf 13892706439) (lf 123156241842200) (lf 1062964968028831826) (lf 13892706439)) (node (lf 101717107859607) (lf 963883575726948376) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980385949) (lf 1098983322371915796) (lf 16980385949) (lf 16980385949)) (node (lf 141304224719085) (lf 828743699323617300) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 48930482233353) (lf 918836589504331834) (lf 48930482233353) (lf 48930482233353)) (node (lf 1663171) (lf 963869287981432878) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 13557555274) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 134148203708452) (lf 3522833) (lf 3522833))) (node (node (lf 1318945) (lf 1135030262339436640) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 1135024765922148438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484301) (lf 8560036922513145774088) (lf 16980484301) (lf 16980484301)) (node (lf 3227973) (lf 127554489745446) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p35171 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8bc16742d3845e0b4a23bc38108ed08fe115823e877f0df41df44af8a2a12ba256c515095912ae28a84aa86130d6c184430d86b60c3216bc22f05ad0b4611782d085ab08bc16a427f845a09fa1e0c37d07810ef61be83bc87730df41dc43bb86fa0eea20bc37f082d10661bf8418894f145425344a98a2a12a226fc51309bd419e1bf9066a40b0df491345538aa648128a3c515228d45c61179170a2a30d6c8a845e9845617a2921c0472402057a0c3c187248321643c6c8950f1948fe88682450b1e0fb2121c59904851e763ce81e0a47b01041c551d9a3b20e2a91dc123241d1f363e688972473221c33347b5912a1ed23ecc8950fb148de89782bca46b09bc19b52338336072a918c667245f0e2c916c80311191ece8d287b2a4571e1c446522980c601bc1f6522780de16641e05225845e1b5c36882d681fb03f407c802c87170dcc1c5451f8a121d0428f51078346441a910d2170c8147d6910831b23e9488e18d83151509488656c83191821487e1028341243b06440da521b840e21840da87998ff21e6290cc6d70671148e2848522a42f18543098554a42b018c909c047010d48468de87faa41f0dcc020814b23b20e2a906c38106f61232905c1990196072a904c7450bee1c12903c37f0baa1552902c5450042091219dc35906751f0e3f587c2a40700640108086a403007404351ff83460cf28fec063048947ee2cb85930e6947e61378338857b08a415e51f78dae0cea1b7c74706dd47d6561831515b11d9e4298766a3e70c3c0b8808ca3e308ac2c78240a24f038c1a9860b0e7a461c31887c5a24e1f128f7c0e305290cf61ac833ca3db0d6436b833ca3d7479486c51e98c3e186c2aa51e7892212fa86cc227012e09aa292c74f0a4942a686c90c3079e42a286cc3d5079243628f2d1230ed5478e39187190d81478639b86f0a23f0ddc2e1911f23b9477e01e838ca3bb089c04d826a871b158c1c6480390a6200a3c3c8530f0d476e31f86390e69476640287898fd61e228ebc5410a861b8a886c599221947562b6858f2339116628880f708b11d461ab8751043a0dba8e9c60b06aa038c14951d18c5e21ee44e889f10f5473e39d8364a39b142439e85208387036406880cb0386019c01651678ac2459a8e5c5650b7a089c04b916304d2472689187a6a38f191c090814b057a46f43c151c5a33a1d0c39a51bb8ea246ea8e1c6af0d6e1cd28e0c17b029546fe04d8268a37b225c3e651bb8a22087429251b981ee04728dbd1b72176159c87e51b78ac2158c85e51b58aaa19b430051b3827a11da17ac35305e945ee1a7917aa36300dc1c451af86fa01a408083c0848708ac037829d048546b617c910ca35742dc2128ec6a353028c20a419d833a066420a51a78fda469645387c4a34707a40fc811ca343142429081b3233f215c3c9c89f0f25467636986d10aa9466e2e68622a33308ac121518b8146105a886c22b221942be76090bb231642ba760cec10842107c7654ec1a1c6109476051978ba2105c20980250db215528cac24b1f49464e71a8e51083e390a8c8c35706dd463e0eb810ca31b064c265518b8846107c75751898c1618c28c3c60b046a0a52896c517020244b28c2c0a30831460e71a8e51084a37028c0c509042645ec290917f8fea217642f885ca2fb0d4c18a917b84260da28bcc3590dbe184c39a51778a260d643708734a2eb013c1cc51738b5a1ae28b8c65d027a0b4a8b2c53522ca179a8b7c121029945b618d8319182545ae2c2805d074d1ea605485470a8a150413f819f00591d963d488990ec91b0e3fd838a8d7f1b0c38d86bea2d321bc3d5438586e60e128b3c6eb0bcd4596436889710c5458e111803b046145860d5814ca2bf088c118515d86e60e328adc5bd0bc5456637585e4a2af0e242f391558ffe21be448886ea29f1bac33447bba29e1eea8a9c86d0bc51d763ae888b0cd1454635481750619453e44b87faa29b159c020838ca297048c0a651498ad208c28a3c6a902ea12aa8a2c20703c2147c3cd88a710a9450e1bc8645024611aa8a0c14d227f1eb43c2c8770f0944f60f0884b113e1e7240bc817112e1daa89dc6ab0d621cd2048c04d0731023e0488011011d44e62888524a26b0dfc89a45e98b1e0bfc03582448bcb17a429485e4a26f44c40af51358baa02b420b51338dbe0ce2898c12f025a07f2897c7cd112e221a896c62108b1441628b862108b9070e0de81c3019607f4096822b01b600b40de81c3220944ae036802ca0e308bc16e9070a253145c22c480d90a6203240dc81b0f75449e4538878900f225c40b47558eaa201a890c007000a4482411c881104544961428fae9e9f16f42dd8f4ea247225c3dd48358eba20d2435c57d07491d5e3ab886aa2430ca432382be8fa31d743e848098eae202288fc3fb223b1d843e0511b8bce205c40dc89710d91f3e01a80311ce51d863b0881a8f7b1f3c44887bca233083428480790a42445e088911590b61dee440877aa22705bc0b9802ca22305c40b6802ca21f038c087510d80de0912885c7df114e226a1b3c34f06cd442616c813105a541c6098865305a5419e0cc819d0831417e8339071084a417a833c4230842419a883c7210e3209d419e510580d607f21c3c373070d36ce8828db3006200d47304db3a20a372c01d8db2a20b00cc01c803f1b69) (ReplayFast.packedGroup 6 0x4c1e0cd91eca60b1dcc43a530384fe0a1a980c73b06864aca97fc3f525fb184422446578cae1cd297dc61105254be601e80c2a5ef174c13f52f58dbe0cf2979c75325e31e9c8af51df81c6182c8ef52ef83220d040db529d868e4a7295cc34525714bb6071810ca5d71cac15052e98e721482973c85b10ce1dec42a91a501c6182c8c4889704a6043a960c34725810cb6364832ca5cb1cec971c36725c31bcc96fc8650fdd4b761c783f0a5b7084c91f52d9a4d218ba96bc5232482062a925c73d24964912957c73f255d4b563c68778a5a7075c95952d18f622012967c07b096e0444966d1150a454b2e8d28774a5931b3c1fa84caa58f09cc2eb52c58f1e062a961d111061d4b06102923ea57f1b8426f52bd8bea155295dc0cf018e00b295cc6c903220d4439c82070a12215442b87df0f262194196832b036a06dc37986f12302025c2de8647024202ec2f1886d224646f429a8269057a1a4c30787a4a4ef182493b52b781c64aca95ac04b01b54ace1b3927f02194ac630592afa50e49bc317528f8bbe1cdc0c986c707ea1bcc94784caa55b1bcc955c79911454aa60ca86cf06594a9e0ca84caa54b0e3c21f52a380c64662950d24b0a41463e8c781b6a53f163c8cc529d8e760d9a94dc60908914a6603e810ea52f16641df529583de0472949c6c709954a4612c8e50a51f1fac450528d8aca489c8b485e6a5171004896528983b2060a319c72b095918b6319870b0c594a1e10292858e7e0d9a941c6f30e1e18ba940c21b227149fe3be87f4a4fb1d041b3527ba33e06da93cc73d24c6462291fc741247d49de0728448a4eb1dec087527390ce18c2938c1b7233e1482937c7f7110949b63a987faa4d70c6c1b05269a4c2148a3c7c78f0fe9499e1ce83daa4cb182431852638a42498642e8882a4bf209c3ba525d8556023a92dc5a5231149663088294a4af163c8fe5255821e47543185253906a2002928c6c70991493e2108f82a49b053400680c2a4971bcc4328856a4934914923d115021d48d691a8364a47f0d9c91ac7f510ba1482918c8030f4147e602f806103f947ce3af87a0a22f445c92251ef83c21c5a8efc10d0c5e47563bf8884a39f185c22d51c78036021a8e0c567246146fe30b8640a36b0ea425651b18d8e21fa8d0c0e5021d465e433862e8fc71f8c430518d827a197416a51818de2158437941c38096070a361c5670d8545f62b991b4a28b14248a2515786e6455a8b9c22b247d45261ad91f2a23f08a48e3510f840e4682454c0332381229e2b4914e914b0d3c8c0489f86b248d244ec42523bd226604d911e912f0d548f7489586ba47e2449c22b23a922461a791ce871b0dcc1c6488b86e646c2440c5c3237d21fe285918c90d70dd44354877807e4522434c56922bd217e3a0917c90a70dfc8cb484f8d3645ca15cc22905710da61a7836885270d541494267844e099a135c22704d509b6113826c84d3089c13443ff86ee0ffa3fcc20f221d1486284852087430dd41d043a786ea0e9a17bc35305ed0a561aa8294851f0d5414743fb86ee0fea179c35305e50bc61a982f085230d5414842bf84520afa15dc22905750d961a7836486c70d3c1b14361869e0d821c4c373071111a61bc846887470dd41d143a586ea0e92232c37908c9119e1bc8466898f142c26344cb8a16132a224c50f0891131628584c48f371fe43cd47f78ff21fda3f1c7f90fc51f2e3fc87ca8eff1fe43bf41e190be07823cbc85f0f2d209642f8824905b217c41647eb90be213a3bec85f0ef91e3e42f878e801f1fac00747b18fd61ec23b9c7eb0ee51da63f587688fab1fac3ea475f90a61d7a422c85310891dc64298770906f214c41b4867910221fa415c8811055205644088148f8f22043e347b791021eda41ec8951079204e44a88128257227c0954865913e2272425c89f1095208644f88208f4b229c3d24763914e1d8a424c8a7109120ee453883a904f229c41347df914e1f7a3ebc8a70fad1a5e43b869690c721dc445484390ee210a3f4c8770fd1206644888188fcf22443f3476d91221db2420c899108114d644b85348ea7225c3a94831912e20c238bc8a90e2d1e9645287168d2f224c34b458790d2161a29ac8630a691e8e43385348f43219429a41e18f4607823cfc7a103c11e6e3d281e08f031e7c0f047638f360782095c7810255003e3b1800e8ebf1d7c007475b8eb6003a3acc759001d1d4e3a9800e8463088c2b0823086570d44195432d86a20cb2266c50b0999132628584c8893b143424e44a18a1a128224fc50d093d128e28684a2888f143c223444b8a1e112a1fcc37707f10ff61bb83fc88d70de4235451b8a12146a28ec5090a39147e109851ea4330d6490c45258a2214921b7c35706dd47f611591fca40f08b490351f786b247da8d6c5992359491610891cca2f71d048bd51dd8b8647720cec37f033946a61bf91a8a36719748d9518586fe46128a6c3732299489e2b29162a3170dfc8c5516b86ea45aa8bac37b22e902461bd8090a2670d6489942a186ba0a8222ec51708b90e661bd839888370dfc20d441586fe1052209c37f08254426117910888af145c22b44558a2e115222dc51708b50c2e1ad830a861f0d6c187431186b60c4219fc359067d0ce61ac8338866f0d6419b424584560912120c22b0481091e1158246859f)) (q (ReplayFast.packedGroup 6 0x356c6c2c2591a1935f66be8d0d1ab6157c8af8d0d1ab6157c123841d1a4e4fe43d78803283e0e226becd272742343401a8cc89adf034c1584d5ba81e365a698c09907f5348619493ca9a3b349ca0793a10e661c841ae8357234619041584d1986ba0d5c8d182b0848f349c9fb82469a0f152413f4ceb901a1e8266ac755196f1fec1c54247a7f6091c65b855f0aba341a65bcd6f0ad63472123d3fb1a4e33ac12393a127f235f46b78cd507920164021835b06ba08fc1209423003615042bd8d4506b20d7413f8d3122be356c3d3832922461d548ee83a51b0a110420b42479a4e4fec6758cb7048d32fe2a08600996f349c9fd8cb7274209643418cd8996f4e8465b8259197d32de021837304460d641ad835d04b208fc12093a12846505c00d8541197209fc3238cb722be1e9c3aa85350b865062689c2eb1a020b8a685c04327c934061ac835b19fb04c416b4ceb848e341c9fc8d0b1a3a0f1c9d08caf284600dc6808683071634844008647276d091e1238d0727464fe46858d1d078e4e846898caf19d634641f6817b1561091e12393a2997b1c8439786ba848f42a465e93f9048e35f412c93f92829091e12383c707925092123c24719fa509412b93a1274a32ea67ec12104b2483c0bd8dae997b4fe48548cbd00e6509c1e4825919fa07dc39784ad07da36bc5f48491090636aaa13d3f904b235f265ed3f9284a32f4a0a5425a742335265ed0a9048e4fe41ac835b06ba0f1c65e823f04824e8400d854104fe0fb465b8329179142a66b782592835344e68c93f91a164e846578059006e34741e3857d21521fec24187551a2612441d350a9a7f20e2c1e990a8997b4e846ad82591979091e1238d4504b24e8465c542386b20d6c1ae823f003a0b5c2a18240848f0d641ad835d05a20b3c2a1801d048d50861ac835b1ae64f1c69c541f878e0f54a0a518b8a8215ec8c584410749507604b80bea8374e8465f5419a7f20d6c1ae823f04824e84029801b0a82330c6638417078e11044355417a7f20d6c1ae857b0afa091c0318cc2a82b4e84661541386b20d74a08c5d5015a09fa9fdcd2727f60d741ad85370481503e9fb8d26a81b00441cc54038a82105a9fdcd2727f60e649d09402a81748ac45454098ab64ec2a03c469280b20d44055403a7f20d6c1ae91f107dd4ffe390835b0e5e0d5c9ff54018a1e03bc0f053ff864a4ff634186b8a7f70d6c1ae8011047d20de41b87aea7f30d6c1ae859900de091a9fbc35b06ba47c29fac5b50d714fce04493f18036036a9f7d15d27534ea440253eda62606d29f5c0350ad60f4c9f253e98f5e1dc406153e78abe010c1e893e5a3be457a9f1c4cf23094f8603283bea7bf026c2e183fca7bb026406153db86b20d6c9ecc13d0cba0b5a9ebc5c90c014f561f293d380920e623aec75d0f594f4643785e0a79f1db405f53cd887a0e629e5c003000a09ac3de82bea793052c9158666a78f194c1684bd386822f4a9e2c09701854f0e19493c18b7a43623b6c76d0f554efe1e9838a96372c7458d8343164d4ef6390872f0d814de60219378a77716341df53b98c9a04a423453b790c6199a9dac6672767218c3d653b18c8e199a9d7c5690c8e4eb633393ab911e4ea63d8915ea74f16d415853a586b60d5c19253a38e421cbc35c53a186b60d749cfc063047d4d360f381ef26994e765ea834317911f5e3eb87eca567083c95946578cb6195a9cdc6c90de54e6605d8203036d4e5e2bb8090a72b44e40f39128a5fb03bc97e53938d062f1a9c8c5b507e14e3e053809d087d4d4610880e526a2148a895c1fd026e44aa9c6c59d07d54e2e3a1867b0d794e263a586bca70f03c4079802ca70b49fc1b4432b83221b2419553838d4e0c421d9c3b30b5a0f9a9c0c74b22714dfe3a0937aa6fb0844988537b8422148a0b5c69502d60bda9bcc56b07154ab61a292aca4f749ec29152d7841a4b5a950c6c725414dde106818a826f04ec09b81fca6eb43a4769842121894dce2d283daa6e311b4253536fa482060a9b6c359033607f29b5c19b06794da6310810108b54d9e9168662a68b05ac9a251a782ee07f2149d1a7052549f6109927ca6cb1b3c95351978bbe1cdc10392e9232e4a823adc2030e6e02ec3ad530b8f4a4c2a8c7c2030efa1e5c8c7536181764d829b1c0e526c3080c9afd2e926bb4454086535b84de0cf23eec16b0d2a07843ee82f4a6b301ec0c55357840e4ba29aac6c70de51f863f081b4a6a7011c044535188924d3e415885aa69b03640e5534b910618ba9a4c131059d4d1e0ba84aca5431ce495053458d2a0bd29a1c8550a414d06044933f803a057a99ec79b105d4cee16a830ca4bf497c0875339a55606da3f0c7970fc14ab60c886c9255a06da8cbc85b0e1e465a99bc46d228d4cd605f93338ee620123afc75f0f814cc636f827706794cbe02391f900594cb68fc8086a657086c29253298fd6064c36381e1092a1322993c3ad08ad4c968d28290a64720f442c53219c9e37b41268dfaa63f148488a92eca63b212c42b531b84124c6603c810ea62f0d9c98ac1b726271e5c3fa531181ca04328efd2d107151d6e2ef91de82cb0fcc896416382ca058c15e87d10eb50cb60c8832c8f8b182c8c387c50c5d4c3e0cb819900590cb61a2832ca61b212c414530b90f218ba984c5a500fa495296ad2d5021d) (q (ReplayFast.packedGroup 6 0xcaa94ec205253922761b9889c9103089c4404877844621da8e7c0f7239d52fe06894baa97b010c1c454bba97652f44c68341126552f61a18347122d52ee4bc89bb068a2462a23c55d288d4fbe2b593eea973025c2de8268a96f159c9df54b5899e1062a59c40501f6115a9a3c6a9268d52c62c4858b0e6935762c78d5ca7ab15c49ea54af8ae20242a56c26f27b552ae290934f089552a62e6841aa94f17142b68554a94b01a40fe54a3842a03cc0fe4e319c62528ca4d83cf2171528ea4c8e349c63528ca4c8e30a947526c85254a1863e0902a4fc3c71f2152767048dc11ca2472c6f6549b87aa0f2486854999c9e0f1c71f54978cae0b5247dc51701ee07f247cc8f911f61552a4ac205041e082c503549386822c8aa48c6190aa9523e071935d248922963a088a4a91b0394304844aa91702ac26b8418a7df010c9f754898e861ae2a43c2172321521634186bea9071824a0d5481832651f2a3fc207036951f610381b6a5df0814977547b807e2062a3cc647057948f61e3923ca8ef12449dc547585b60b4a388c4c90e221d8aa39c04500c651c608b8086a81300041c552378242191c91b9408a8df088c43b91c9110151b640687aea27f44fca324d299a5235ea6a3c03f1a8d34a628a8517240a34a2a35c477091951a617c82d3003a34d2a33c01d0489519601f814aa8c701140464cb58a2a145c6629205196951861268259196948be3348043245d517e17c82d0a79b15d402693cca8bb157c8af545b87960f1c6b651178422445aa2cc1290c9a1f52a2bc02302bd515617c823ea8a72014a28c7732839513e0588286a89b04c40af543782520afa3fed43722b9169e2d387fca897201c1fd5449891233daa23c3d51115511621083d1071145fe109874106d245fc28f5443a6660e2267dc47919f551063a984630a694cf699e8448a87f039410892cd021d50f6023943b80c602328b1c13105a91d5e2af91628b4f1d5c2d354398ca604c416e82d4a86f20143b980c2a29714bc1fe48198c8a48ac8a547598eb220641fd418782d208342598739030e148a1ddc5150a2e01941f083baa86b10848ae54338a9211da67fccff100950c605685d50835110e32982d481db111422191ee81d303a407687528ddf4b7c377542f8a2a144c8d9542d829648ae9158668a5f703bc97d542b840e50a6a0c8520a84f12ec420c8410ff95096091864523e5508639f8609041e507e9398368a8371cf49229419a4c218c2a0bc73f06c549ce93987f2a82b4b7c378540f85f20c928d9c38123654fee2e48412a7f301941dd53178e721bda969c0bb04061cdc1a392d3262d4f6e37081a706794b8e1a38345159d4a5e39d86c725c5453e2dd8563229d4a560379296a2d31d24360514183c64a5288dc22322d135c62c78d349abb0a5c8cc47858b1a0ef23b7c14d0f0a1dba3c1d14b08d620c43c14d518e921ae46a4c72b0c81351e0d8914122bd35162e484169a87175420c4d3f8132108c05f4d3986f2049c04a875287f702642dd83fa9a6f36bc0d8888d0f0e452a69ac2f9048934ce36b870487f7108c1fd4d2d907233fe3c4814a99e310941c446858d0a1c12677c0ab015a0cf25e6c3b9078201941f84bb9813216ec211911b07f51f9e8af834b0fce1eaa5bac03b006a36ea58cc27503460cda177c129057e4fcc8af42b9807e0ca4090826b0f7e448c3e887a7057e14ac8af42379a1a340415c82371aaa2dd42b58043048e457c3d7880307161a0c58c82ef1a961ad46c883d11b2d2dd62b5804319de34dc8af87af0f0e200c1c5868303ee0d64397835716ea11ec69f84ab1a86048c5dc8bcd096a052a5dcc345068219ec5f14b7599e2351469a4b1986b20d6c1ab8b18846f15ac021835906b60d5c17482371a6e351c8af87af0f5a1e1c401886307162dd458ccb1917722eec282834317892dd65ba8d3719fe0d143354cff9a6e33bc1ab814f19fe2c7427c8bdf096e350a67fc3430cd52dd6123835927b508de2b5804306e6091c1ac835d1a5a33fc6ae812122be1e9c3d787b10f0e05340d58b1916ea06ac58c8329046e34ca696c6470ad6010c9d64cf1829e05f46a14cdf8ad6010c8af42b99a1a340466f8d39048e33c415c82ef1a920d6c1ab83250d060ba215cc121007e0a146b882810aca3544696915f06521e9c8de82b8a7e746f43d353e5840a4c5a11cc41f0b76179a11bc247044a0d641ae8357056e0d045bb8239046e1e8c3a985b9012609fa6a2c6b51a860f446a253e3801a0afa9edc35d16eb08d45ba53cb886e4f8a3eac2bf0faa1e8a58cc35906b60d5c5dc8bbb06822c629dbcb2b18260d04607530181c6083c9804d019a0234329dac7530f05356e14287049a030acc1238d010ad615a46ad53ab808a4fca9d0c0150046036a9a4c80307160f0c047514fa2ba45542f14d01848e0924680914ea41f1434234514f9a964f6c8a7848ca2d335cc43b514f86b20d6c854c65305b60b426b9c6452769356ea108d7305b6356a6d7c645229d36ae251839b08b53406123835906b64d2416c8d011ab709246a44d27855e16da680c04327560d6c8388d010c86199c6d14d1d8c8a199a21ed1690bc5091e1238d5b1a3a10f43998721281e19041ae83571add34766938d1c9afb0d741ab82b09a4f091c69393a123460d741ab85f90561356e6938d7d2836) (ReplayFast.packedGroup 6 0x15ac86455e58b264662af1cfa5083e3e6a6fbc24d1bed578601b91c09fc73f8c7168de7049a37e27f1cfe31ef6094c79c4fe3849609647f14fd58b123da62b685b69c3f387c7b4824b1fa955c61a09570abbf393412c8fa0a8531cf4a1455dd914a3262aedce4d1f42092c7fe55d5aba25752aeccc4f06362ba2ae8d5d72ba237b2aebc24f04aa3cfaaeacfd31eca092c70e55d38c324614aba5321ab9e4c82ae8c2491bf53ef633e94889ea73d4c12982591e653d4e7a9824b1f79573eae7825304b23cfaae7cfa304963ffaae6c71d0e5656e28cdc44d2335557e02091c09ba300fc6e8405780b2015c7f84b6f96de557aa0cc73d283149ce39f9273250d4d3e9a792fcaae306449f2552982a254a2367c6cf0995557eab8955eab97084c1058aecab93084c47fc20b11fd551e392872b2a8d571e39f8368ab8b0d0462455c38e7e18baa7dd4fb24c3498431655c182b60baa96cc73d25b156fe0f680aeab7b1cfc3154eff82f63bfaaddc67d0d7556e633e86bcab6f1cfc315926f250956d60f281f50239312e1be837b07d12dbeab8820b040a2a4259ccb6f06860d1c59c4b6f98960d045b755b381a610faad8c13d091956be137936aab5b1b240c892aaab3b1b1c0c984c8a5574aac379467585ae0ba2099c7250e5600b4ace867505920ba4099865eab57208442b47e3a6ae1f8c1964475834211d2ad4c42120dd417e2c8905eab4f569453555858e661cc42e7827f2b0a02940fe5271842202ec93855a59442288c1a28a56a217442c1965055a0a2417420f9054ab47011406d4a2186860d1c51055a184160804511559f8b8a1802acec5c52b3717ec2aa556190ca1bb20c6c7252ac217dc0c69216aaa30b04aa8833aa9d753ac89c4a29868e28a2accc0450111565e39c94aaab2b293c1a38a1eab271c9438e8704ab2346348a3558f86ea16ec8b2546b89d251aaa93c72b2a4e5242ac6c017004a036a9f8c01127e1559e726956720e9562e162865eab13120432f54378c8e50daac3c15103955616054956cab07151c2a68622aaef0df4abb5581968e30d41a28c82aaff0d0c59a4c478682311aabec16705e12cce1a18b32aaf716441e0447588ea137aabcc65305a555de1bf95312aeb03dc22b4bd197a22f82038c0f300e155ce23884aaaae3084c103820d151155be3998731226d55b62e7827eaad7393485b83c9219d55a672690b707aa43caab3c1791e4d55962c883b8aac703cc0b88070986f32145a48345186d307e0b48167183d558633a9208aa335484a8c555f95c608045a3554f8ca6553aaaecc09068e2c92aadcc7502d630625e8cb2506822f42a98c5452a6155662e68416aaaf027c04e81fcaaab00440098102aaa74984a7d555183da0c32aa7c65d091955360ba865d0621552e32e82e8a217442c9cd514583264512aa4c06102ed551e33a865eaa8b13ac0d455438d0e1c125e6cbcd07cd550638e872b27e954fe2c485b6aa7b0f041f4553b8a861524311553983ca12aaa9bc30d061605c48cc553588de12aaa99c683271154c62a58622a8b308a4a2c5241a482148aa97c3a9094d54b6025815eaa5708ac117830aaa531ccc39881bf02ae4e1c0fe47e186560d140c887e0aa4f0ea4a8b54918c3a5242a92d241030919de392872b08de19dc32f55238956129c0b983bcaa430e041be84a68cbb08bc1c0865d0aa9547e1c1843eaa3b0c7c35e551b8cba1232a8cd1130959545e23784a6aa2b11bc8a355138e72146a1e3d0f3216e0f1c8675511832a4c3698692c8a5574aac0da550f8e724b5aa86c2c122a1542e0ba8310aa131c7439586b8a437486c290550786421aeaa82c06508ad23ee10a88faaa07527c7c1550182ce4b5aa7fc1ed062148d63a09234a9fb1cf429154fb8e7a146aa7ccded1f060f547d154f780864572a7ad13102ed536639987310e560c4419781fc8d131a242bc505f8752188a74ec13903f93a6639e94d89d2b417c74e8e95083e3a62373c6e70f4953ce0ba830ea9e3007404454ef9ca243e41e790d2a9db12dc9bd53d1a7a21eaaa75c1e509594ce68308e1d079241aa862c2051c830d1c448468590961fba0e7c19326724d520ddc1bb1cae39041e28e3a837706ec85583cd218906ee1e483d321b506e60dc81cd03750636392871d0d0906260c681cf031153a69ab919f0375539e0358244a9cb463418854e39f423e0c1e98deca9c301bc8cc54df88f6129aa6ec01300360232a6dc06300c20c42a6cc4b725ad535e8aa838ca9ab0f147c84f879f0e53546f483c51bd553561e683d31f01532600994c89f0f37bc7c383c91f29534e0198de8a9a30e7425154cf82620b4a062c13708ed03060628003018153361f180650f0918a642d88670c51532e7c184251ce54ed69da814ca993006c04454c7842a072aa62c0650779530e3238121057d53060909478a94f14ec29b82f91a6a007416b41c38456070a361c3730d8551661bc945885df193417747dd8a1a1f72967c209259d455e2b19156a937526c85c5445807a511269bc5611a6d453e20f914ea5631cfc95852b7841e4adaa4cc589294d523ea4d9498a86b0844a475401807a50d291ec55d247908e62b18238a5ff0d54a0052c981de4bfa0cac19525914bb610792eca47f084491f526b841249aa8c3c355230d52f62b594bc96eb010c5ba432b868a)))) (q (q (ReplayFast.packedGroup 6 0x5ade14093daad6b15cc30056b38642521ab58c1a70dc20cea451c8a30fee0d9ab57c58d27c146d634e91b4876b18741da845aad5b10d4b2656ab868e56dab29c71d0e36594a0d0c1a100595aa630b953e889f07bc22784dead4f12a425381f50e56116aa9cd3810d3a54e2b52d2e106c95936b268554ad470eac30e845aad4307bc26f52bf834e4afab4fc5d9087d1b6636c86dd0aa95a7630b9128ad3720dc8af569981ee116a2c5c58b0d421552b4bc29729c15a5615294e099bb0a1466e56938c6e1cd2b48c03b10d15a3e287850b0136170c1ff568d8e921902b45c7492cad5a263a59656ad0f01941f0808cacf3143c2859678ad0b16f4133568388fa36a28a9c5bb22a55a06322850b0a1a1192929c0a300590e36285850d0c8a0e349298464acff20c441f567d813a028c894567b80920f94045567981320fe2b3bc50b0a1a048c23342bd8c9a0af2991d4fd2646128ab3ac6eb0ac2178291ac213246959ce1ad869f0e694af62f692bc9a8702b46a14df180de37c2722c5af0b521552705cab100f2290a6f8c5990779371e6f88e451b8e382c2b4803b110247248af567180fe01f450546a58d4a12b29d6c569275959be03c8a8a8cab196432a8734895f1a8439a8659095d59b62c782448ca32ba403c8a6c8c9f19443278734acd74614b34c6df0baa0cf2b33c5b50c814a661079298accb054c0ac80fca4b303bc92c56638c2208d444b5661836a1e4c3f78360acbf1a6c34c85548f1f0c6c3c7559b8bde566ab2ec39b26d1596e3a68323290d5966304862ea6ef083c9bb56578d3a1ae2b2ac69d2ca70ea48da81f508b54e16107807926ef4e14087478f80f24ddc3c7917aa4d349a48c4535984124d62384c70906d159462d696509d3301fc74c537b8e7a4deab28c5b32339593e1d49368a4ab18240729254ac9b009420c564b8cda5222b24c4a500da0efab23c69d095959161a393e4ac87182c0719308ac830ee4ab2963f8b2a1cd2b1ec22b054158ee1079284ac73083c1b35637a70a0432b1ac08b00be019422d563380fa293ab18c3bf00d244a2b17c065011558b60f381ef01a2531cac38157270d58ae2e88412ac531c6439186bcac4f56448a854e582ea4d1c8a394e129c9589633d9488ac4716bc2d4919c829f4bec97e882d0f9105260a78005029158862c683e30b6d587e2e391c2a8571cf4a15561d83ae1122b0dc57508721802b07c37d2c1d586618d8315159130c65a08c31068a31c2ac0c34316e12ce659c9580ac2f1cf439c8c84ac2b326c62b834716a5584e2d2862ca77f00cc9df547b8ad251eaa22c55d288936be2b08dae9a6f00e469b51ff84ea47faaf4c56b2bd1568610495a0aa6b1a84a9a55178d42545aa5bc037296d58463a59280a9e71aa4a7954e18b325382a20c379288144ae1be912aa653142c994533d8a1e4cf23eac2290fa91f161aa87c482c7059c0b15419a83253f27eac6351fa9583e2c88554ac1b41dc7e9824d1ec9582e83c8e9b084a4182ae6d155070903d607a95cca8a7514c1c45525841a5492b04cfff04923e8a07ac2af01e9581e00a801d0119306626981a881eb03d460c560584ba580e3da87f0ac033194621834116c157fe1268ec8aa9b55348a34c49aaee42941e590b881eb1cac07a8c48abfb005c00f808caaef0f141e890d0a34f3b1c86f8421216d46567d08ffd049a43ca099c5890c4503d607a9195063e0f8c2c485c5054a55dc31181332ae91cc68d29186826717fc2e28133004a13ac20c413381ee17ec07a808501061ccc3988133004602aca93811b234d57ee1d493469fc3427c7f0824d1ef157de7ef95f71eed57e69d9866aabef093484c55f580c65792406c80d111957ce6ad81b11dd5421e7ed8f71049a421a775cedd1dd6093478b55838082010c771555b9f06550e7f4824d2171356e7418e6f049a3ad207ac2af09ee03d2652c341188103d6392871d2a861cac07a8c499faa3ef2615c20d24c503d607a8c198e4a1c74aa145938b26090207ac5c50bb20aac6ad872b2b0657347de8313063e16742c48c2b0c061cacada82a501ea188c5b791b51892320460c8b9f0c5a08d443e87d92ab5312631495f298571c94ae68313114a1cac7de85890b3a0c7c2e285d90556356c30195b522820a9407a8283067a188c5b791b52bd630ac5db8c49194a2db411a834102d61f5c1b055ebabd6571aaf9cae52be312cc63b55ef95b612cc62f55ed98320c645715583854a1cacae68fbd063e47c4aed55319fc238ac1258f78aa53092c7af52638e7a498c3174e899d12571a314c73d0c5214828cac72b1f79401e3238fb1807a470272dc07f15c9388680091951ca1380670090071f62092c72d4e019c4237cc1268e009c43096471040f5842a56d48a0811d2372531c07a95312b0654a2af5d26f2b794a167449284a5a301fc0c54e89a4de570a73cce7904963a228f9c21906dd3f6612a824b1fb1477e1278f4880bb01748f94db79b6e09346e34fd79cf2094c7354f4599be15ac02191de9c433d1c1298fb09ab71a1c6ad4dff99be4b44a5e4d5b8e4a1c746ad4df785d60be41744765806a02043b2915e9bbf3d146fb8df11bbe09446f24df79bee095c1248dfe9bef37dc7104f459fae096c12782551e893f5e7eb8f3704a63daa7ebc25904963f5aaf4c5630aba3ec2af3c55f0aca) (ReplayFast.packedGroup 6 0x25ec36b867b0e0923b624d974c918b084408644f3aeda267a24dc8ed0bb2126c48d837b06fe140c4cc84f3118a034485744f391da126c48d85031332177c4db84ed135a13cc4d8873909ca24f41be837f0422148442a882725925d2c4cf48ed9856266447689b709ca24f48a2899101625db44cf92c907ea20a4410842a932313cc4d888ed136e0dec1be837f234e4e344c8935d8b6a0f9a986c0e3239f08449ae8520a28b126c48d84ed135930ae24d952091db13cc4d884e5127a182c61588ec934b182c93144f389e6126ebab84e5127a0d5498689b10a121ce4103929b134a473c4d681930d8e45149c693291322220cbb4899f0c221c5c249849b227a1322bb4c37b06fa0dfc1f384550b3a16d43018631136d451694d89a509ca24f41aa914502d223b2babc4e5127a0df41bf80e301de5dac46251cf89d2473a986c4f5239f1b948e796d52eae5db44cf84e126195d5e37291cf2daa0df41bf974b2ee1473e1be97692eae5dc4bb791cf136d5dc64d882070e722664272893d06fe0e044cf852110aa215c413879310ca4b2497e89ad257e25ecb81842309dd5d5ebb489b1040e1ce44cc81ab0dca0dfc1c088c50a42141c42b92bf0f265d5c4bd576f9332139449e837d06fe1d6caba88c4a61b26b44cc84e5127a0fd498691b0aed326640d5802706f600641bf9769136e42bc15780daaedb0df41bf974aaed755d44cf576989ca24f43ad961111895d9e304926289cb0a9427257658ef6216c290576386020912bb0c4b325362782bafc1691faf12cc96b4e799fae096473c575d83c646421b7c21706dd139615184e4aeb70c8c3a857598966236a96cc60925b14ae695c9356aeaf02ecb81574d89d626fa272c2a709c95486281891aa71b12dc476529b8d3a5482272d74f133e26dc30488c501ca0dec1be920309ca26fc39b974d2ea626c494d9757021e4c243be899111064e343185757840613f448d529b936e26fc39b837b06fe5b544cc85df1c76391cb2c842111061df408544ef868a4e6a272d203136e231427789ad09ca01f4625899089df2314ba689b72e9e267c0729249136213bc94d882f0efe043c10184f389f2246a277c02b0042009c00c83f509ea5b8a272c4f3123613bc272899913625d5605d9116ae9f1884ba7575381ca49261089248aea31dec42d9244ae9f0df41bf810108b95d36462807911d95d2e30b8454a5f70d0c96d52cba6fa4b2c97d510582024412ba4c2c12d9d1e3e259878ead1716d4b4557478bbe498aba2c34716352f4e5e98b1aae874fbc830550d863e5432ba0c7010dfa1cd2b9fc43522514f861a1939a8b2b165434e93e0ae7b17142e38734aa9b0ebc354954cae7717f42f88554ae7343dc79390df1f4251bc81257378d3e4e2aac0c7430d81442e21a93c8989b1ce48854c37a25a203a59dcc372b022cec1a38c4cab030d04ac055f195ca57c46405735aa1604f48a35733883e41bab8fc16f2e2d55ce34e9572abd31cac38e86c0abcf03ecb8f4f8babce57a47c585591f115cc633686790aa95bb63a696ecae5f05bc2554d338e8e34cab6fd6df1d915cb61e0854108355cae34f8310ae53141cb93c4cf09195c9623a8506aa2b0df41d795150aa95c8e0208388ae43158c1c253e386524f8c135571f881e44a2b8ec43527ad5c6e38196b4ae33185cabd57178d3a12aab8ac26f05414c760c9931c8b5716ac1f35713840e1482b88cf7704aa38a2b84c84903ae13229b9d4fd10b2204c9b956d3ad72595a934c5a50e7a12dc934562b8dda21ee43d862aa3b347640a4550b8d52542a41cc2770dbe0cfa407d6d324091da62e884d5083114ce26a962a825704ac3ce452d8c8a4eb20a3c17b02460de401c8059079a124441c85330a5a0e9c40787890ed2003c0a380b3010120e60bd81230072016424884692e1220e2b87c37900b21244b86c00f107211a2b85c8770eca1ebc05d878702915c263c48769028e02ec040527fa4fe042ab83c341250d5c1618b8e889037179c40d91dcae0706441a281b6a63b081c8e6931d09915c0624282e8adff121c17453c3a786448c3d39226adfb10e49ea56fb8cae0b5ab7cc53b0c014f26a5a848c9a8f191409193c88f070a6c8cc41d18246351c29587828217042c0e88110adef0d4c0b3879aadeb1cec0c993e4ade70fd4b7756f1841e497e072925f29195bbe290931d099549869309244ad671d34b5947db846a038c30588972596043a3dbc7b70fb50aee323832905755bb619096eb8d3e1b02b74c4b70a455b9e9f09698adcb15042a482d52a6d5b86b708eccadc726644ca802c91e723cc478802c857b04a415e524fa49e3e6ab70d0bd084a43f2b6fd0b9084a43e2a7ad4f503f95b762108d7eab533a6cad49060adb708b4143476d884a3e9205ec03b22be1db405e56d9a1ea437c2118ec6adaf153429f8600adab152c29e8600ac7b08b4b1e56d3a28e4432b68d34729c253ca74ec35b02da3a74b67c69f06190b0e1618308ad9b4c3c0e556cb807206c40615479868a30ba9a4c35906b60b6416747d3824251e49a487d2ad93082c1078a18ad8f16f42f3405d844a0172b62c5150a2e0f7c1dc56c3a66a222ab60c57527ad5afe21996bd809a036ab5dc69d094d5ae633f866f0aa949ee103927a877316341dc41a1834a0682929c04524a5113e22a844f2251)) (q (ReplayFast.packedGroup 6 0x53c2df89f309ee13ac28089ed13d62754414874113c203b446680f712c203d422e45bf856625841a3837b07021a0c24682e302820c4c615931321890fe615583f9237627b21fcc54b0a8a14f42a788f9096e0e9c4e3405ba536016c1fc892708d711ac4b0453180560084013801907fa140c24cc9db096623ca1fcc05b07f20ff424c84b300b60fe41fe846b11c112662358964892f082403c87da88d7056c341920c888b14141fed75912590dc61be837f07020dc21fcc4f911b612d448e839fac220e9a1b8d0e70922432a076c4eb13d6064c05d910f02824834343896080b74a6c1bf805b01da1d2c27a84f709c227544f989eb06e20e7c4f083f5251e3a8c4f780bb265623321cfd74f25025db44a188cd0eb627ba1b8c34712c25d6c0a740ed81da016c27a84f706e2053c3a881ab0a9e00ac00c8323064223840af82d3096a26dc0d8812686e30d1c3ce89df096a1d2c09392810176235a076c05b12de1a5c308842109ea03b4341895e81db138427b84f5035600ac1bd801907021234076814f0ea20c8c0af40ed8356248202dd29b06fe0e0402d80ed13da27ac10392bf09d6260c4f986c906561ce41a287e10fbe050444d920d0cc21bc2076c05b101612c4076812786f60e0409384911cea3d14758412786f60df47568f451ce103b6258837b06fa0dfc1c0812701da04ac7a281ada1621244851412b86fa0dfc1c08f8f09223e72076c1b109620dec1be80ed092204ac2448edf1e8a3c3a095c49106f60df40958f81136242b2095c09906fa00f421083870ff6201c1fe85290a5e47046858f9881db12c41bd837d070211ac24480ed1f263d1485340ed813206c40d684b1040e14341c08497093204ac39c80ed007a10847a283871f561fec8e08807229503b604c837b07023e146b390c100761ba443493ad0f4e14bc40380ed07fd04ae1bd838102563e14860803b0ad257e4434412b813214341b88381007a10841c387fb1002201c43183fd07f214a42978531073e111433187531b5a04aa235c1b106f60e047898f451dc9049e258837d070225bc04c8611007a10841c387fb1002201c418886307fa14a429785bf0b824254103850d0922124c2358d530246049c0da8f050f2212243d2908f0e72198a308c37b06fa0e04308480b86f60df41bf838113ea4afc27484eb1312276c500834512de1a5c2108611a10a124483f405ba536016c30889ed13ca160e48084b50b06272a308d29b00b6184234bc37d07023a842488ea68c23184425984b10c9323dc2c188ee8c23153c29e854b0a8a278447c84b7138e160e48d83a786f60df4074d20307d1016e0c9850b2536153c29e854b0a8a3eb428080e9040e22ac272814f0e2227cc4a186c70e724ba41aa861101de23e442a8861295612dc42487630f4a5bdc264805b0b06192434b880b074d1c46259820703260aac45780e5121a237c39c86110e2252aa455c8ab13e63dce1a38741040e064c90d85210282215c90688650cc2275a455c4b30f3a4b6a388c71126851e761a3890c81d3064c1b8837b06fa27b44558a010d8e1e741a78205068e25bc80287970fd64ca40da81b70992111401c81231ee641fc07487fb133140163fa929c8f3b1b1c0c9850b06f60df4272894906aa1844077890102d212d410092ff0f3a272c42584c909261c5c39b83e70b6a27f27d6c193098606ac94d8507105227b44ed867b1dfa13944a489010402125277ec3f512de064c1a782050682262436b8901241205a44fe8609092a4cf44a480e5054a23424b7c37d06fe0e048458491212520a60c9820712de111e2a7802b004214f4013854b0a8a006447c88f307ea125446f84e50e821484b7788550e1e209c42484470922131a24ac3f506aa4b2430880ef10524cf44258495098d25be10381930a1606ac015837b00320e0425989d50cf612340a0815f1dfa13940a7894306464b240779737105e5bdc4b74efd87ea081c0c987410a42443c42a80bb104e233497e82a512853bde1fa91b09d8b0a944a44c4b8d3e1af2615c37f0702487c5e98983257e27aa5e9c205032606d24ebc6c70e761bc24dfc8fd096627d24dbc37d07023bf42488ef6936300ec29649ad8d3e4e22388c8490a1a124424c871092430dec1c0892113ae277c246820503264a740a093ec8f9b07cc39a42bd8ace191c3e682bc8f7b1a7c18542bf82520ca415f87bd23b925ee0cd83368aa725ec1bd837d0aa60f1a4ccc56b2801154e4bd83c30aa6008429e854500322662007c00f103a0ffa4cfc2230076026497949999a4e022a4c8d74517a525669ba89592166108c759497b92f63d147d04959883e25624bdc37b216d25662128ec4927b16ec20f85e28aa70dec1be956b12b2154c726897b0a7a312c2a2893d1c9925ee4bd900504963eb24bdc25904a63d0a4acce4d12b20c7c83a82551f4125666258958927b349c463807911dd23b63a195b889e7082c18d95c689371c8c382414f89e6126c4df802b0042009c00c891b029e23b248dc37d06fe55d20a7c49b137e053c27589ac829f26444cf89b1093626fc272893d07ea4b24a888829104e25ec42588551332246c9838261029d266643f87072e25264624d84f7137d13ce27282b1093626fc01080190056009c27988ed8a025b8a279c4f3093626fc3a284e5127a17dc47689ad2a22) (q (ReplayFast.packedGroup 6 0x44246ec8cd113624ecb6d85d90bee25341a188d18d924b92466c22f11be233448788ab1269233646688291272237c44d893b12961cfc1178205126a0d0417482e302820c4c1b287f50f2e487a466c935129a226c49d88cd121e0d1c10288df045e234472087f50f2e0ba40a088dd1272111c5e9894491bb226c90f893a91a3226c49d822f04560c4c46e831711c1233646f822f119a0c4c46848cd929a252c44d893b11b624e41a19417119a236c49c86c9113624ec1a1873f25c123863de893691bf1a0c49a48db845e08b44bd48d7810e3f8a466c22d0bb2177c14380d91281226e44d8309126e0c6446e489b919a237444d801f002e0aac459808700f23862184c321045e08ac18583090e36231e0f29190913724d4191889b127208bc49a82e305c21a1c4a68345118d23461718934919b0c8c49a48c782b6243a457c20900f2060a455c15b05d1226e117822d126a0cdc0f183390e320c8c8c848419fce3dfc416c24b1c5d111e0d38446905308bc11692189017186c15046f787021afc34f83248deb1bdc38386f48f3b0064b1191da8e231c8c38d975d06751ba61ce88271076112c38994d086f70dec9bf46978c425562331c0190cf61c8cb2894888c93084c315c60907f9170600c87490b6a48822dfc1c90b07028c95a45538d36166a2a7cbeb114a2f52298c73b282a0d8a272d56b0a6213941e28e3e8a971d049bb454580321b6c36f8e448a7b22f403e897c80bb161402e45319c6a13961e683d3214912669c98495868a2f8a235c207040a080c5334447845e08b4370833e888b081410188c083a306c40e843fd8e7e507a1fcc56d0c010e9e2b3838a87031d249fa437f8e8656ea1bec74d290d0dee88a87f886e31a7c18742bf8416571a0e7c211248d053e16082e0825720b43f583f52c3a4a4a093c3452439009e0f1833c8043558442b40198aa64a6c0938021003212cc25888ee8033008400c929b0a62049a010c445003204ac1d3891b004e0084155814e80430084069929b024e12cc4848213239a215c3c98019004202c41bf838101a20ff497788e5257e26fc0c9844682570e9c00c929b024e240422289fd0786008448d8027039e03441fe82010256177c50084eb137e064c24a8ec482570064480929b024e008406883fd0402073c058837f070204ac95f84eb131228040d6c737255904ae00c929b024e26fc1fa81ad1e8a04aa0e7c0190042034c4ed402793ca5d8447b401989f213d401080270032584406d4195868e5bd2093c12707f2053a093c46b024e27cc0ca84f713d9065609389f3124e008401380190a0213ac06d89eb123620a44f04127924e152c2a2853d0a9e23e4105802101620dec1c0834712c2049c4f68683091a0504a744127924e0d1c39d854b0a8a14f42a788f90416008449380b1004e006427a84e113aa036c4f5932b0b7e073a077c64d057d03b68f3849102521934b3f846881d31fac0ca405b898200ae42083868043126407780ed004203a402d82b3024e141427589f5125a0e041bd848d005600640af858305c627941918efd029d049e1bd812701da00841b8841d06fa4d74b6a4499824e03b401083710e0610741b896d5088b0dec1be935c824f03bc07680e90a6103be07684b3096223bc076802106e21074074853d0a9603bc3008445004203b41b8853d0a9610740778601096212cc24784eb093222bc05d81268933246c47b882911f903be1bd837d07ce03b4010863b06e10086077802106f60dfc21f863b09ca126401044e581de008407480ed09ca272c2e0976d13ca0e741bd837d2aee42922e0c37b06fe198a272c0ef0d2e0082077c02101d203b41bd837d09ca03bc24c83e70a63272c25a8900893303b4258837b06fa0f9c280850309d2274c48e84991391139607480ed13fa140428184e9140a24c44fb8499896212cc7b984e5029e1c44324439f8e7e18c2077c0e9073e17044a483550b3a0084076837b06fa0dfc21f86e92aea2794077853111061262298c9010a621404274820114024ca44fa44998bb2126431587370a022802374c5d906aa167446880e30c5a140428184e91106280449689f504064ca22e0c0e9073e0084076837b06fe139421f85d90932167448085010a62082cb558a008933182430589e52e9e25221cfc59d004203b41bd837f073e1264b4f9260893312cc457439f8b3a03b4259802101d20dec1bf891b087e176447b8531040e1842010c0e901da00ac010802700321262074c0e901d90dc61bd837d07020dc42e081ad08461ba4758437186fa0e041cf837108423b442488ebe8dd3124475641ad86f60df41bf838103591706212841f0dd10e7e1bd837d070242fc24890aa81d30df41bf839f2eda4cac07484f909ea13843ce85c1096a236c47e88f7115e0e741fa80bb1d7517061cf80e909ea1e74270932b2eda27242e089c5118e0fd405d86e8873f1d2c1cf84f909ee13d427096d50f3a202c25a89c913a627442e085df06e20fd44e2974f250224fc3ad88c69017242446d890d11fa177c1b883f511ee5d3c94088df0eb622ba3cec02b0042009c00c89c3096a23ca374c37d06fe0e0475d84911d8503a61bd837d265603a2076d29b01d91a5e1be837b06fe0f9c331c63b087d184630486288b8313e448e45bf8bbe27ba076c46b124e016c1be837f07f2) (ReplayFast.packedGroup 6 0x133444b87cb10a1262601d822b045a477404c897d1f6e337c21093e8930708ac1168f3323ba3cf24b8c97d22461e9c3e087710a7e153411589710076337c3ab80bf1fd618ec3004971845608b47998f3d12e23cea4bec54d0872586c292850692e310844a6c03d27891e66088892d045e08b419b819b06c624e444c823506721b14223832704560d1c3cc894d050e257c4b88f331e7a39ac8ee896f0f8210e43b88f3b007a02fa4b8c22f045608b44b88e7d1cf63a144b285c30136448c15c87a71cc6337c2438e8292e30d1c088803b12de17e405f89b50ee2182c39b87af0eae21a4b15496f8a7e15344ca860101760abc4604965845608b473d91dd1d09258689c8506817f0444144822b045a10742fc82b1020a507405f80991f71257e00c85510a7e15342a396ac929b0a144a5c447064e08bc115822d1e8e3f2c7df89451fee170c04d91dd0572448c77887a7090e337c7f64799925a0d1c49c822f045a0cdc0cd88990bb21bac14389490f32111415780d3136a177c4ca4949888e08ac1168f331f8212144a28fb71f72251e20f93ee8f3308ac3cc8f3e928b00642a8853f0a9a151c4a24799803216f411685d9050e02c422383270aa208bc29f854d0456151c2b287991f9a12147e28cdf0f4e448c8ee8fc7128b10dcb264799888e24b44d4850b045e08b419b818f06721b141938111127e1324428879903660ae401f812101ce457cb7b913e927f193469082ee913325b41a3891486c724b40888899046a0d8a44cc22f045a0cdc0cd83390d8a24e4223896d12e2245410296f5126a4b921b1c92d064e111c117822d06721b1419b819b04563ed40c78111127e246448989290e760c541b187f50fda1fbc3f591a510ca496429886f32526198444c841f05d2121c7ed493f803208ac79c822d1f6a08bc19b81ef06721c943628447064e24b42a8853f0a9a151c49f8fe5128626a44a289952c9a3f741fa91291339251621a84391fba3f6c8ee91c919bd250e10292e4927f24b4223822f045a0cdc2ec82870162063c49f89a90e76591249fc92d045e08b419c83370bb20a1c05881ef0e4a0444b7a893f0f2246944249259236226744a0c3f3225124fe058818f036e0804474492d855624b249cc22f045608b419c83370e4653fa496c111045e08ac4968921055a24e446a8a0304221cf4973937b121601e425987db13e2542c4bb4939855a24e449dc90912cd21ee43d9354927324b44908939116f242445b493982221ce41088937a5ce491249ac5d9289d24c6115822d1f6a092c7a5492d855a13e427a89268f6708d48c387b304b9249e29f854d045a1804ac68286924324244b1491b849e3d0a484c22f06462372482c31f045e08ac3de4901845e19f4171454b8cf61afa088c111054e152a47ace872bfe39ca465c7492ccd152e08882a5003e08ac00b854b010e5752414c8290456232cb0648dd8d060b8a465c22b2c1120a6115859d2c1a094412b8f3e8a972374088822f003e08ac00b83131052152ca8588e50b3a1abc19083111196021c0fa95db2c7a180c47a820f07f923d64d788e90966268a472c01f0456005c043932091a708bc1158fc91eb60934824487d81ca4dda414c111054623744fd88a51369152e18981110a962374414822f003e08ac00b80872642167435a82a3064a0ba443e88d313ce27ec4da890501ca1d0444d487d8282044441488cb10fa18b42ec96db03925632465c8dd022220a446788cb0c92230243ec87d11d2508447a487d91061df443e878d041201e4944931a8a970444151854a91b70e3c1f3454b92022374088882911b6242446989e713f626d449780e50e8223942a5898b0bfe0d04b6d80b12565242646d890111ba044441488e5121252ec2ff96db0162243c48d89af123b24ac1a089869237246c4ce975126f9246e39e891b0682248c072889b11b1246e39e898101ca226c471490f918222f41a088b091b7240446e8111105208b406c88db050e17642ff854b121e26bc4f1898713fe233c30483432c75243e48788cb118222f446a860904260d0c942490f803e08ac00b82111212243c04395d0921f243c48d97671339246e74483430c1227a2487c98112f224363048e889213007c11580171eee3f7c12580871c51152e46e8111105208ac46989e713f626d44c58a0301ca0d0c7bb8fdf049609242a54901854a044247ec21324c523e6105831b07f923de10795c691e7371c72e48dd89ea2372472c22f045a0cdc19c81ef0e4a58f246ec111054e239446e48ef9cf236dc6da48e58a7e153427b860091c3007c00b808691bb0a9446e96da91bf07d415048dd89f2563246bc3432c7123362ec828691370c6c9c2482982021884b1e41118222243c44d893b11ba25341a388cd003e08ac00b82af10525b6c31d88d6905323744a6889b1276044448788cd055e0d1c414894701625634b7a84e3128923764668829128e044411685f7050e0abc27d958c9053044448788cd113624ec116874111ba253441485f71272237c14348dd913624ec3a08111121e0814117822d068e237449c84470672251436296f525ca02c42ec96da91bb226c49d8111121e081446e88df816255c2459c0d90bf25b6a088c8db1272233444d893b055e22cc10784f9128e2374058889b1276083c3a0852110b61dec11588a52bae))))) (q (q (q (ReplayFast.packedGroup 6 0x111c4dd84e729761332273c22d09f21832223c0bf0d9e0444144892d056214a4a5d84f909ce111a294c0bf0d9e0444144892d056214a444c82ee8a5324b408889dd12fe265443d88c90e76235c95b87f501621df429480730ff11b3e17780bf125a1b3c4ca82af10511b3e17780bf055e24b429f854d045a180414394bf0d9d18364d787390f7e1834143489984563f7c7bb824d04964264714863b27aa426c20f9082905324b40888289056208b429f854d0c020a1c06894bb0d9e24b4a5d89dd12fe116448f46cf8456426c7ef8f770846092c75281171c51139e31d88e4888f08b4157828709ce111c4ff44e781621b3c223c8ff25b50bbe05f892d05de111c27384f91231139e273892d09f252ea273c4e709f224ca27ec53f0a9a08b406882af09f9139e27387958a7e153411682af0f2a034427ec28709fa18023cac2af09ea1e52273c73b125a044414482b111c2139c45880e3041e58e43fa85290efa02c42a8c10900f22362273c01911c2154429f854d0456151c45984e72c9a3f747ba824b1c4d111e05f8447113220a44ff8343130d21ee4ee834312fd20a644c822d10f60abc47f82870c762294189882891ff1d041098111016223fc1a1931f117923fe088931f11a921ee496811105120ac449694bb0a7e153411680d110f60a1a44cc92d297614fc2a6822d137626bc39c860d050e1efc157887b8a0618023dfc111051208ac46082b101c6084431d85212b9e491a223c2ef017e24b4223891912f226bc49689bb0e721b24116860d050e17649cd88a10fd64a9c27689a88c1b044405880d1261a2302223c4470e761efc3f788650c191b3e08886cf130d1efe1b3927d11fd183639d82ef017e0444116860d0de6176414380b125b6261c49580d10d9d183636492db130d0bbe05f892d022206aca5d82ef0c1a075c0c88979253a1fd43f687ef0f2e469443287bf0e1e0a5411a87d192d624144a847bf8e7608bc11689430de217643308287016206e40a087be8c1b24b405f81ab29760bbc30687d10fea228494e89af10f61e4c42b935690f708b44bc89af0d921ce4a3e89350de51f4642e892d017e06aca5d82ef0c1a1f449ab89ae8fa31e5c117822d253a1fbc4328459130e51f4a3f80b102820a1c2ec93170cc21efe17489508d9f4c04467460d85de02fc306892d035652ec36786c9035624b4088853f045608b43ca84e30f321764b8e89431fba3dd480a89b513520a34126873710f51e660888289045a35bc1434795ac22249a367c92d035652ec088822b12f2262c102860b250e1fd43f591b1130a138c4bf96d70bbe3f947be824d2b6d183649681ab297618344bc929d0fea1fac8d8898509c60abc266c22b045a2384ac684cc8c1b24b422c86cf0c1a24b411680b1050e17e44b746cf925a0abc222460d83225c0c3c88849252626a43ca877b0356044411584e3055e2304ac680e302123a041258e6c8a5308ac11684cd850e18ec7f14459a53a1fbc432873b032208b49f0893527c90bbe49680bf035652ec4c6892d13760bbc223d2db13fd0bbe0d582ef055e064449689bb0a7e15341168a030e7e4a1c9f287f501621fac143860109c61b3c4fc42ef822224b414482b111aa08ac4708fe305de0d8e03c890a85df08b4713863b050e10dcac6423988be54e205fc92d045e08b42238339066e24e4362818f03c6066c17789bb12ee27e44998315040a02fc26588510fee45ecae389ff0a4a280a05fc11105de24e44bb8235125a26ec18a822f045a0cdc0cd8933031e0c9c11583f3017e0a1c058836312d2252c22c8983224621b411c8f3b090e5c0222cc94b045e08b4193822b08b2252433082e9090e251c7db44598aca0444144822b23ba170c89187a710da17848af8625006a0ac408b8dfa86c7081498a836085731e5c0db40bf864e0bbc49c8977045e08b419b819b12660fcc0888235125a08ac14282b91f6a3ce474091dd23ca02fa15cc2ef127225dc117822d066e066c499828507e6044411a892d03c6111c11582b91e6639ec05f877112fa1ebc66f8fb685730bbc49689bb045e08b419b819b126625a4193893912ee0a141f98111046a0c5411591dd0b86026c3e0877106c6116405f8e7d1cfe3a2c15c82df1cc502fe29f854d007602fc30089dd055e02ec46a4459845639ac79b8f4903620b7c76b4363864e477489187a70f7e1f443e0877105de24b4117822d066e066c49c8977050a0fcc088823503c60ce438c844704560d8c79a8e6b224202fc4b04363845e08ac4349121007639f2177c22f045a0cdc0cd8939125a04441b18899046a1e6448c831505de1334117822d06721c9419b819b125a246439d83f308b2111c4948939113207b40c787190d8a1c8c264845f0a52229449545298a520da43f887d902d612ac4924529841e4a0445844598222213442887c70fee49648bd8369124624ac1078459116113360888447046a0a144a28327045e08ac1168ff71e7a3ee47e386eb0aca16f47fc893f08f63fd2177c92d045e08b419b819b06c624e444c879912320c540888447046a078c0c783390d8a0c9c143895f122608bc115822d05de39ac73e8e7b1d0a259473f85c301361efc89182b90fa21e9c73182df1d16448443442ef822224a4117822b045a25c44c1803b13123ee47e3809721b214a430682ef017a) (ReplayFast.packedGroup 6 0x182c1cf44fd86be2642273c0f72e7d133610696e888b30834934444781ca4a62222c31f2e910c2610996c885df028cb5f42c382da0b0a15cc4312d810ade34c964a856b1d04b0b428f8c32579a145c131269103f600c8289022203f2132c5432a9d058e114816284c7574cb4c422186a61f720cbc1972b0d02fe7dd824b1c11022e0458505017d078607b912881d7083c3ba877b234a1fcc44b870b06d1022e05f84f701d624840f080eb011624ea0f0c0eb055608b408881e1050e02c4a1a88b683c30444305822104c903ae0f080eb045e08b405f9219135e088404589b502220a2c14380b1051e034c131428f845a088414582870222182c48c822b2b1a50ac08b859d26410a2e088860b04cb176493141e1845e08b405f921901d6247408481e084c750d44874109862a2292045c1e101d6022c117822d017e486408882ad0bee0abc143890f0162098c48e8109122e0ca411a831510be1fc43f687d9234a0bcc38988968213083c08880e30682042442f4263855e08b405f85f7050e563420e82ad0c4a0784075808b045e48643728111045625e419482351f963cd42f288750f62337c21d8fc483c307841328263055a25b4482895484cb07844b989af04ca258a131c1e104c625d44da896704cb0c74147426383c2098c075808b045e08b405f92190222182c1328979065250ac2ce88d284cb0c24484894e84c72464184891483c3078448a89051225078611680bf01d608bc90c83410fa103ae0f080eb04c6099496d896c84cb088408882ab055a22ec4ba873d126d098e1158fdf046a0442110c2130422081c48c82ab116103ae0f0897301160444117822d017e48644c3826312560a2c15c8265115a1b9400f822b002e0a1411a8fc31e723f9415b82b501d651c46fc40eb8aca044411a822104b200d48af87a70f561d4c29a886f01d6016430786930bc2461c3e585868573044411582351d010a2e05f8111045a02c414385d90bfe17dc4ec89fb0176182c46782ab255e26ba0f0c22d017e044418481e1135e24ac102828b119e0abc4fd860b0e7e0ae405882870bb256dc2ce869f2c490ae6117822d017e4864ab889868517078418489af12560a2c4ec822f045a02fc90c8987011604441158105017656347408287051a17dc4fd82ef2e0d0a2e117822b040a08b405f9219130e06442ff828701620ae43fa844706c1078618481e1045e08b405f921925b625e40c8891883c308ac088808b03c20a2c7ef41e1861202fc0888289045a078415885f7050e1404ac641e18a120c24117822b02220d5415784450bb21164109927d0fea07840b0972a88b3044448c89b5040e2692222c509061204441aa822f045608b414380b10d3e133418881610ec61e443f681b724fa2462147c901017d022e04582ab003e08ac11680171ea23eec12580871c11022e0888289045608b40458919135e081c14782b1136a182ca1592630b3a17647a98287022e3822147c0bf022208b400b8745055e17dc460828701624b2c4ce86172cce58d44c7807d1c11022e147822f045a02fc90c808b068224ac1098741088a0abc2fb890f050e02c408880e3045608b40868f511f761dec12487f306d11116147808b0682244c0888289045608b4158892f088a176414381171f7638241258f50888b0444305892b04263a2418a89051229022e1168f4b045e402c1158fb502220a2404582b1126209241268e05201e406408b86b51d1a40741b1c03b275d022e11680bf0dca189415785f7050e406cac6841d0bca21cc401822d1e9608ac7da801f002e24c41268e052032022cb3d83c3297a404a147c22f045a02fc90c8987045e08b405f9219122e0d8c4bc811105120ac4117822d017e486408888bd01c6245c10387450bee0a1c05892cb1302185c222828f046a25ac22c81098fea1df4084807911c51166117822b22f6111e18987bc888b044445e80e30f921df408496670a790d8e117822d017e48644bc8111055e262c3058207239a50ac452885504a24c92177c7f310ce1fd43be8111045a570c49a92ec817f0d8c22382ef017e24b422281ab2976116415781110f3217642738979136a182c39b84fd23a24d5227ec105083a26a427189af040e3134ad692ad27be00e4a28881c89cf1e642ec929d0fde219439d86f30d8e1b24274898488b324b405f8445035652ec1b18447022226ec1578799140617649584445888e11142818932888b111c05f892d088a140ca5d4445888e0d8c05f892d055e1e642ec844509e213f422c8979130a261c363821325c911661578459099b57244d7820d11d1116636484f10f32176422c89af254226a222cc7990bb24b92222c92d055e1e642ec8111123224bc3ca860b1256084c9424363888e02fc4968111051208b415888b30bf252ec14380b106c6246449988b10e76038c10783670fea1df42a843638222116446a80e3017e24b44dd844505120ac422388b3045a17e414380b129760d8c084877b0fe649ac485436388b20d8c46a4459925a02fc22384591182133408888c101c625e42228289045a0ac42fc8287016204243bb87932e05133603c88e888b324b422280bf02220a241588447116608b42fc8287016252ec20e82ef253a5bd43fa877d08b222f407181091262170c04d93df223a09aa223c0bf125a044414486cf0562)) (q (ReplayFast.packedGroup 6 0x162ca8c49f588161b74b50845c8e230b0438849f3a40e172c21f45ab875e16aa4f8c56b29ed27be07e82a093db01ac03381fc833b07bc0ce90670c32116a4f5cd5d050d27a6023893293cf02a40fe49e58d3e541a4f1c0e50c124c223e8c7d107f1248634e86c08d531aa40ba94e52e6a00b443d81a303f90006000892093c30004996468180021a0247fc00111fd23a600088e8927f000449f46f380021bca3cec0010f39277e000973c93bb0004ba049db800253d24ecc0012df527560008e9c895f000425749d38002525a4e8c0012aad195600086548c9f000432749cb800259024e4c0012c3d271e0009672937f0004a5149bb800252c24dac00123b5195e000865693630004895498b80024db209bc001026d20a6000882892f300048fc4973800247ea0e1c001038525c600091c28f9b00043e64961800244ea4a8c00122f124ce00091368e6b0004898472d80021cd20fec00103f90316000865501891c7e45d86bc8a2f0114a3841bd800206f489b4513a5460c42040c55d071500066ca80810002366c694824d1a2100060008517299a35ea1ddc38307cd07ae031929e810302041e280811e8a3442040c0010e3e1cb40f58d6501025bf435c40819aca07ac6d38da11b2a158404081eb1aca369c3228001077635ec248848719ee048c2898468903f4f5435c47678a6a454a393c1b101791456913803b279d14462a1853b0b6d07ae2428d64800300040f58511198107ae0008cd3070607aa288c4850002334c28a8cda83f7191449940018002095468840019b2a000465981fb0cc2144428a8f45198114566598569090e11e46568cd10c8a048c28984690922331465a96c512a2366a289c645106248e2288c71f0e5a0f0c35c897312f233120fdccdb090a33040f5c1eb078a25c20f5cf45196500060f580011a9d07ce14b828680031c9c38f81f30e5a000418f85110cc207ec35c864312c2191c32285ad0496144c6a08d2b045e34d4a50891d003a262c16b45138a2a144ca17847728ce3492288c0010a221ad46d345118e3e1cb49fe41fb9a2200d49d64001936a07ec35a85b51a2200d400085111e8a207c9d645119e8a35d2000cd110b3a369c0008645010311e46c740018ad200d44da8667111a1e1c3b38487136233ec288851702f6000455a8ab91576520c04049b199ee05ec6a341fb936a1c7c39686b9289205ec23d8d9b136212146848d172892157491d41eb936a1c7c39681eb0d721a0c4dd41eb9a9e26d40fd81eb137e02c408e8511138e29bc03c8aec938f145445289c7137726ec55849c78646271662984b315b126fe4df8ce71aca270e21d94ae937f353c4da86b5006e26fc6918961238126fe4da8f449377144428a8be909662faa4dbc43b012126d61e183d7079a366c4b98d7a936309646cd49af87863d124d4ca5d144229ca4b8c3c312e2366c4b98cc507a6357a4b8c3c307a225c24d1c75512d526760318d70932b3d3c37591568f771eec1c54991879a26124c7c3cb13092636008933e931709ec19e4989906251da4c3c58d07812616248896b280a4ee24c1c6830d792606023815e92ff163c2db497d9936257c5784979879a33324bbc52f22ad25d6a19841a92e7145428b83b892e3516c28a85171ada357c1eb93f9198125be02091d892db0a84158496b892245aa4b4c03b2759259e20e93ee92cb329c4af8b0492c3191432389611a2d258e334852f22cd2586a178d02928f251c5ab495f896612dc64a4955a29a010467f4951846651841298cb2929f05ec88f481f8c8a191c6b5942f1a7511260c983f50852207c413884908921c3c265494b8e561c7430e86190ce21af24a4c1930a16039489e8ef6928f2ccc59e4945a5c62a1c1a18a888e230c743889551061a1c6446349438e9a231cb67493f8c7a5a4a49dc013238d1a06022932c8ce31a043388554927353849a349378c8e158437585bd0cd2221c89191bd27c524ce2b5922e92634f6c16b414b829605bc254492f8d3a1af2496c6c70a6124ae39e86309253038c92449278bbe3a22492c74b2729248e0f39138924301b4a52491d8b6616b42aa49198176463a37bc5b50ded245ea208cb6922b03fc016491381aa032c3cc490f8326494434290c4921753848968df08d43064c10396ee8297129c9a386a105a50006000800b029524261539410920b33ac1d2412b8c1204aa480c72b0e3a1aea47fc58f04561bca474c5912c7d006600c973091cb0064b9d48e38032566a470c0192da5236600c96b891af006492946d980321b622c5c0190b15068600c81a091ab0064b6648d380325992467c019261d232600c962c91830064b2848bd8032588a45dc0192cbd22de00c92c29167006472248b180324af20c6c019031922b600c952691330064a4848938032526243dc019270d217e00c91e890530064997481d80324aea3eec019242d070e00c81c28fa3006444947cd803247123e5c01922f91f2600c919c8f7f006488847998032444a016c0190059155600c85548deb0d1c86292df0de91e5634f94e48f2310d49fd470b82d21d047eb44d18cb2134423b46f3803244ec2e996b88d9f025c05e4693807e4eba307c73b06364dda306c6171195170e12690f88b0f048432387d4870f00f41c3455183e21f3229ec22f04565caa132c53b04c914a639d93e0873f) (q (ReplayFast.packedGroup 6 0x32ec1258d049b433684a8b802d08121552787d3d122bd3c161248fe89bfb09541248dfc9203184c30a867112013bfe119824112e7091c4b945c19aa219e42e04efd8e9218e43578544927324e4a854ef98e321c943204ef78c8235fe30a8d7e9de30b1c16583249dcb595c23f97169dbf086c08e4eab83da02bc3df493f815633122f9c8cf13b50cce199813905ad17ae2f985eb0c7a18ec45d8d090df224fa753c35b0f7e00b40fe813906213a7e74f8eab1d4e07ec7364ed782ee07f2510c1a114413b46174923305ad3b1618c8c1c9d8757bc6314ebf954a08d45644cc592f23312257c4af0d4a1552730c0411cc13aee89793b09d630124b434da182de3682756cfd11ec209348324ea984a2095c79d4ea3a49e39ca750c57527a53a7645d85449d270d640fe4e8f811600643824d498e363522746c735026e1232745c54107813a1626b841a9d071914091970e9d030ec40164e7f9fd2107c7f94e7d9f4205ec7714c898966322273dd4d51f0539e6045802c9ceb0d6c2aa8d2b0cae54da738cbf722fe2f5a735c6471f4d399e7d28e7308463e6a731ce5104aa3e92722c0a900593906120823f0a6e5032268c4d109192a564a28a949c4f1d143824df18c9e195c1744aeb95e22b64545819515d5373e627917f1915371e2e386e29b6f59f43c24dad9a560c426d3c5d70aa9368623884a89b3b11cc2834d4f8dbe1b6c48e433f867e1b6c6a74d9b8c9e19542464d958e561c7435e4d5f8b1a1a924a8c3590e5a25446af4d8f82aa00b26c5d0f51ca20f4c85d4d899c3a0f4c8304d838e46360a6c3c8bb0d71360e2eb8d2a9aff184c46c954082ef006c0bb4d7b880a44a24f2c74d13c935d64f6823e9ae334ac3964d6faa1257a433883249adb5c94016437f8d3e0c7c1bf4d6b8e86271a6b3c9730489052e8b8814a9aab35546414d658b8e357e36d85549aab2b9c2598c789aa708345084d4f8dbe15526a0c35d11d246ba0bcc1791bba05f472b4d3f899e50c269dc8e9077934ae35386a30aa934a614481110c3e186c693c8d92a1134962e8872c9a4754942664d178d5a1acc3964177804605da673c657221127164e28c5699c3339c0c08ce09a23386482883d320b5342e915814c9a0738a468190989a1322ec35d4d03879e423267fd135215d33ee669872306fd33de36b8cd299e702ac6a24ceb8b2e5d8a0bcc18102f23cc2673cdcf02fa38aa670c1791e15336e70c8eff20b5334e33e8cd18e861c12666c1c7038207f2662c17703f90b3616685548793423471483c92105330645d87cc996b54ec449470da2d21afc2b988ba893f04c4016449d8232044c0fe41d590b2215441e8849093a127c38681d5099130ae02f9504962747aca0e499f9ce63d4401c941c827f07bc0fa813e9313110c168816d06e125962c387ae906f02ac0fe477191761dbe07a87cc8ecf09dc2eb458780721e1c3b8924c8b0b04d40bb44598f3212a202ec8d90e3d014e02984b509622a44584834715c5014e029805d068e259202ecadf173631dc22c8c7480a72a3c5b48b1308b22daa003cc2b00c6007400d805327aa0f942b884852dfa11e4243843b09d2140c217800700ba06a2234c123036200e43b780c080bb0c9ca668cb708d2161402e858721b61d9c86545879e361594091803f22be1e9c8de808f1a4e15ec2c390cd286e40fa2c3c56506f216ec4cf94591d1d16167c990d7106e3c72234c32706ea11a44c48ee31f523d047d58f9d1eba16142b085bb0b0d2626792883721ce4404768904f0ad204844cf4837807e15948af87ad10c6159487893b1208911a62348f2700ba20dc1ba83270ece3bec7968eed0b76159432381290b0a1f5241bcf211e46399c77c9227106e51da234c05d024600fc4c48cb50922438c2b2915f0f4e20c4a3b84690c8a410a65ac327208243aca1b93f310ed262602e803f02460dd41938989196a15948af899f0f4e3b5474991bd286d262602e803f02460dd43b3856522be267c3d389891d2101767718f9b00ba1d9c7d74cb7865e0a1a3b3cecb06f21d9c86e8f1f1f2e15a4091899e8ecf02641bc84910ece3cac87e82230076048c322970c996b3cc48818ed321d243fc7d7812306ee15a44cf4007800e30ac1f289790236023a659c65705a51d9e7d28ee300bb01747c842258446089479f4007a99a30ac9ea842f0876121c23c96fd090a10741f2857106ae0d741238225000e0ac43128da31aee36746c58d7f0b0a1d9a003c063020a349c2bd8d551966362c6d18645000e3672659cd8919e633846c18d371b0d32b6390872f0d79329e8508ea91ef20d8c81b44dd89ba27ea629c4b5194d313631c953e93f7174420d481b8b7a206a446c2350e760c54b02836891130c5411a89fa81d703ac2234335866a09fa3b3c5bb06ee158432287668a8b0d642a2872c800f16ec1bb85610cce221c44688890a6a1dc44378007044a459c69f8e809893026428a4c2b80920f94046405d82460ddc2dd8fa71ce63cfc04c80390c8a158402e4b578922048c322940712d5032643d802d08ee03240d08b33880e02ba55ac4b117b52a1e2b883e52d5201244fc4a2181561062502c56d2e39280e830817d1e210f1e62483c694034d3c9ab40eb862a08d407549ff841a01fc9b949fd80f2082418d92c511ed27ee12e960322f527e6b4c963493ef) (ReplayFast.packedGroup 6 0x101c20091f8a2073a3488152af8dfe1be46b852ad8c4255ea953cd432259391617d81351c8a07f2950c3ab080615527d6c1ed1f594a6e157912b22f14a6622b96990c32522a269c4d309194a262368cc4a50f247413b82d69d4f1a7c753519da33a09fa61bcc3729c1360e3958d829f5f0b54a9d89d2826b04d47d7527d894a0f9a3e5c6f912e61f2a935c74b2dd549a634f86b8a4cb1b5c4dd51039b3651aa268c6b509a251ac8818970a4b3467446c4a479496282c2598a4697fb301455d84b317f908f611e8552a4a70c440d18442a49f277cb8d524d9a4a104a923cbeb156212cc5f4524195660c6c5eb523d914a2faa6e7caf51b9d48e624693c9099e50ca749c139026a3a4c16844d389a611da917cd25083148ae8ea965888174f242468549081611da910c73f10f917362e685d112e1487e7c1876d1ce51aee3a186baa43b15b47ea96212d31442e35f8d9522153cd63a38f34a4030ae49009488a43754ec3274d258b9a349290bc5cd0c3a349a908c47b228d214eaac8852a41b27eca5489c6a4072fac8bf8bd4a40319ec15c51fb89fa57ba8fcc3e72e5a2f3426a88e8a3d75d0c7b251e9842a48ca0c4c189041a49028a2d0b9228a43828f3ceb1150d3f0e7e18bd4a3cb35ac19251dd8df61c626b3c9c71acd2ec6259820d0c222ec28edc61123b32b742598c68a3a3022c3e64be7a66a511247ecbed17ce23f45f54af595ea322a8e4c1312b611aa6354822f2a15471e7718fa72abe3e0a8e2c45708aa4da40f381f52b09470e6ce848ca34f1e34457519d8ba6173c68b518faa121d2c35f8719138e0c92846c35b0d3e277a65fc537197d18ce359908c895f18cc2574f27a1da43dc7d090e928f63c9a8bec5fb1a1139960218e64a2f3444c1fc516d8e1e4b928abc7431a1135c61ad8d709adb180428385c71ad9454e18d83151599452e9b48cfea28b1084764513fa8da45aa89ec2b711c535b60d080af1ad9214e429872ca277556420b84150dba345a89bc5ef1a5644aa898cf451f4e3d147ad8fa31f223b8c91e9211298144be7f48e8708423fca895c0f513b94486a7083e6a23f55643b4872ca23b0cbc683cd0705ad444e2a085390b6d4446a6e943b116d443ea8d946a9f1f2bd47c78af8a2170f8cb4c51038a7654fa730c03d1cc1399601d803f1cc944060cd8f72a1ff489466947198e461c6435c50dba1b65042875cd432d625042874cf271d8e06c484b50e78e561c9432f8898a1bb06c42c350dbad6250c269fcd3f087d42de9f790b6a1af13444b850cd891a51ac23b84eb07f1432e1a38c2ca1830dc47d54f258116021c79285549e7b1d0c79e50bf845a04f49ec8275005942ce85b8dff1f4125960d88964a163226422d50ab8c1230c2853c57508624f4a852cb6119420d1c63250a38a925be284fc0152401424e24684e108ed423e5f981691565169e2ae85a707151c2e5eb8bf317ee1c2c559508d8d5a277c46c508b891a0ba409e893108ed410616083389f5b07940e545458e9215127a9c20b2081235604588d4996b0f8c7a949ff896e27fa31ac63519691f462e387d093931cfc4e442658a92099236dc6db1f5927d630c89f4950f2a1c00350858ca651d24a1c3211285417621b85be8667196c199504f87c65aba0b7c16f2ae525ce1198972a0930c6cb30400f86ee003a822c0372d85410e2e4910aa083182cb8248fd8c1223f281fd54d268d074601f81d09393169493245c58b8a272281bd12d29c140760e381c10d01406e5cc8235182533fe20e8cfea01f46ac87a42cdae6641e20cfc19f05993416807905d0b7a341280ac65f1b4d402e24682e527b240169ed91b29ff33f742a4946a9fef09dc32e4da78116369a7fad3d90919126627e849916353f9624684ed08ed3a16742843e9fbb10fc274841a9faf39ec7d04faba2da3eaa7e6d4db1d4d3f2e6038bdf068e2c8a7e4cbdf1f8f0c6c55c4fc386362ac2213c4272b5614827e0c50709a6123245bd52b116d3efe23c84de9f7745542f04fb98caa12aa7daccc1003232b2166c08b059a0cf27d7c13903f9322618d894519113eb616383389f572b6c18a8ac486cb41841e2906a85270a4c1b24fa9811621ea762cec515cd322618d8c8915ad3e765ef9493179d3e5e62b96151f2d3e6677883389f2f326c7c9c73b2d4931d684f8f7904b238aa377c73b0dde22425b4cae3096a31d2548ca91096a2da27c7c4b5193d3e16283847d1f031b6432f42cd84ee0b3419d4495892a2f1a7bec799095530fe1a08c3e9b4f1f746d34c4988463122723c20d15b5389e5cb82351821372645e8e269b7f391c6df841f1b91391e21284211c8d3dce054827e9ebb2c7c5ea834717dd36c666b94b71b6132261a08a9480431ce4010852095eb322425884b715e932266448ae89ea707aca7996ae9e9f364479e4f47917658927a1cf5b1f3e3e6c7a880ef1eed3d067ef8f77049638a279ec8bb1b0e1be43964f3b8156105279cc6eb1ca53cd636a872c9e670c6c8bf4f3182a2055c0164f2580c6154a6fccdf904aa093c79c4df99bce09246fc4f23a1363a9421290828d530d6c3544f219c52425c1e6908c9e3f425c84683c521053c7632086130c2a236278dc6831b0d35be30986151add16160f6858513b60ba265dc2471976093c1248cae9e2709547c34d058ac657342f14cbb848e)))) (q (q (ReplayFast.packedGroup 6 0x22c510840d064a1a7c72287a903fa1efc056840d064a0214045811b022a020c510869f1c8a1ea40fe81752c220aec08b8275062601cc22b8a7511aa140c2438cff0e151ea60f68311052e1ea49514a75822a046c206832504ea1a7cb0882bb022e0c4c03981fd02ea4a9438590af150e522438c8fbf0a0d195635c8655123916167358f5a8aff3cfc7d18fa71f223e6c7d2857f0ab21bacac7440d823604545108085010609d4045840d005a02a40fe831f0b0a5aec045802d04f242fc1749517090224741f34a21857624fe08b8286919f15048fe880a85770a0c04280830116046c08a81170576235439a802d090e233c13a80af07ce10d42e482af0a0a0fe215dc283057518d67768f29049a3b8a2d5c347188d169e876902521be03bc82342bb8116021408a8117055e09d415d8a870b4e1a74b239519240256fa2d3c2bb071e09d454395090e3215d4b08808b010a020c08a8117055e169c192869f1ad648046b645a7822a020c13a82bb150e0e3c1528575010a046c18f85a7022a5424b08808b010a020c08b82af273e154c89e8d6c8b4f022c18f840d127e00b215dc2a504ea022c1f382af0b8a247432186af0b5a16cc2ce961116de1764042811b022a045c1e182bb0c0223048e8876f1f32180cab784010b5639947a293ad211110065e886291f390aee157827507ce022c2e2891d2a2e190c35786b70b3a0214041811b022a3a34016961116de176408b83c3062601cc2ff94b30c6a1cb488186550cae1b146a7814113d20c7c662818f0576329c2d384012139169e5b795f11aaa476c39b92ab168d10061b092e50fe23a7c3da896904bd0aee5b78b3b16721844618917f2bd6182c5d88aa284eb0f8c15d85a704ea10040328087008a022c51083af24b20a1a510c6b314420ac414392ad04e609bc68b864f23ba13b43714a21ae321902200c06504ea021c022909f0b4e1acc35682bb07c63ac45108a75064a0a1c14b827304de0a642218d170c9e542c20096250dc629dc26a90ae94ef14f4afb4401880247743714401880210fa510c08b0d663bdc158453d97ae2c841a38bfa84eb169c3568065022a046c0428a75064a09d40ba91470a7a04dc0169695144109d603285a7022e046c53b82749d4f1b8c68b4a77810a122446a4275854a538453a811502360c94b088085022e169c15d83e31d62019404582871d4e02b413a843f215e19ec8ca95f723f63f2a53ac6830b4d1bd6b4b82868d53285453b84b314e9169e1f186f5231e1aa403282bb1aa2484c192831307c63ac42bc82b100ca021c0228287052e09cc81f893b0b4e10749e490ae8b4f0f8c75883c300e6169c84f946b0c863f848e34ebb849a3fb2354c2a529c2046c37a832500ca02143548115022e0f8c8c782bb1d620c4c039808b050e3a9c056843f1ce342bc38546f58576019418f86f524260f8c6a88065010e0114158909f1d620a1c174826f04ca0b5a37ac11b022a045c75882bb07c61c64042831f0af201940458287081a00b413c80a9117633140fe83af094a155432f857b85b20992206c735026a0ba215dc065011615ec08a811b010a1bd4192869f05760a94a708ea71442045408b828308192886011925303f9103615786b30d3e022c2068eaa881f44f42c88f3c881b10d492742bb87c61bd4192869f29125424176857b010a046c08a8117055e04140458eb100ca0f0c14182a529c21aa47538093004639c420e8cbf179a0784207840d14424f5c0fe85570a760bec23b848d13d206ac15d42bda13a40d49d78f7685770af484382bb017a356a15dcf591f1a3d3475d82ba857b3d1415e4e718dea0c9434f83e30d7215ec04280650236022c08a82a529c23a9c88386a90506584408b8eb106263c6c246918d062239c421a8eaa9e3715ec04286f5064a019408d8115054a53843549611062627a42818e708deb1a0c2bd83e3010a0c7c08d81151d62019437a82d91e35401e106936f23993c6e1f183c31d62045c886955b1e8a3e9c7ad90071ce53c0e6ff90868deb1c6404582e9026a00b48ff8ff48b573b6c7b8955f1efd15ee1f18eb100ca01cc49d909f010e484c02282831e3615ec15885ab09ea01cc75883e31276427c0329213010e01141418f1b0af60ac42d585ff064a022c37a8633075e166430f82a101ba4d3403995f71f964654523924917f91bd637a8543075e51aa37ac5f10bfa022ca8a8bcd208644b22d5c3250dea463c2d546f58d3e1acc92745ab8d3e0bb418995090e32522465f86f50b4e0a241e185ab1a8a3a8c8a28f030abe101c3d391bd1e8a42f481c82bb203d1bd617c82a103de46bc19e95908b570ea4205912c8b4f0e6c5228bd717f25bc438583a917e115ee78d8065010e0114017893b011617641f18eb107860c4c31287490c6e17e42fb85ed0bea0a9c37b864f0aaa5384330857b0b560eac89d908109f21bd42d3955a8deb2f5c5fd86f5164142061898f7b1ce1169e2d39144a0272294af74e7195662fcc5fb84b31ce11e3e5228bd715662fcc3c78bf69e370a0c032921307c63ac418f910d1e360ac43418d2905d21c6424682a127b207bc19e4f1b81161d242f685f51e353f866ff955a857b3d6c7cf82bd1f4d3dee7518f759e8a556a5f3cfe11cda3dd47bd8f71007a2f9a781cf4521123c0c809946f2101101e732915e8803) (ReplayFast.packedGroup 6 0x56cca189699242e16740c4870b06c73e849f790c720760d8c759418996de06245a98c5715da58548244189811e0abc03982b5031227141b487f10f1a134c54f8ac3111a2bc20c4d17f03122b62178c40d04ea581c207827529ba581c047811702360a94206831f0dee584408a95fd05e20ed4024802d0b2a25e21dac48d0a0e3f0494442f184ea5374b03808f022e046c152840d063e1bdcafe82f1009200b44bc851309d206a2178c275011e5844206831f0626023cad9811709d2123420e94dd2c0e046c15286f716de0454afe8073050e0ba42ca8d3f0baa0acc13291b312f207f41da848f011a05842528555005e155c2bc859d05e23c7c3c78e7b27de457c78889651d5d1e3e7d093ef22be3acc4b28f1485e30bc43c783610fe21ed412f825d1bfe457c89f907e8f1f1e3cb0a42f19822389c12e87b705e11e3e8bd87f10f6a097c3c78dff22be3adc3d790dd1e311e3e12f825d1bfe457c3d387ad0eaa218c8b590ad0dd619aa37bc15b0dee0a1a2cac595050d1bde0e58595a23a0ba2289ccb705d1103e53a82e8881b09d404782af2bfa103435a86ad0d6615cc4ef8513081e5ad4341866f064a583c273921127f1144e2068489081a1a0c192934704ea023c15786ad0d66045433d96110d6a0a9408b96070a2616541e38049287657dc02991948b2b1a0c13a808f2c220c4c901923d1389103613a808f055e537420680651d62165404680470dee410c3c78cbf22f25314a8481e08f1f019404680471d62023ca6e9043055e165437b9611054a538414185d9022e041420e85fd0a0658845b783130f1e4654aad93ef11ab0f447d1478f8f1e3c0c7a58e6d012e2f9a3c7d615114a31644d28b968def17ecb109488881b09d420684391d41154e9ce8bee881b09d4047811b022a581ca6e95fd081a0c7c2a989e9037e20a22a9c275011e5844206831f0d3e176415794dd0aa61bdc82184e92aea45e41e388fd17a91bde3a185fb29121b54626872c8aa709d4047840d268e0bb415282af2c0e12348d984770a86144495183c72262556a289c2af298e47a428281ed0a064a6465f8faf0a25103614185d904ea023c08d8117055e0414b0394dd2bfa0c4c192840d0b3a14447ea921d0d5e58444b886c50aa65aeca8c802f008e0ba476893d9244a0c9c8bc841d0dee3f5c9f78c471d5e407c2978b128def2dbc7cb88a518b2184462845538d8a023c08d81152c0e331419982e902b64a6c04782a50bb20abc20e85ff0aa61bdc385c0531e3d1bde85b8fa08aa72dbc8598f97114a2712269cc1f0305103613a808f064a0a0ca6e95fd2c221c64a849699081a1a74b5d95192c8e011c0f682e9067a4f62206c3c7064a09d404782a5273e0a0c08d8115022e581ca6e8313198a103416c815b067206a42748dcf1a8a3dea206c2e904ca134a15dc6db035109d615d82750d6a0e4624283e68577154c37b870b0aa60c9434f82bb213e0ac41c893810e96463c0f283e50b6616b45e8826f05320a5c4e98310872309d415d82b126d21c2c2a98325268e1a7c1e18bb1150e012446a838f07225424043828104e60a5c89a823d1e4a536c321865d090e10322e1c5c320011036206878e976309d415d82b10e16154c192869f213e0f9c2d985ad17622f46143909f008a145ca3980fd29b6202c32e848d203a26325d8c6b70d3e022c13782730532274c48e8d9b29b6484a385c5530dee1c2a3c7d08f0f1d1c2e2a9870b0b66171415d808b0b5a15541f2828507862ec490987a913192ec632191c714ef3d14623470b85760a0c158870b11ab427c46a4a21808a51cc4f745538aa60aec84f893b011609d418f869d2d765a2ca8c96470562011c024804524fa16cc2d686b714ee0a1c51082e894ef1714aa5470b84ea0f9a2a9c553176213dc2a984f90e961c2c15d909f063e24ec045827505624da45e883e50b6616b435788530b0e29dc158808b07860ba495a90af050e09cc48e8ca78c86311c6ff8fa71f6239ca623ceaf217a25a47c14bd1a702078c3a5909f2a121c641f3935b13b25bfa0c6c5f7031a19022a9c553176316d43a4808b1afe213c32083810d3222c22bfd145049a44ba2a9c57f0576427c49d808b0562154c17487a9043e20a433188952a89154e15d82b10afe427c045827517622a1c02483911a521c6404380fd00c60a842a9827305d2155445d958897630aec158857f0e1609d41f386b70d5e161c17485ad0b6624ec04587a9256a3e141438273123915fe18f857f0576427c87f808b04ea17bc2fd88bb2c4a0f9453b457f811615fc3a485b51afe213c32086571161268e07e880a8aff1c2c15d82750afd161e4ef83f88aff0ac49b482d9063e427c04583c3062629dc23c8a870092542404380fd00c60a841418281226a09bc16b8643081a15fc0d590e92bee404c59c440dadb2103473385650b0e00ec01f8e688b0f457c9d687a721e2400c4d190d48aff103411295f70afe159431a803f22be4eb43d785871d9929de16c831f04ca0f9c943908a8e1713d43854a75863e43fa385c38f0e160b6415d909f221d288694382990cad2356024808701fa542403182a08e1709d415d82e90f521c2c1c7935c8f53011c0e281bf13c11c2e1588047213e24ec045821f13c20e3c27481a907ce353c44a440da00243e41268fa485770214041811b022a)) (q (ReplayFast.packedGroup 6 0x1a221ec4f50731051e2da89c30b5216bc3a7913903ca0dc4045862509ea01742438479090a34441cc85b90a9236cc008801505d60efc1699075123641e40a3843c8f3b16a42d785b500d21d3c157808b054e0ab431c913909f207940f495d529c247c4272869f138e5b3c73a93890f3a151436e85d32872387414380b115d601e44d48cda9a231a74a9c847b271134166af85550b163ee221ec565087a457a67ec17d03023752647c2770aa92d4e1718cfd05d51a9605182790bad174603788b68933158c7dd838a881711bc246406d883a46ac9f88db701b501a615385b5093216bc034839900224a7caea4069855e022c15382ad0b6a12642d785a90c7e017431c86a51b2241d43ca8af509ca0ee41df94e1051e0074036806906e244a47d585d1201e25849f881c908151a9615382ad0b6a18fc352879509ca5384ae84af58d3a5b4435e8ad78d062aaa3cad1f5191e3f0a352c08b054e16d424c85af0b5218fc02e8d892baa4fdc8f886a50d3e2bd469282cc89331e5431c863f054e16a424c848b2c52271c12095d492a32a445a94499811616bc2d4863f00ba1e542da863912a23414272808b0b5e16a431f805d055a32ec24c8ad723ea1a7c69249518d3a122435e47958b5225442b886390c7e0ab4153808b072e01746d387950b52022c65d8aab0d3e54dc2a289d31316008c45b4795a0ea16d42d482af011625442b8863f00ba0e5c6888da70f2a38726d3c68305d5344634e86bd08fe548c1478f7c9a0b0efc1dc8069080644a24a8c5b50c7218fc156808b0b5e16a402e849915ae17542e889c712a22aaa56bc5a90b5e18e431f82ad011610fc06b8281019a379435e847b0d063df47e184e52c620ee224cc08b0b5e16a431f805d0c7212642ea8a95886e0a1a4a8c6830d7a1a748054499883a0ab4312843f050203642808de512a21af434184991a22341240cc6eb1031051e70e906b20e63c040a38e9a859b0b34830495181160d644a887231b4e195c19c4945928a2a54573834115ad341668290509c4f007425f4e1f884641ba6fece1d02f63c026f7d1531d891b8e2e986e28de708b43794de58e461a646d34dcf9b2a15bca9f427d84fa0a826c7c72d1aef26ec311491b9e6e379448d8f569adb4ebc8194d41a40a35044054d4588b603fc94f4cb7a022472c74d47b78f6e387a4d1c6211345323e34f8982988b37bc1e78f949347040415046a7a9e607d48d786a7061d09ee13d89a29833006c00e8c19000112fe00d81a913d900ae01584be986f54dc8f845cb8b961d348c8908d004e276260fc91d0b9e174c4b04c11a68e24e25f3cc3707dd2f46669872311d92eee0f782a08cd753841f446658cd614ac3324bb1a06e4812589c15d1b1d2b0e83b8e1d04b23d9255bd2e9249221540eb884924a12aae55b8aaf062a2aaa55bc31b06322eea3dbcdfd0f6d2a1e7ec8f6e94eb22640f049fb93da4a7a4c5d29f003a5b9249cd10d29ce591a48dcf6313223d9a47ed147221a129c254859729cd232e25884b7156d1a96b68823f29c209040b986a4903f16342db47b7923637ba3cad671248d1e3e09c833c8e172ef418c8ab08def04d416a46b3a7b64612289c2190e9a4642269c59515e913465fb8bf924922912252d5f3210d110e44c8454870314ecacf41f7979e0d0c60341899a9e0ce20b0c16106b60c94341816103ee1ccc39084430702045c0c48287282607846c893a32502001ca668d61215e591c2ca84a48313058422183810e421cbc40f82af02c207dc3998d610a2615b4b108d912c8e5a6426981171b221c8494084d1055e06249fd84eb27ad06260c48d6089a313442cac3c31f1d144e1238d0d049a365a1c0c72f06ba023c1c082b08887058439987210e5e0d7422181170a260a1ca0995b303c2001c35c451382c20d743998443055e10742fe8d91274658845438d6109a2134e1e28d7689a33584252cdff1a19110e04782b10bf2232a207c6b30c9e3a9a206c50313d10ed621f84d513f50d8e6478c4f068e2d32178c3c71e8909d66228c6706822d8a0c4cf451d45058613a808f0236045408b960729ba57f420681890d5a0bc40b0804705be50f47e6832482c309d4b03808f022e045408d840d03120bc435986ad0d6a0a94a6e83130d0619bc33d867f064a05848ce828682c3536c0468049011e0a9449c9611022a045ca6e95fd23d25ac428395b31a4a48342aa90b10b324e0c0b0808f055e0d8cafb80531eb90d8e04782af2406425c1b18fca85e30b6c842844305f632dc0fe4189881a09d404782a50236045408b960729ba57f40c483250d3e0bc402389e9287a1efc4c583b51f990bc60c483250d3e103413a808f054a046c08b960729ba57f41788049005a25e4a6d8cb7076b0b542a4930285e30624192840d04ea023c152811b022a045cb0394dd091a0ed42368795127247a417843b584ea023cb088189081a045cb0394dd2bfa0c4c03983b5247239c21dac2af2b6651ac7fc84d1242e150cb734363a2fe2abc74c8be085e30bec0fe8cb7035106262068275011e046c08a81172c0e5374afe8313063e5844178804705b220a40168287031e07b403296470312121c1da8dcf1f1e0d8a1dad29919fd0626a6e95fd2c0e011c0168065011e045c0a0811b054a1bdc2808487083a023c08b82872c220a9415795fd09d2) (q (ReplayFast.packedGroup 6 0x2a46045891d0c86381462393ef2bc23e9a15dc7d1011603141428d19047a13f412183810ada1ad414182b1057607142888c4d054207bc0fa96470a063d7418f8e052116442444f89a885770ac404580c5050a346411e84fd0b8a090c1c0856d05060fa427485030116247432189a30d5e1ad4548857b043e0ba40aa815d13de1c9433b957b0cbe006c15d80009523268c20e8e7b064a263481f89868fa3022c06282851a3208f47a084fd8b8a1adc2b6897f07d253843c883a90fa108f60629321152217641428283018a090c68c808b06260fc411e82a52282538460c83251aea164c3418f4d03fe5a6438c9615067a13f459d4c19863e0be419b8552847b031454882851a32022c1588d2918321a0c31983250b3208f260cc0c507e2090c141871918320c948868e051c4a26a4281815b197e428c49c908a9c4b1b6c19c833d05b207b4b23908a9c0b37b47a28e3498330c7c17c83390aa52c6e7a5901904b23812548c0c5151f426471482591eed245654884b709622a3a416c56d12fd13f645290ab24c5125627e849516351e468869515240903ee07d8914848713dc1214623a7661992257c3230561100617c865e84870a140628d190486022c2f785fb1176589462689dc8487022c2f785fb11761d0c33d86e5018a0a0c14285d90786198c427913d11c614142ce864307d234641218cc10c0612bc15595b50ede3e645b7832506224724132815f005e10043118f71074e3dfa311c623074e1ab67ed824b1c49188e4168fe6895f12bc04584eb018a0fa42fd85ef0e8619ec42782851a3233043c888e30c860f0c3568622895f0a1414180c50bf617bc33d8743109e022c331850511c60fa468c8cc111760c8c18f84af0af63e3c10f82b11ec630649564791889a1e42311c285050603142fd85ff0bde19ec1e18743109e022c3318505227a1674471864307d2090c68c88bb1f66188c7b38e7b207e26341e04fb393460ac41908f949f2f394c12590029f2b2fdc5fc8b7b148a449c5df4f8f8af611bc32f44af8bde17ec04583590db648648f688e305b207b447484af21153e3687d90bd07aa394a7c2d00523193deea4a8e88977b25cc4714a4396f22ac45f68a43092e2ef27b3c2a306490e9e1d3856726cd07162b6881e837f07140df81fc8c471bf44ee88e90c451f462c691af0ada0a749028243225210d43e84f599c223f141258f589ec717ec4ee95472c1d370e7c18fe9049638d26decdbd0922370a7a6d5b52346450410a88c903f93d261ad85fb226d3d0e05787989e7b092c703475d8ad21d748af4243a21a090c6b8437986e60de485a4f378cb64daa792cbdf17822e0c55c8f53180930fe61f8c5a9e3f07d485849a9928a01fc03c89a89e3b3a7c1584eb39d66571a78dd22922e52ab65568abd06862aba0fbc1f717bd3c6616c940e9da3508c7684f159f1a38f41258fee9e0708449734ed1848235d419989729d8b37d47d982531e913ade05d810a8f8b29145fd8bf916f62efc39b80e30f893ace937862c818b0314653d1bb02c129dea9d8df0818b031446ac32102c1031606283c30afd1ea646a8f828aff49740b040c5818a1346155816085770aec23b40c5818a0ebe1918160870317141fc40c582c20d5c84f80c50f522602062c16106ae0db41d783b306d6427c14284d109da072c28281ef018a1a742c39656818b123406283811fc91346047816106ae0db41d783b3091a45c449d9043109e0a8c9cf836b213e01cc0458283050a15fc27588e32432190c23781a9198a037426886ad94ee3a8a2bfc08f1276410c246816106ae427c0398d9d1f82141c2368cc501ba1344751857f0b8a24721d9c6ad249d0ebe0b0808f06ae022c142841d075e484c1d98633194e239226ec03d1ce513665c38a4f1812301c8938bc4875f022c2f8841d02c20a8c9cf808f06da0dac1ab893b213e0a0c75988d90d6a421433783b307ce021c1d583af11d25554aa481fd09b2137423b8fe11e853ace045841d050a213c755c8e50c8639ea591cc0716460d145e74e939d260b4a753d369221a268a74fc9a3221a441273dd1c71bfe311a73ad0831e8a3dda652cc63194a2d7a6d3c6df2081178e6d385e289bf1b6426f4a0197be2f8c58e8bd914022dda738c7c90e0939b6a6b85e493cf02944f34e6b8262274a733c319165132f632987bc9817079486045eb8bd619ec65e4acf81163c7255fcabf06360c646054abf959e0c5455f4e4586621b8a70dc749011615144e94de5a106424420f909a9b6f56545204da7a2aa0e220c6c08b0e8a06326c4c1f51d552da65b4843e9abf08441038a0696d313a4a18406980d2022c57ac63b0bda1c324e2c9c513a32da425b84b115bd246e8328e1b04b23d823cec2a729c11e569d0952c877f0b5c9ec972e80d301a40a3c7492bd21902036c9d101b501a603485b50b5e16a4036843d0022246c0a343b98f7a2aaa0a3c06d00d216d42d7843d009e051c3a782ad227207941b88aab090a0baa036c06d028e16d4034874f054e0ab4a7084e50f2901b6034874f227207941b885b5028e01a415691f51b1613943a7913903d2079c27c8639054e16a415784f509ee2bd47d58def077e0ee4008801b27e244a4036876912c25b843758e2907a6420a0a3c5a90b5e16d4034879d087a00440a3891b854e46620a3c79d028e) (ReplayFast.packedGroup 6 0xe3c14d80270aea180411080e90e96423419242f3a35e4814150427b802a013c33a4221804e0e3c013829b0aea180465f90a30726088424382e9063e1a7449c816f056209ec1df4221804e0e4c2ba829b0c02171c2dc90a3197e567c15c83c301d2146414182850706176418983bd064e0d649ed8da725ea44cc0cf91b32212063c15983af0e9624944b882b11b6635044ef828913de1a2c11984491636099c3e09123108a1e9c1798221089e11d40bd8e2d1b721d5c6f344759e1a3b6c2968f08889f3c2c85088771ef10bce63a84c12b420bcc2278a5e85e7169c53c82f314fd11266d984a908ea0884ad08449097220fc0d8862902f636f2314ced51cee14b476744b998be31a460a8c79168625246394449897205ec42390a50c5220941a3844901ca328a423d5c71d121fc43fa86090fb21df4abe810b184602ec59644b9897242943148825017601e46e2462999520d1c5b544b9ab8e3a243f886090fb255f44fe8c2884430884a4a82031511088631484b915ba2b7c1108ac08c532b2c5808221160512e6ae38e890fe218243ec8ac7268a2bfa23acdb308ea18a426084b900f2374c2488dd6907f2d041108b28904b2cc45b2822181ca0882314c83f108e448c3d882671db2517477a44a9895256843148a6914c229445328a6b0a1e18241a986c70e6e4c2a314c5a7145229fa2d3d5c71d121fc430487d914a64d1453d44a9943a28441a38a0688eb3b9c79782591bb10ef60138575053618042e390a32b3e0ae40748283050a1764189896905d20c7c1d7874b124a0ac416b835d003a25c46b3880b01ba3f8c59d89452b4223bc1de931b0ef61df43f9888311ee30c4b2c873718ce02ec5a5444f904a29aa218c73f06d2226c3f881d9234d0ef6ad395a5121a29f214dc4f701d1057e304860b154503a6013828501d2057c28282b905060a6c2ba831312d2090c7d6843908f2586c2a793d30732567c65f90a30b8e004400a912926d60ef416a84a91e4225ec2d388cb03ed0a6e2ba815b0a06141417483990c02428c00a85c726d60c7c16b415f804e03a40af8283011615d4189843908f2153c9e9839900220a6c15c961b0a0e567c65f85c727b6113c24a83bd1e410a6e013857508724f4c14285ef0dfa3d1c7ea8d1912e1057e013829b02be0ba4141831f057210e4b0d85072146171c23a89308537009c07485750bfe0e6400a93d30bde057c174828501160c7c7a38d19244a38920afc431004e013ca2680270aea03a48ba85f101160a14027843111763dfc1588d19043e057c1928933025a0a6c1884431804e15d407491750bfe10c40278283050a0b640aa857f05620a2407e88f30c522a3a479c97f1faa0a82314c719067226a44a38b3b0b4a23ca074c283050a009c2ba80e905720e3cacf86010b8e18a44b4824308f20ac41ae880b12e205845f34969890e009a314c02701d20e3c314828312d12546899849512a125a62ba86010b8e428c15c84872e4a141c9ed849505aa25467839035213a1a4c7bb4629804e03a41418575063e0ebc158835d071e0e4cacf8601197e0e041f7910d101627bc0b791ae8333066405740e98562009c2ba808b0bde22ec1ae89dd10be190c31086fd05120a0c14283131f3211e424385ff0aea17bc04588bb13ba180c2ec95090b3a0f7cb5d850509d62dbc9fd97390c5203a47bb8ea512d24272074cca501d238145b640e98c5a3dec4418c7b186a03a46364629914a18a4af84825944629a4532928f14c10bcea4a88911f261fc43fa86c70fb22094179842d165e02ec52a444996e2328c65580bb089125261a98948922b24544a88b5109662a2a7ced2631f39115689694e108a93e3e44c91289cd339a401c803f1ce539a6771803b1cd10a7e14f823e9f1b47248874f7f931a4d4a770c01529e13b6677088811db13dc607d845a9ecf0d641674d7b805a03ec6bd48d781164e8446b4f639c4e46623c4c78902913d2ea0891c49ceb353c19d4e5d9c224ebc71e479982ae1e640df4e259faa25c2702d5c51901373638792628be7055c2f9494982ce25226b8d333288d311e3a58d8693fb05a44fe4c3f83ce4e025e4c6211ae12cce06580d5005904be025952d289a04bc19b4b1997922f541a08b1e88ab115c22a80ff2bc9090e0f781e7039508f68b8848c818b4f6c58c8418804f0314121823d1666009c60cd56918320f441eb8e34983342e41e98e4e966713d43a58381250235f2013ce75047a090c062828323760fc427c8f5d128e009c16d913309ea5c6a013c23d09f203141f88e75048646ec4a3828327021c640134947928e30fc8658327068a251a548cc59193a0d1c5aa487ba21a203c23e8df68fa33974125900887d709641268e0285770ce424a423d818a0aec11e83c30fa108f606282851a320aec2e2824307021ad411e832106460a8c1558a43083a2a4215dc285018a346415d80c5047a0aac151832306420fac99044fd849a37321f5d10d07d6290a11ec0c5047a0f0c27e87d1838a139227ec23d050a031468c82bba6420a14a7c8b751c62022c88691ad29c2166418f82a50c663e349d796711c2508f614280c51a32090c0458283047a1ad42b683810b8a13f43e882bb2b6a45042818c19038a144462685b71eba01c4b238971063e422c884815502ba0cdc43d802d1666475a60cc41d0d6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33aa558c39300a1061e5588beb17de061c5f44c15809e2f9a5ffc08b02b105460a88157037d2f9e2b88398979f08548a081ca96cb2d947644bbd8aea009a5b2cfa316ca43e22c8c59123350f3e72990fb079e43525b8c3cf1d7926961578ac1055e3c944528aaf16ee08344d24b6d8cae391439649ddae4e350a2a3d1130a8e15b47ea9179117627720dfcfa9037d2c667ae91f716312daeaf18f82925336fc4944515a0f23a6c28a8f649453095c12a8e388aa31c0c5144335815215442e9833496cb312487045478a8e14fc2db4b519a5a450a598c22b00de00b2597ce511f4a096487c444f8116113a40dc41f1035179e2b085e722aa4532596ce53275e384a594cdaf1c952c6e60c93bb09c92c0e35f851121992c0645d938a95ff09247f54af589ae3cea56fc66319a12b2e00d8e8a958f32e466c93af195d2b0e94a82a1134655924bac6b521ad04ee09d84db8156136c4ba4ac197c222946024ab5914a2ad45ea4a7f988a0f5c1e58dea94fb07f409a8a5a8dcf03dc94c46278c4e1b9a486c3091219261e18489870412299a335c1eb0cd528168bb82fd2d61261e184890d15c525461568161272125260ad92b4925338ec71984231b7511c601184711ef9052e9a3814a921b08446a941039ece32ca04ec09d020523ce39c911891cb2ffc2598c0691bf525454440afa7ae02ba467c90d2c8d13062608bde814b09fc7b980a51dad109e108842682a7054c0e1487b8a0e36747c045cb930e0fa200cc0190b961f162fc88f28bfb251403c829a8b9700642e582ad06da17f41ab83b28bfb00642e582ad004e15d41b682a306ae0a14045832306421f1437285ef1b0e16742d6891d07be1a9c24391bb0c06545c23c8f27148e2ff4a0d85fd0fb701e455c47c58032172c156832106460db41518357070232fc35c82410d3a46ec9908073232a291c5fe85fd8bfa2a5c4948ab88bfb08242fe8b830fb62f022fed2490966038c5bf45cb8032172c2fe863b02c212141f845fd8b9619ec3e285cb803203a425fc5ed0bea022c31e863b1b0d05561288fa280330064141808b0d0652142d985ad05d60b8c31d8d95195a056c0ae81550b9617c447288bb089213a436d82c527121d3410f82b113de12fcb3645cb81160064a4285b30b5a1a0c6ca8cad0d4e0bac0aa96290c760b8c30085cb0bf91a9e2f78cc08bfb0064a42863b0562022c2d985ad0d0636542fe82eb0506121c896868305d605746ca815513de485443d83e88bfb17247da93d68b375864af645999586166472782571bd9166612d82551f4503bead48ea304ae451200cc0ef003217f42f8808b0e9a112645d86c10b5a017209fc2a1027e27ba077c0ef011600642fe85f1117617e415885ff050619bc46c891d10be478c281838f07861664150859b03de1a9c19e8aab092a11247af45998b32236a077c08b003217f42f885f905620a1414186bf1b2a16b448e838f0c8610741e1808b086a140c89680ef07d2490c73d40ef85e61e4446f9534803303bc2b9808b15ea233c1ab874d2322079c4a485ef0df2006445d89bb2b0125262b996b52b3e171c4ef89610d3a32fc2b993d72b3e44a42428bcc91a318ec38648cf81de19ec07787c58ae6567c158835d2d6a171c4b093d7197e0a0c23d8485225a2f341f89717228e07d446740ef81de18f42fa85ed0c761e3e0458d08814f029c85840ef811603bc3a6878f0bde17ec38f478f81de1d3415182850bb21afc6ca96290b66271c77f93d70f8a57549ea95a91d46092489740ef811603bc2f785fb0e861c7a1ded10d07d103be8518cbf050a0a0c2ec808b0d7e58a42d9891d140a29f407793db129244cc28389ad0f1d03be04586bf123a58a4158828907862344555878f077a11e407748d18d7e167434f938911a225448c691472e722ff49308a4692a35b3c7d6895094fb1afc502808b214624742d996291b2a32fc158835d14fa4f6c4a4833d2266141c4c681ed0f1e1d2c6b3837094fb11f4243916314fa2aac0774a7d9b2a4544b6787bd03ea05c490a91292a7929ee6c483708ce719cc37c86ff177928a62f7870122f923465258ab90412301c5ef8bcf03ee23424f9c5af145107c62a489f2837b07c40de48d7a7e2235a52dc0a92239295639e925a81ff03fc993429f80ce0a7a13ec3571e6903e607c827c94a703448f4449f845e127a029c3c300a5294639e92e693131d0c7a749058ca626221bac375120928ae36c8fbe94531d2474e49fd896e348a4f9c54113e506f60f181bc93531d0c74745358c0a181c29a49698886115c16480fa929335949b54931875a3dc2486c1ed03ea3d0a479c38f004d03be808906f20ae41cc07790329197370412c8ec8908f004ca2b415982b2054c016478f85a61e3c16848258262209241fcf651bfe4182412d4cf1e6e0b3a3abc0d700a11a8e95389a28ceb08346af46298a861a8ca9b41c38466091c0e145a797f62f5c1a18bca8983084452044b987ce0fc4032921289533e9c7a290bc88eb3d7c7a29050889f359419e44499e8a41941268fd0877b3d947a290608443417c25340e981d213e407484f504410a6ead395a514b60d045154221804e08842ba839922ea03a4141874b0536567c3008cbf214642341de8324877f2acc5df8bd716f63d4c5fc43bd80220ba413d82b11a6a2eec97a4221804e) (ReplayFast.packedGroup 6 0xf7c2db496f81520f8cb1741c58c7607124b6c06328c5253600c8f68927f0c7cb6749278c723dc2491c17b07a625ba467c433012122ce3f4834a912749fc47b48898956221604589131f591f2e3a187cb22ad1f866ea8dc11ca634dc728461197ee18445fc4745821a23144c346e988e23a02353c28112d9129e04584a68c532fe45fb8bf10c23520c52245f38116230466945cb8e8a19022c5cac3220915362b8897e8a3f4c144a645159c2a383c3758e1682af22cc38c405182ae01420d2c53b0a6e51a2064c0c90349136e25b851e87eb0fd493b449b87e64a92237c85b03b249d222cc6470242342a208c39b13fd0ee618d836886cb05a425a935885bb05a425a92d084f31cdc2ef9658837f0c84b6841a58752594c491845a83431824493419981ca46843748774825704ac9a540c987521c7439594ea815f172c1f840a981520f8c2bf80af01520f8ca66904f076e023402382af2c4215bc88994dd23ce36549e481e0815f02bc05483e3299a413c1db808d008e00bc15796210ade155c28891e70236045420e892f0e9a0bac5558e9301924574400886327de3dbc9d88f5681933d8483493af206102be05482a5196902a608d80a9015e4e040cc81a1268e235406484d320e903260d088d5010602140d081990116046c06480af022a045c08289d5005a024c28a41a1833202bc8f381a1075e41d41b2883e8347252c22d41a18332046c9c080a90b3a01cc5fb8bbf05562f5c44482a516f5066605780c923ce045c268960a82ef1c6c24d40c98192479c045856d055e009c2f78b008193046c9c080a90ada0abc14180af23ce045408b96d707f245e49eb959f0b8e02140418027054a233c0f58a7b0192352c4b040c9995a3a340168cc50332069428340af82ee022c08b82a503d60aac2b680a923ce0abc05780c90d561ac40d0867d0b0e4f5c6b096dd19c5068635886ab0ada0c4c15783b91556194c1ad908d11264abc2c340c982360a940f58177055602a41578283062604546ca8cad2c5203241dc8aab026a1a7c1b88d6b03da0fe419e96e481930abc18981770ada3654b4c80a90236045417182eb0262068467993d70e8603220d0c31302ee0bac02382e3026232b4157856d1b2a046c9c0808b022e0a940f580a90506045453d88cf198a55242a381bf010616b40d086a70a0d02be08d81770116045c15281eb055602a42b682af05060c4c08a8fab24820b741ad89d50d3e0dc417588ed03da02bc414417782ee02a413c869f034509e615281eb0626104405481770d7a1d347d592410236022c656811513aa0dc40f6806106160b1449f82eb008e20a4046827912391046054817705560b76341924083470aac7d54177862602a48f3811b022a045c85781a30ade05dc0f586ab29be0b7422d92990b121864208841baa560c2c32985548823046c08a87330ade0abca9f86190d620c4c662802908910b7635886ab055e14cc16e841106ae2b5a208cd251b1d0b761ad89c71a4a35da0bbd0af06260d749b4914b08f62bd465981fd0a660a24088835d0ade1aac3588961223e0a7442f81770ca60c2a0d1c2a5022e479c85783130152046c6ca969915ea068c8f39381215e0b740e5972885bb0c4c0f8d62919a1068e054811723ce42bc1898d952d322bd4656811b022a1cd40648743022a046c18980a9022e479c8578d952d322bd4656873501921c6c4bc8047011a16cc2d693812c5207ac23e96bb05ba3314117849f0346104427685552b1627a20d1c4130a0e33bc2a4815b05a903266ca9629195a24bc4e38cc48153479c08b80c9087e022c2b685d90a0607c408d859d270202a435a86ab0d621c0c4ef82ab054a11ec341844903d65aec5b782af08122ff44e2873f0c5a220c442885d0fee14847e583668153046c9c091e7022e032421f856d0bb202a415781a32c0e444c4bf80271606144c17582a5268e052c1dc89a48347479c08b80c9087e02a420e83c30b5a3aaa064c4e903e202a465494310346106c22c85ad08de0322253c8c119a10326041808523ce046c08a848d1f1a3a3426d80c9198a250c0b082a50c5111be46c86ab0d62349220dc54d004a106a0d1c2af03451166045964700c202142d985ad1b4110362de826a881341d47fe82491f410b763de8ca283e30d5c0b081f106ae05841ad8cae81531034054835702c207c63418cac81530aac05441a3a9ba444c20d40ad807a510c97c40a9854a07ac0b0840d083a479c05680a91fae4fbc782836520c502b60458117054a07ac0b091e7008e0dc43de869f0f7e0b1416e9149123a3654b1485b3081207c42f885d6815302b404581610236045439a840d008e050465481170b3a0abc662938108b247d4041802d0be602a40d18b6f050e140434185d91bde0b8c1598abf0fc2488c5a48b470c222d0222cc161083a479c41f40ad8116045c0238ca923ce02b4143856d0be227dc2c594dd094e11bc48e40ad850634fc21f80ad08b132ce47e92eb094d103608d8115081a0d5c1ad93a5195f2aac6a54ca9822a116ca5985890c3232a4042808309a2442c73c802911b132ae7328e60995315fc08a845b055e373a109c21318c6082c57c42138426391a651d6bb198931d625a926698d316cc4704c458ada3302614c5f7004d2fa66cd909286030c0412041b3840602ec0d949ed93da)) (q (ReplayFast.packedGroup 6 0x3ec2645c5610cd248b444e4c898dd615842de96c710da321e89191bd0c8e4f8a625c2ff1ae9311e33d8ade91c7238c77180331bd931163058b7c9883022c28386630cf61dc46684c3b863e0dc25e5c0d1179d17fe14285ff0bde5c6c2a385ff1d420d5c65691a301d12f268ba82ea914f218c453493d879a24f25dec5652d352dc6870841f2172121487d8fa30aca121c23c8f29223643ba59ac17b02912c862b2911a96070484323942c93db048ca058dae85a75c7c8a382d2927b05ecb85428b8dd61992042c28b19cd009601280848267173c09949318ac624f21dcc20b0771162e080858a8e5f1cbc4f64471802a11c200fc01f126119ce1158672837b07bc0de43658bfe0d9217ec72b05f91e0e033878296030e0c6554987930e243628c890c94b704e452d4a518152023a2fac5f51779262e92287d3842229422b3c5670fa525a64c591f0845f08bc4b445e38ac6178a57fc35f191124c60088930958f022c73a40c5a2660312561c08b1ce106260458188898b1b1c2624a7f87e646c253dc1d724e110667e1854e814f1064053841293830804101820514211f2e53f8fa2822b1ad408a437fa4820dfc7d5436586ca00643b8c67b02290d9e2d6877086cb0d941b38a7b138217dc2fd85ef0e861f2c8ab85050b6e14440c68be51a2649923e5c67d17c90d962fb8365004d0d9e53d8c4f0a0a2d3410285f7191a17649428ac3050629ec62785f7191a1cfc2828b4d040a0d9c3f98867138217ec2f785d9256218b45d2859d0f96268a1b2cbe514f6313c2fb8c8d0e7e17ec2ec91750a0a1a1c5a682eb040a03a457483b90fe6219c1528ba50c1656f42ce8364958718246434a7b855a323415585d905462e9430591bb191a29b4645821124c5275634189e49323043c8ea892a931319fc2d986be91c700d401f8dd48e8b08449668744919f2bfc7c44837906e3e8c2ae8f82906f157c2b590b88ffb1ff439f873b19411ff6632873718cd1e4631d80268edf37045b88ec88e5356649d5805f00c23332391c233048e4fc4033806b19991c866e08e350842390a380c32904cd1bf63a486bc8def416c8178e191f9e41644c890528c93200c1e193788903091c24081171992092c68644819afa192414284890e521cbc14086f70ae232b414585b50b52233c24090148def1c8414284891b221cbc6b08d011a1a46dc35e804327520d5c0b08da3296e2b1a324c7210e660a1432044db81060062268c03d0ff9103e7548eac82670a640994401810656d21c8cf3d1f6d04561c88115081e08cc12386fd0e0225cc04582af0d5e0aac471802722560c9423c8400881f1c041c8856d011617bc2244391822a022c38086fd010617bc2fd83ef0f2253845e4910c822b1c042fd808b0bde112428284f705562dbc2fd87010dfa176404182af0626009c243836505060a1468c91411376045422789710c063d047ce8ac086cb17ec2f7808b0e02361a08ac08b022a238a041c4d10105045607a8df08107045404180a92c190d061158135060620dc016411ba0f2387c74d4115854a02a4a7083910d7d03e690f82572dbd020e155808b010502162aa885f01f1020e18980a9290a0c4c05491e32bd22aac4e380850106046c08a89d5005a0a9435f93bd0cde12141f394e10f7a441c37b43018e461c6c4b9830085fb1c6c17e810284eb1d341908c4a831b063413a834106c909d613a8ad2873b00643194275831a0e742078275011619249db867d0e860d941a084db18762b7c42785fb0bde006445d876f06ba091c11a8b928c930e7418f818d073a103c13a808b06ca0d0426d8c3b0c6617ec2f78ac28c6719f42538cfa89b706341b28341081e09d426d84f71881136e1b28741031a080426d88610fee0ee20c6c18d144e2a343248b5b02d2103c13a84f7194a12cc1ce867d055e580407a8d9113122d3453d8632931336443a1808b15be198c42785fb0bde26244b8805c8c93103c13a818d144e13dc6528743073a19f454682af2c0203d459f869d2cae23b42ce8313063e2cac0b38e990c922d34b2a8b58958722ec476418d873a103c13a8ac30bee0634045867d1b912b0e59f840f04ea2b0c18983152e6e4eda561cb3f2c022cd41ce840f04ea0414045867d158616945a6801915bd2b0e47b942116b21fcc43387f50fd60e7c588912d09d60fcc9b28b5c8e1b01fc105873f0b4a58141dc46338cfa022c5e888ed0d7e17bc34d8c44873b2f5c590834117950d965eb840f04ea022c33e839d194a0d9466992092c0217642fd85ef11763ef42ce863324c2297a319cf4922560d7480d8246873b103c27b827486cb103c13a86d518c2142c3928b3f185e06441a882070c66313c3868c5f09622b6c0b4851d10aa21243b1936501ba0fcc1b2960113fe0e6c1ce845d18b929ee1898e9886cb103c13a8633189e1c3462f84b1167e081c0458bd70a3a21643c68adb055e22f452f837f1f560d92386c40f04ea18cc62787230e862f5c33e808b2cae2b6c45e938b096e5804189831f00fe1cf4a8093b68c67103c13a808b0cc5103e207957f167d103e1a3947883d318ec157808b0bda1c342fa8c47090a1d3c2fb913903d2078c27c91bb0c6613843418615081e023c1928283066e306417c8f5d1fc527de152929e866717a424e82f923e20ccc14e897093d3171c4b049a58b1a) (q (ReplayFast.packedGroup 6 0x344045804f055603cc555404f8556013a079c8c90239013e664869f054a141466380d10626140c9208215055e2f3c08e95b5228203c40798783061a27ec24f8cbf009e03e2664c0d101163d32663c31301a256d41b84cc595e20c6c62d4cc3928a2bfc7334cc1862605549cf859890770a0488081ca8f171c943b491288f0b083cb1b47098cc25a2237ec7430cc618f22e0c5110d321bf2251c5b5056e1702000c0010f090b76105816905ba12d43c5878d10761fc438484a2919f0554b06440f9d5a103c467415582aa092412b8ffe82ab055479f40f981f2582a625d03d049a3f12075c0eb18950d9e0758366995f03ac657434181d60d02394c0eb0e51279e07589e6866703ac199415181d605425f4c0eb17d1151e075854696db03ac5b6497581d625d2052c0eb014901b6075806c997703ac7b1479981d61e6253bc0eb14ed0e060758380876703ac1d94c1f81d639aa5d3c0eb1a0929f60758ccc94b703ac71346f381d61bca502c0eb245d27a60758e8c826b03ac09a45cd81d617324f0c0eb1f5d214e075885293bf03ac69249db81d649324ecc0eb2435274e0758d668cab03ac32a49cb81d633124dfc0eb1b3526ee0758d3a936b03ac6ba449d81d61272000c0eb000126c607589e08d0303ac34048ff81d623fa474c0eb11d124ce0758932930303ac4ef497981d627624b9c0eb13a5193e075864e92e303ac4e545c581d617124b0c0eb137d23ee07589ba916303ac4da465781d6195a448c0eb136104de0758136905303ac414481f81d625e23e6c0eb12e11cd607587cc8e5b03ac4b0472181d61cd231ec0eb0e5907f607581fc8c6f006414344bf9302490c041960688a70194a31422d81d608b460f4419856619840a082e886b7081c9ab919f2e050cbea7095e52d310bf667e956685f737bc1a28abe85a7306440f84e4844313e431d82af00320ab404782930442306420c422181d60a14169824305260abc00c808f0c7a18dc31d85f9011637c445893210f3a25cc22d853305f6194411042fba28a3a8c12c872085a70a4c15782ad003218ec14185f702b60abc0478c1926422a3c2a9897b1e321662149c485097d088631d93211bda38d43ce948f1bfd06d603c8ada81ff24ecad140fb8dd62af2042c48701d604c416c82fd1976021409982830d6a564c35b89e908a60a0407d80ff036a078c0f2836b07860ac419288fb250226342728b1b089a4cdc21f850681f704c416c82fd1976021409986b713d2114c11682930a2203ec11081e501fd088607585cf05a6088453e42d381d60b640f1836b05623bc447d884704fd0a4e075841d05061ad4042959302620b6417e8cbb02661adc4f4828122c6442419782fb04ea0ac447d835b1e4506d607582830d6a0214ac9813105b20bf465d81330b9e180c35b89e908a60504130822d062603fc0ff81e303ca0dac78c82b111f64a04423956d1de224747ae8be509d211f41699531138a25f448a88910e761fd43cb81b517a6075c1498ba681ff04c416c82fd1976021409986b713d2114c07f844d08a20fa411085112211021607586b705b225c473586d70109088617d82f929b25612042c0eb05b204c417e80851cd628145b640ff81d60b6435b89e908a60a0409882fd197608b42e7813323720ac419091712212296c28880ff01f608844ed4cbb81d618e470d49e981d609bc14c8e6a88a703ac0548161242623541b58a5b12f103ee22980fb009e0fa24e0c20d04022d7a4d2c0eb0bea03a4acf8d16933300649e648dfa5423e3a3f3cbd717f22fc49108a448bcf109437585e68eb300fc3f3451f81d61c0c2b7851e8e67185c9b48d448d6715c44d24587853a4a7a28fd71b2b3e27a2240c6832b810d761bb831b06ee082c157955d06be571c3fa885d2c220d721bbcabd068e2a0a1aed1cd1f950d6e30b8621056202a430b8621092a0ac41ad828127b65844283435b81d6188430b82b10e3a1cac2c387250a7a1254045914106760d74857859106b50d762b888991de2194c6ca435b89ca0fa47ae43598d660a1a123c4950ded03ae12380eb2779091e9ff80eb9a1a03ac123435786ee02643ac40eba3ce03aa123ccc1199108de4e095a111bd07e62b1851f22b503ae0758d971b0a33240758cc32779071615780690b6a023a075cd0d01d608dc67140eb81d61ad40758cc11ac207140348cdf0f5e200c9f7889d1332107466b8cc70b925c6a0e2c23706b20d6c1ae8357090218ec1439411215e10fc7d58d4a81d708dc6b0824706b21ccc0fc835b06ba0d5c0e28cbb0152120431d8287282242bc21f91291bfe406c1e194c91dc2341c1718bf1148a2efc0758b7a997732ec0e2ccc11ac2330c0e28d9099870d5c0b041c599b25a443d78f4527de200c1e183c5084a330c0e28db09983092c123448186ba0d5c05482b0846f02c4240823693f74fdc4fd4c378b1e30da65cc063287a020c9094cb582963e12659c0fb08ad32be0b0836b13c11946328807d00fe28525a8c42316a132b623c90949037158c40d480d9b5e20344b54cab884a258a5b3c4cf1a852c0e4378962806705ec0198b0296a316ec04c9167260a5b2a04dc32901361032091c12316a12cde5b38343166d32a61c78950994b38ac72c86eb1cad258e375856112c5179e645852f0bcd021e0418086994759bc5124ca1878a) (ReplayFast.packedGroup 6 0x11b424b8b5d16222adc31086fd16c50b761548313037e0dec8bf8b3e857f14dc29c8c6885530b7459f8a8d043a2d840df82a916560c5c15f87f510ba14644e091cc85bb0aa45958a8d043a2d841558a270546120a154c2a905ba0dee23381bf0a322a344e0821d16c21cf49bd92e708690b7659f82a9151a3ccc0df42a9837e146454689c1043a2d8425984b716b62d349a39147266e57ecb9b839b08be2d745ac8b630d8e182497495972e12215210ec2ad043a2d341548b3f055e289c0df82a7162201f41bd421d843a12f45ac42a9843a2d6415782a909762d32154c1bf096e2a3210ec2af144e03940df8b3f0e82226c54641bf96be2a341dc82af144e08745a6807b09ee2d8c16e8b5901ca06fc3078b3e837f0b745ac82af144e08745a68a8d00f608248d087791026127c2ce8c7516b61dd48d282a9162206fc251449f855e289c10e8b4d05ba2d64546807b041246843ba91a501ca13dc5b1849f167e0aa4b768b110947598c595449f951a1cec9bb8313093d0b7610e8b4d151a1d2c2928617237607940f38b3f2d3a116c1cd82dd03d246fa16ec91f0b5e0c6c16e8b5b0d3a277c5d3421d8a4a087459f85b5151a0abc51382090e96247c18d84bd16b20a9c58884a316c61cec1b487ed234a598c595926b24d20584242939089470abc00c84a2897b0abc25dc0190c190ee65af8a8d16c246ec59f873f06360ee43fa877d0fd658445138079097613dc2708b6316ba1b1c03c889b0ff2075c5888165099512ee5138b610e7e21f45ac449f862e49ac5954483892e2c42233c2ab144d119603c9500886b0a8c58843ff8b3a0fba1d1c71d0e56260a1d0d55312550e3600d85d0871716f438043058f3a4c8214ac0351ba107e62b788fb0b6d077e1828597048a076e00e897883a744549bd41818512044442f4005800a189a094c00523dd048e002878081ef00143cf40bd800a1d8a044c0050f350206002871680cb00143d2402f8ade193c2aa40059b2604a40178041000a0f4c286850902f612ec42188010716158c0328081050a347a002c065000a32c2032c005199600bc09483d302f6074a002c00500ca145c0404005800a35e2017ccf501ee00bc044848319e9022667a81db07a6343c9bc87fb1062201c01781230ade02240c0808100960014287850b0a1a022c6c68d791a9a119c23280bd0b1a0b7c006852f0c8634f40de83ff0aaa50e4b348d808247048c6cc41db82463664665812303be00146bc83e303b5077e66580a91b31076e665800526a601946bc408982460204025800503b60f0c1e98d991af2332c03280a90111076e68781d38a1a1424a13937882474f9c687400b8df21cb2002c0051b1a11ec01740058252143c285850d1b260f14091846708ca001400541238a1e14344198835101220041d083a30a4e5022005c00b0a5633541d14081805e02042448cf4810300bc040847b1b1902066728129007a00bcb3b8835100222746cf85730e06048c2108d812e3a18ec6cc80811b2504a66b18485005d03de07b802e81f315645dc40f78916358a05ec64d0252483a040c3d1010100be0178d9f1b4a02f46b180f701f2363207bc0bd08f2358a05ecda5005e367c2b080bd19ca343c02180f722ba20143d8823081ef077c6c6841d08fa33d47a2887707861ebc40180f703a6076c3948cca83a7074c66583d31b2503de20f8d812796150420e84cf2352098c07b96491b2629f4a5b81d31995077e0218bbd2d01076e2b081ab039233d44918d9283a7107420f8d8103a3045c46b412393e2343a05ecda5005e367c68781231ac600f42b0842522ba20143d880bd1b1a21dc23e8cf4824702f423c8d8c817b02f46b180f9890e33d45908d0e817b00f4212838c805f0a146728d571b4a03e414281f9003200bc6878283017a364cb4887af10061e9c403850b1a5e358c67a968f296e07446c08ccb1b1a1724a6494b4817b5a443d38831017a5a04b4140bd82825a443d788450f4e20c4141850d0a125a0409180bd0979048e23e8d68817b5a443d387ad10c61ebc4019123007615a40e981db03be52dc9d686650a5e34bc04b90d902460d140c192d50179048e891871503a6077c04b826921b20d1405e810f0eea46941248294805f142c2ba93d3073245d423c802f086a127c6588ced1a3634540bd8122893f15a424f8f072236356224fd6910f4e1ebc41887872d0233e46d48ccf03622cd221accdd0a5a33a21bfc5691ae507e620e8ce51a1e5a443d388072cf210d46c040f9850a369424f82af004e369414281f90d9e0dfc07c8d0e8d9f107414181050786020c6728d2f1a1e332c04b8569208a127c6b141f99b4a0a140fc849f850604146728d2f1a1e355c04b85690e4e121c67a41f9855e009c0fc437f94a20dfc68741f99a1e0abc0fc854706ff353412b8d9883f3020c07ccd4d04aa332a079c03d0ac633c2027c2ab009e020ca6e9607022e02a40458215062603cc28180f91d4207e407785c920ce20a4a6341f98106045c05482af06260dfc34f8cbf22220a9402392a31f5a0dc207cc0f9009e02a40aa40f98a06013c04181170152085408281ab062632e4a1d804901f25764919831301f2127c12b95030b4a3e947398f832d2e07e47a8449f96ca127c14b9410893f20dc76490270d9e3e8a079c04f01520a94660404f842a)))) (q (q (ReplayFast.packedGroup 6 0x2be202ec5750c1e0f7c23c96bb090e183434180712c520e8c1c981df057218cc2d685b50ae201744e3819709760aac17282130ffa3eac15990751d860da43f887f50fb221742908c9f268a30920cbc1a31ee227d40f381970a0d12ee243859d0b8e2bec57c8af3290628520efc5750c1a183c2d685b50ae258443a591bb2702121c04581e303ce12141d1938900ba4cc415882e50976077c150460fa90a183226fc54113be137a306c485090e2acc35f85c7a7aa0bf22bac5750ae2171c3418bc88b8f15d49ea8c1505fa2aca2bac4850d7d0ae614982b8877f012404342b98aea0ae400c93d3077e45e430085c70c1a26942cc460d877e32fc15c801922f215d41cc801127a60a8c2e2d19926410efe2ba82b90032022c2ff85ef077e1d1c3818d86877f17bc15c80190bfe15d49e9808b264219cc074915685730a1404582830aea0aac15282b927a645d48a094c7077e47b42ff8365031a340ca708fe2877f15d41cc801127a645e465f844f233206347f142b987860d942ba82b90106450465f8a2b0c02171c22790a32b3e56d42ec809f0c1a171439683bf0d3e0c3c4b484810a0d0efe5a983be8c1b0fbca7093208ad315a42b290fc835b177c0d645f386ba2f8207fc11701fd174e13088cc8b9f173c2e987cc8bd719bc11645d1935a3eaa2e4c26f050d165e382972884ef09dc19c44dd89ba010c01d8eae8b130ebca4244dd89ba3e0a21ac08b196500c621a8b751bd200c47374587aa12186430e88d88a5b399473780391db90f8610783e081574e3c05581fc8a5718f48f186f30d79136e9ad826f1775116e34f88b6882719bc44c872c87cb104c5658414824304849da43e18e76228c4eb408da9c2164c22d4007890a0f8465c808d000e57da1f0c08d000e0f84a3995f687c30f8426d82871e0e023400380491eee427484d86932bee2c8481a8063212a0be485f43e1811a001c295408d811a0f8404183e50092022c29681e703de26c2296c457242e116a046c049011a022c8f38eb1242e27e2046c0490119136e02484db214e14b4046cc2b011914b600384db009250ecafb452ba1323ddc12b90568887100c2214087810e023217ed56705fa37f224fc6f9093d149e021852c8a4b0a8c13f86368a1f18b48ea8eb6867f0dc455543078d460a5c75342fb8a5e1d72170c2fb19850b0e61d8171058604b640e95b4805f00bc096806b0bd2163c122830305c2479c471830685c317a4017858f00d60914096830305ca4a7c1518d5d03ca07b4115850f078616cc1709737067e1efc90585248a1f3c04528850f060f41ec6b68f6485c3004c09685e9005e163c035824506060b9494f82a5054e25340b68175054635740f6822b078616ccb9b833f0a4a2ccc28192391d2a20fa017c48500d659b403585870d6200bc115816d025a01ac5998fac805f15bc115858f060e18f43e4802f03da0c0c41c812d00d617a494f82a3054e25fc1e182e10a4b125423a412d8b1e01ac94f8d5d025a07d40f2822b054a0a9c4a68525050e012c5998683126514960358d5d0b1e4a7c15282a7129a08ac0f281f50bd204b41228303050e012c59982e31265143e020803f29a5143656d8afd125a2bda285cadb15fa243c57b44b1a3ae23ea21dcaab048d10a658284b116110cce0be8148826b045c34040f59f4e3b8c7d28f7710323e7a04fc74b25020062038c9c3009a0a0404f80f507ca0f7c2b880c7054a121c045811302320abc17482eb066604d4016956300e207b42d686b714ee155497a82d6845f1abca8c409f938616d404f89990be6270a04fc487013e0c8c175409f813e270c1c7815b00320a0406589c30b5a10ec07a83e50ae20ac417588e305121abc35b8853045e158417786650cce1bac3228cac85df221c44791230f62457c7cd88811ea108be7d290e3205251bc795409f93860e3c117808b009a15c417780db013e16b45158506845f01344e1838f09f2036c04f80a127e24e8417784f7003246ec04583e50ae21d2c24382e9087608bc48e92f505ae360ca8e422f85d2190c36d82c52cda3d04471829b128a4eb403c8dec81eb03d42b889c307be08bc07a89c307be4da4214974b095d10a62b8804d13860f7c07a8429011610cc17780a302b60ba416488990ed21f32214c08b26d2249c257422f809a0bac171822f0866028c4a44361a6d23d2a07ac9c307be4da41f285712aea5a64219872b0b12098c9b8871d0e561af4191831f2942022c189871d250203d421987250e560fcc15780b10706226423984ed0cbe2dbc778836108523d044118b3b1672216c8e6436196de1ff40df818d2a623b0c1b093e52ae21fb40eb8c0f18861cc45c9443b850a43f479682e905d6270c7d3856523ce394c1e183df21aa43dc02c817b04961d9480181050876163c3918d348a13296c12244cf8e923bda265cabb0bbe2af225ec211132112ee13982b089470a74afa449f8dfe18f2241c235112e1c4c17b446d8c8e010c8e044678d56277c0174435807a00dc0218db487730a94177437b81b252ba16ec08b05521aec2f581768553022c31d8dc8833305a4104807b0331087603983ee837f06fc154821d062622941558b3e843b06fc10e8b61144e2a3403c82dd2ea62d6216eca8d00f206fc10e8b6105ba12cc5ad869d096e2d3428c89c1123e57eca978b2b08be) (ReplayFast.packedGroup 6 0x1af20e5c0a9011e0f0c027804727aa47ac0e58a0302fa37fc77141cb8152126c047419da7aa011c52880450aea06740e580450152022c48e85cf0c6d072e35a84a7238506760b0836b07c602a42ce81cb0486067422b965b0c5115d6054801889370f0c8f390b2889f02c424d43818c36365430f88d886cf17bc7a3433f8d3a1ba211dc011003608ec45b42e185462eb2168c6090e7a4d42165d4e10e650b0e2a482cb04fd085604f801882530644364812882b3338466d41518b3204764bf95d4822b2d4c168409f8106027c1f78083054a5384990809f813e045404f82af0f8a0e0204fc09f054a020c34f80f1a3e2575204fc2a5013e1074069843902a2020cada82ab078619ac19f883e813f0abc3b8856d054a0544041808b0506180404f82c3042a03445e795b5228204744b080f102b10b0e0418c4127b625a4aea415182a217bc045836682a3022c041815109a610e42f883e90b1a19c20a8c08b055e15b4155808307860a0c1758487054a0fa4335858d05860a14ada914102a2113c5a990a3083a20fc04182e11bf1159e46f90b08a5b5d9475b45258d3a1a0c3a683230d79139e34e952e84b7096c12982f6893316f424c444d9f4e37b47d08fa51ce63d443e794b9044e025c3e08803296e3e0c1ef8479090e3e447cf8e831dc5100e7d28dff217510063e88ec4835b080c05d81ac870b427c49d804900c600b21bcd29d0d0a46c2112c73914f64d8210cc69f0d060c7c9c4412fa18a0d1c98a4031871e2634018808301a646e4200808b04320fc41f48489025e4a94201844d044a0c942d9891d0d6e195cb4a8dac844b020c4fb95d4825f020c1f884e70f223652018d243071e0fa41d483f10b3a10741e184f508fa14042448379003246dc018804b20ba51345d88dc32bb657541128281070a32a40978f410ff637fc5fe8a47164616142964031a54a100c2448567071e490c018850108fa0fc404588470b66247445d86430cbe353c29284951eee4eb484e4567a4860e3c1f492a5089a100c1f483f10116247432d87cd0dea57522aacef1158d15163a48285159e35422a1d6b3010a209229fc6eb069914b629a941a880b101421f450d81162404b46420b8636082a285c6df0ecd0afe29f82be833312d40cc44d38c76147a075c1ed01d5133e18d870c8977022c6234471960214b213bc6df04ed11262da8a50871b00441c6429580860a52099c639026500a60148470803f007400f41bd809606f2223c9d90aa910c62a1887a882701042b343678b660d9a105c20b08610e8e1088ab682a30544a63436f87862c6a1b2c98908910b9677182571e510ade8b69284842759c470541e18e7253b2027c2b715f2078402782e515b62bf496081be83bf121433f841307e1013e0f08afd05ca2b6c1b7836506862b4c1378aa1056e084c57c81df15f622948e687d3009e28521b7c2e515b60adc96d8af886d3207c043436586ca0b9456d82b715f2013c452436583c22bf41728adb056e2be41b2834315662b4c452819b066e0b047d54365856e28541728adb247e2be2172c2ab056e2be40f08afd03be2bec50a8ab305462a843e993572cb606fa164c26112690ade8dd81e115fa13e40df8adb253a1fbc43287ed234a0d1cb088a1505920c4c0ef8afb0e6e174433083e10de22bdc36482b715a50b2627c81bf2c2228548dd84e103c22bf456d929d0fde21943fa8797068e077c57d873715ee142c28686c7032a2f4c8c080b71a8d0016330873700090ade0ef8afb27b652b416440058b3a0adc00242b98626174215bc68b0d71097627c81be83c32acc12e8ae9056e19f415c8cd32b2613ac36b8af715a60b94189831f03c214140c641e195b6077c57d94170fea1fb43f987eb0fbe219c9b292a913920fcc1308af303c23c72172cbd1057319f43a188f10bf617bc15c871e859309848e98aa085730ae461442b783be2bec15b85a504ba2ba215bc2b70626077c57d825d06420aac3288ac5142a0a8c55080e30f650ade33d875106de06fc57c820703be2bec39e874723e6285412e892f15d21944269964313c64dcc550965d15e5097633d83c306ca23c456f41df855a23c40ef8d7f0e92077c12e82af00321902159c69d2d161d2433182b70cf21f7431e41df84ba077c1598af915b60174163c31311490ace159825d11e20b1c15c81de858f1d3c32086130c2a349a159c25d11e2027c267425d85660b1c12e83132a66490212ec5b5055e19440478e1d04ba0c7c559425d856616d427c82c7037e16a42d7859d15b62b1431c82af0ca21d3c50a820f11e21cd431e8afd0db2223494e825d15410b1e15785b50ca2023c34f86af1f563872159cadb15f218e415985b515d21a7434f86af0b2a3eac83a42b38b5216bc47887350a8a2bf497d8ad284bb1fd43be87f10f6a0abc50a8ae90ca2111c12e8af304661a8a0efc2a715d20abc0478e3111e253843a481df1df219048df88e90c2623844b841df855e023c31d9320832f01e443e405d811615d430783df08f25aec243860d0d0658a41d193d50726077c2da805d0e361d340cb891d0cbe0b2416282c71ee23eac25d8bcb05660634172419780ba1d342ba860f07be11e4243860d0d0601c41d193d50726077c15c86330b6a065c25d914117964cc40c682b30b8e4b6c56d42e5a0ea48d476142b38b8e)) (q (ReplayFast.packedGroup 6 0x41d4082841d01a604b499c83cd091611fc8368e9720a611a4780412dac2241d4096847b2d7504b63308019138a04b45298f5d0a6104b60a08186823b022c05782b101da15bc2d68d4f033e1cb408e86832af1047619c833b050204cc0f181ca81db02bc35586b10d6a15bca9580ed0b5a54dc329822d123a26044ef8683023a0ac4b088a75025a353c9b593db050e034c620412d93c225a40b6830e823b1aac35a86b1023a231c187411d8d561ac435a89692322078c99840ed8d561ad42b7897f061e05b40b881e514a21ac4a9580af232204b415840af8d561ad42b780ed023a02bc4bf87bd061e07d4150826f05dd02be242856f0d6a03b4057811d83020a7465e40af81da04fc35a86ab04760a2408885ad023a054c341872d0d6a10e428b9627015d054e0809128827f03b435586b5042a04fc185829d11fe0a1a09fc2150ca608b4143411d8512044435586b10d6a15bc23389df053a106a076c28902221ad408e80ed1a9e0e0439640ed823a16b42b780ed2c424da409f86ab0d621ad4099852a827f1ad4152909f051204441b8863681db15bc3558289022204742d68263054a1ac4151813f053a23fcb3689390e5a193c00e86d905ae11dcb36910d0d6a0f0c3418aab20ea38740a98f0102f62ab482c905301da40ba0a9c98d02a618da09fc11d0d6a0a8c2b786ab051204442d682630d621a0c2f588d907022aac9e389a31016277c83a8e1d03ea0c341798451027e234c123413f842a0a8c780813f02f60e4c3ab804f155a4152228c47f07d10c36355847b09550bbe3418904823b1ad4528856f023909f674d81b120ad098e33681810e6908ae2b28f0e83d30ab40b041a581ca1d12037c263235101b66f291a91e45005600a850100d9005600a806f03d1005629d84510a0a069400a82d4834b14ec2b681770a7208ac61b82a7123a07c2037c297054a0a9c14481a50ada0a1c2b885390aae1414372806f0a0204d43ca88e304fa028c9e4427d85de12a433486470b0a3d1481c40158a0200520f4c53b08a215b4ac9817704fa163c282929f23e2007403582d5061a07a465d86d523c907a62b6817723e214ec228929f003a0b54035830d062614e400d827f050e564c13e806f023207a415884fb0b62153a13ec58f0a0a0a8c13e929f23e232ec00e806b06d64cea036c46f05c601b4151831d23e101b623782e30bd20ba4282856d08a214e425181e9052e0a1c025806d09ee08820f4c1e900361c8c98144a38b1e0a94a50446f88a2529c2b681770a76141400a88ed05a900562b680150046007494f8d5d054a036c14344518a7215b42c786d7135101be1e182a90a9a0f0c52883c30552139494a910d00de242c0ba91132e2e4f2c4f542a98c720aa404588bd0e5910e66a791e2885348ac8d044098422133423789fc876702ec09743678e0e1c3c31841e985624a7caf285ca81d3005c10a8150811b2714377801992fa10a44af8c52802f00643a58017011a13d41d991bb01d1023600c836703d1009e6958b6d1b5900660468017004e006424280e880330064046802708120db4151848506021ae200cc439002e00642bf443988124c8220acf9b04b24382149d5df21e508861b5821e811b17e42fb8017003210241418221011e141c9ed8293151e0ab404644098c76005c00c80270872151a1b3c019002f0abc00b8439004d014e7a095db122a014c4e2834712f9005e04f82af004e005c2ff9178802f027c2fa82af004e0e6400b8367055e027c2fa8027055605841cc82a5002232fc2e2425d86261d443a6919103fe097439b830507f2491497382a3152e0c645b943f9947e0c64505430595720c645e0425d95760c645e141f183e2002e3a1825d1ed23f5434d800b0d7909760458550842f09bc4d1413983de078c390813905d1072e04191b883471d3c2da850d0c820c7c6b7408d928e0c141e34067847e019c046419d8e9a1c7a09ac19d008a04d48dd80a9213e24ec04382b101fa036c0308a7c833b02a449d819d14a20f8c09a91bb01520ac49b4821700c6128c04381a3082e105436e874b13a5068e0d193d5215e072a10bc1a3026a4f541fc90af042e09721fcca5107c604d48dd80a905624da434b9135187e0a8210bc1ab033a04d48dd80a90562068c9ea90af042e415c8dd8c0b2701085e2e4818c833b329c09ac19d07f203fc10b81c102690fe6054819d05620a04045909f02c20dc61c08a20833b02a40d18243213e0672121c0a907c6023a0d1c0a900324f540138242833b02a404793d5033a42bc054808b06e2152434c948b12761da4a5a84172d4e4da40f582b103461d3431e845113960dac1b24371a7aa067485785b30b5a481c14341a38b660c8434f827506160dc43298f1e833b06740d1896f0d6a1a0c1fc41a3833a021c02f80610152023c1e18575197224ec027851f097a25bc04593d500e6167400c964706e2068c20486a90b2a0c64830906b20f6415c83c86eb0b52252474d45a9807a25dc6504595984e309422b8c228aeb12f41d782eb0979147e1d784bd833a25bc05480730b3a12f45f8936917ee2fe45228b7b0937182c24d44bd8152167430843f997ee0fe45fc449b81c612f222bc0e50c1212f21fcc73d00e6013c043806100c6591c1b88bf3177e0c64baf419d833a072a121d11307f23da428f87430d36) (q (ReplayFast.packedGroup 6 0x3c1209fc327027e067c0de81cb03ca42d4175918c83cb3e0c85e8f1106fe21da0e5c2c91d5e012c0de90611f0609541248e351fd207160318086837b04fc1648eaf037a04c416c809c837b3c440cf90bd027e0c9c0de90b5231a0c7c9ec41bd9f0621dc3d688631b5e420a0cfc13f064e0104329815f20c20b6ca2f955a830f01040bcc2572171057e02090b904ae3e0a09fd0390652420a096c2591f05029604b875f297100c615180310137010413a4031a3e2026c0188a512ba900c604d85130b6a0a8c10a80a512861d348c881e3158e010401882e90b660df43a880f101161674b148d95033a04b42eb8a950b2d04b6a0882810259029602080a5027e09d49ec413f808200c4078848c814b026c02085b30b5a1d348c881e3006203c40458d4f067a3fdc246409b8556005c052809b050d04b621f90af1f29026e00b832301360a8c02085b5094e0c842ce80b1237604b426c813f00f20824085877b10b64ba46028bc1092e2e0a09fca4b149a28b41069278825b2aec55c8a97286a282a052c28101e2010404d85b50116173c48e8031054604b400b84a70b661abc2ce8e69014904b600b91b6814b0c8c190801706260dac41d864307861d34045848d137e0994205847308be196430180a523760cec218818f083a10fc2c883e900e61364096825f0f721fac9288c011806506c524412d9e8a4eb42038f2d2112259475c409b86460c84018804101e208f415583230062010407882ad025a12348898a51002e084c8db82872796026c09f81591bce37cc6f189371bc1056614a915e827f38f466f8df481371e9c3d6912310c604fc72f8e2f209a383404d8e48827f4ec428a8664825b0aac5288323002e00c402080f1050236cc109813f025a10744ee8928827f379c6f98df51bd236d42f38dca825b4fbc72e411ba3be2a1a04ec1c92a5900c602080310646144c3a6919103c60b8c0988d9504ea25e4998808b0cae247415191f1011e5752018c03106fa2634151929f0556490caea4031855603c400b8321023646ec1b582ad054600c4143809d0a0643ac8578a45177e2fe45bd8497009d027600b82ab023603c48dd836b054600c414385cf0d5e1d34423827f2d6234cc283884704fe490c7ee847d013a084c71a8e531bda149c725409d811616cc56390e7066900c61898141009606f40e487952a5a24cc657898d0a0205bc04e836f0062061a08dc1310a8654b400b8085050d03c615682a301e20c848f891bb08f20c8c35a801723ce0aac35996bb02360f0c1c784a7025a576c7108a4700f204ce265804e825b3d046fd8e4b1ca2394c726880d1c7d04763f08e4a823711e407883230d6a005c24391e7055615c44db8213023503c68f38041054609d4078411b9ca238a47298dd51b8234dc72540ed9fbe3a1c8008eed1ff634dc80140cd8bbe05e2057c5df24c1029e10a9178811b09c44f7405b819a1012020c0410d6a0712020c6b50b3a02bc076808d05561d44020805b014e3afc50c8b07154a182c18288970cfa469458488790e6e462202dc05b014f010404682ab01da04cc341831904ba2f1202dc6b1011a1ad48c881e703c607fc057837d055615bc2ce805b011e04d4045866f0cf60d942b39331014d016e02d86831575016e04682ab00b61a0c505405b8b3a02bc02d849b0d062a5a02dc0af01da47c402d86b50f6d016e35a808b0d62016c1b280af01da023435a804100b6046c358919103ce022c2b785b70a221634858411b811647c4358856f13b2111c48e858d049e1a0c7f883cd0e15016e358808d0d6a46440f381e303fe02bc1be82ab0d5616744ef933100b64e2c053c0a7120e046a02dc6192251010634186b5011a0aac0208a5104263872020c6b5008212247804041815e03b48f886b5011a0aac045837d0ea21ac48c881e3042a19ec1b286ab13be4cc41e180410cde41d40f381e50ade167423d84df0956141c2b38bfd148e506ca418c4480834f1c35a8b231f9e40bc0a086b520ea15bc242847b20a2415482c804100b626140ac962120a5046e33a80a71206286c5498b0b25722b52053c15f2851023605782b101da1aac35886b50ade029c08d9611023a31342db81f90a221634362812d0bb2127c6e384f116de19843419371155612540469074825b15bc05780ed0562029c08d811d0b6e163435880a923e21ad40968133096213c4341847f120a10ea099c6ab0d6a4e2a096c6b1014e046c05782b101a615bc08e85b703f210fc26a86fb09610476069808b01521ac42d68215071e10fc1f4859108cd046e24280af0562047408d808b0d6216b439284671182029c07691f115ae085405486b51c3a1a0c166813e823b1aac35a938b0d6a02bc15880a9023a387483a80a701da47c4341812d09163c040bd8aad026504b605780ed23e20ac4053811b023a1a0c35a80a91c3a0854096813f8b4e04cea948fce825b1cb405486b507d21644166411d81da2b5a08dc0ed15ae1ac40fc80ed015e0ac4053856f0b6e046c8f886830152163435a8e1d02661b54482855308f61bda08dc6ab0d621ad49c584b0814f022c05782b1015203b435586b10d6a15bc08e8c4d0b6e07e4889851122ee163436286d70d062aac70e812d09a604cc08d808b014e0b345f2411b89a61ad42b794af00ba029c08d41338d6a41d41e6906a825b) (ReplayFast.packedGroup 6 0x238c8af87af0f0e1e9c89180a1208e412c80688a90b7a003413440a18ad2238c8af87a722464ebc815909d071643f2029c5691de63cac79685bd1df60534783404985f2076c69a40338b3201040484027a04e096470440119baa3b8c1258eec800f022c001800700660124008802726423d0407883df0502010400b85cf0d6e16d4253891d05622f3c8a0855506c229dc24a4027ad2e004401380f107dd009e00880490502009c0299141274d014e8f882f91aba006c2e78ac704fd009eb4b83ef0023012400b808b004e4c84547969700a614dc29c85770f06466412082811bee004400d801d05f20c8413f80a10562005c6a840a1820a294c8a08edf165e2c6419d91f70f961dbc392835d18923dc450040538092009c9909697151e005c0298281014200448cc95e528aa08fc2a0827f090a0ba4190968d0562041452996992282436c58c91f716ca16942f940a1850212141cc842f0732140c02480170a02014c013932106025a5c547808b0526546423c84f5023a105407680a106da1ae2050c0a12c2903b61e783d70ede53bc5a88f2881430c4c45289c480a7012401393212d2e2a3c189801300360e64a2a823f0a02140c9a382ff0526121427a89e705d20dac55a8fca804f012400b808b008203ec7108f41004e028423c80ed023a092c0aa8fa6804f022c02480fb0ae2313402085cf0d6e00c435787cd00a609fc36b804d066245dc77e82e905620c94ada802680a701242b883990a02022c07d85cf006213d413f8efd0a061acc117805281f715c46268d5d0602153400d88b10b9e27cc97b404991c6022caea85991aba0104074801b003a0bac048812d23e20bb42b8858f05fa012461b813f02ee03ea024c2c3191e0b52019c00700060124019817980821662019d5d50b325384074812d0066057eb889056825b398c83c40e98ae218ec074403381220bac4718561006638246f685bd10d205343d68e1310c632d4594403381221bac2b082eb11c604b40aa8cb500663e820aacee31f3e27b47d0412d8ac2457c12a87ad2022218c2de814d1b5e40cc65a907281233e9c729825520f50126003808b0006005c0248041012238847a0812d0dd60552096c017009201040968071050d04b67a0812d0082005c14384a7138504b600b8313170e0a1c058804d02be00c40968be306ba0ac20afc571055e0ab45278be301c61e143a08c070b6a10f2019cee300663d6a0aacf971f4d024600188e3012104fe84e8e29206a3c1c4a79096812301048f88df705f2163c2b880170d6e00c45618287012204b424a82bc825b03449d3837a81233bf40c4897e8093005c99094e100920be412085930a6e04b4143809101a65a34158409187de0242096c2f906d60db476840498092005c043c545050d012699094e107de0a4c547801700920ac414380d301a239049cb8df70e32334415d4049a9c20fbc18082ab06d646ec07584ad06460c845fe8213148600fe2d28e4e800f000c8f38049000e00fc00b83bf0036017c03082870afe0e3c2bf808314fa5af201fc1c5119d001e00191e7000e00b40aa4007800601248f38eb1007e3d947718f911f463e841e5802d1e7e001c1d788d522e23e7c5ab8fa72af200740434007807e3d940168f3f1f42479c7d18eb11f223b8c7ad898f1f3e001c23f82e8800f479c7d18eb11f223e847ad898f1f3e005c003847f1f4a3e8c7d3871919a21bac91b8235170d00fe8f3808b007e0abc1c281e9119d00fe00391e71d6200b431a803f025a233c7ff90d1002e43e48ca856522be1e9c3d687550fd215fc1e1808312d60ac4877828106be11fc76490fb036214fa096c03f0abe09347e9915f0f5a1fa42bf80172002001c04182b105020d7c74381b1069a1bac2429002805b01240e240039f06000c80f802d2172096412b955b1c6a418414b88d5273d00d60238086805b010485e8f830006407c1418281210642ec75784dd0dd61d742978645251a42d420e8b67215d000e01680032176085400b90611f06092412b8fe9105a42e2016cf83000642ec00b90610c7605e2001cf83027e00b401a8e352106174c08b812d20c2000c0c390bc800716f42b286eb02be448c13580030126457c3d687ab0fd221bc1a591670356107495a415f8dd61f94436834b22ce06ac20e80fe829b191c6908c8725e104b601a8e350ba6045c841802d0392490c16c82df207224dc85e40359f0605347c18035005a16f42b29083025a0b6416f915f207242f464387a6825b3e0c09690bd0082096485c412d805a04b475790830392012c7c180350b7a21a43d38c87289a40e2096cf83006a04fc9e091230f4e096485c804110d242f2016cf83005a38d4096814d84aa4182096cf11029a42e4016812d1c690536189813f0b7a3e0c2b2859d008242f443b87a70f5a1eac89187e910de099c84186eb2cea1d641a4860b035e0ff2016cf831e2200fc09f85bd0aca00b4189908322be1e9c3d787ad0f56448c3c387e910de09ac133800d0512057c2ce804103d642f47f486eb2cea51940a6828d069208041fe415f827e3e0c01f856522be1e9c89193c11d5e16f413382892ab604f6890896c805b3e0c788803f027e16f42b2906122be1e9c89193c104d63abc049815f011601147c18f11007e41848af87a7237a42f40f294c3216a40e409e802d00c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae87b83c521a903a622481e901d1018e7d081130796018a026c55f009903a604b8146819f39cc00380cf1d8e4f9c76440cf827e033c04b8ecb0c4a001c1c184dd1ce63a94069c23100321eb429788a6819f001c7398ec7019e3af41e28f4481a301041f340cf819e034474d8e7304aa3702068c0cf1d3639cc06882571d910346739800712ce04d2067ce73019e1ad446586b511aa443447a40cf9d8e3b3406880cf1b8103460038e7307a6092c2368e87235a3a42067c0070afe0f0c7a28e72818f02ec98840a981d60cd40fe40a18406083c59e40978bda005c04588d0811b0c5c0b54067a6d2019a041c0230026023200dcb3d144a224c5aa40198dd608aa008c2491c0500260038383010600440398019055e0024889859d054a0aacada9141020a01bc07480a12baa5a544fd929f23e2086c00d80a9012e09547e18e73243e1114099827f1ea102a6003838300e63c4c99c40a1800e0e0c041801100e600242ce82a505560c4cb08809707a61394b4a95da812f02a404b860b172e22945d44097812e02841d08c5681530abcaee80f08143025c56c8c5702fe50a204bd5cb07f901be00b856d02a100260aa8003002202841ea8097106e01cc00c82ab0106041412c95cf1ce63e94a65969501e603ec82281331f221fec0d58009012602647a8857d0eaa3e6c1d285d5151e11047ee806e8143025c0aa8003002201cc00c8fa32dbe573cb4a8e311bfd025e0088073002e1662017c3d71f4100660088073054a00bca7093210032034c0088073010652bca7180110106034ca578003006e0abc889804100320a147bb82810556031c0688096805f00641428f7705020aac06980c701a200440398083055e00bca5780412226000c7c38037012f072c1ac876919a2251a017c01100e64c8404180d101a60aac14280191eee004403987cb00de022c15280c7019e025c0178006812f046424e87bf136901be0c68be519ee0d8a017c38316d61b9c57a401981a600440398083000e09641c182a50556046414280972d2a0064a4d859921f202840758b71093a135c037401980220abc04180972d2a046415582a5000e0e0c12a80d1016201cc020897f13f600bc8f88015031e1a7c00c84e50b1e425c83a94a11eb90066b0884ad16de245400c812f1389025e003807327d6576a008c011000d018e7588f908023025c0088383010653742bf82a5022e107405480ef119e018c8cc832f2805004604b80a90706020c082811729ba15fc15282ab119e4a8c41b8cb92d2a4e7c2a08011078e5c8c4028773026e3f0c0a78dff04fe267a09bd723100a1dcc0828e9b04fa0302089c7a91f41025e04b8ded0082393c9f38e4c812f044c1c1809723064fbc6f64097822637047298ded0ad604141418e091c52025c3938dd50a4e11f47254113850a37b404fce511ca6003402186230461020e0aa8083013e067c6f6409f830e031c0678155054a044c08c8281011606f409b881d0116027c001803701060f0c1f483f10cd60e6c44883ad0762010409d81cb049606bc73f8dfe8397000c7d28f771f4e2dac4ca41bd813e055400182a501060fa41f8866b073601040e58fa51f3e3e847bb8f3f1f4e27b41278ee3037a3d920e5c09f0786092c0d78ffb1fbe400c37581fa838b3ddc7d28f511f4e1bac24c41bd82aa000c01b818701a2033c04f83c30226046449982df05b212a47a28fa51eee161437583a6835f434ca709000833f26bc0014187813e0f0c0aa8003030e3d1490f4187830e027c0aa80e909ba000c1e18389080637fc40087ff1ce63e9c431886f19563dda0c3c08302aa01041f841558706001a0a6c383236e158c2ae804121f104fe0208ecc826700f4a29411d9b9a0082088cdef06862afa07dcd71018103c61578e5b18b103b68ec8c6c81d346dc0208f8a81b749ac34f804127110286157804f174a313c646860b11f1015e03d8408809b15647d2402d91ca2af2003c007090e000a006ce511e7238a2003c003001a00b40018007001a479c46782a302c1009e2b2915e80230b94780400d800e0a2400188e3002257542cc8033052e03a40968027009a003480882551c11003602080710ac20a242de915f0f4e1ebc8918787110209a4006805704aa390c15383b9086614142e3813280af3c0470e88a920e90136096949d04aa32da013c5992baa03a402082970512009c03882a70b3215c42268150804f575414b8f510b320104074812d00663ddc02682a70d6624dc65a8f5a8023000c0088026809b3e9c6f681551eed009e2428f771bda005c7d28fa708f20552008c8e3000e000c008804d26420a5c14482a5004d01366ea82591e51009e013801700a616f42b29321009a015c729915f0f4e448c547826706520c9c70982f92151015e12c848521f5014e94890f8809b21dc3d5886f0f5e1e1c3d391230b7a472c13488cb001a024c0268a8f22ce10748b080da8023005c0038289000601042b480530022388415386b32bb64da402b80bf01da092c729946f293a028472140eda00651bc8e58ff31d0e028605185cd0141015e00888e305023d048af87ad0f56218c43780ed0496015c8018ff11d0e24f44b140ed9ca637044b18b51083a44d472140a18866105a029c58f053a0a5c2b8828902220a9c4bf86b70f9a353c0248041002e238c59680530ad2) (ReplayFast.packedGroup 6 0x4fe0048a32827b0024537413b801229a209cc009149904de0048a36825f0024504412d80122912092c009143d046e0048a188233002450641178012288a089c009140d04360048a3a820b002453c40fb8012284207ac00914c503c60048a6681d7002452f40e9801229aa069c009149102fe0048a168153002453240a183521a1c09c409fad6e251a049c3970ead02461d4937080e31a0c038408f8d7a021602086c0802b25fc02080148023377c02080851c4600446fa40859fb2046a035c3c305a501a61b9923101e5018e14b830105620c741b5836d053e164c054405581ba07646d540538422028427c8c56809b00240298c97009a3274363806319321ce4538821100aa323403496f32dde32441f9912d1756038c9af8421000d01a60318c9904224ba442d877b03ae01a4087405580c63264026850300aa316454892da80ab013464e8a71083a140c5aa8053192e064c0318c99042227344e792e910aa216c43088490ef60a8cace8bab000e0d540718089021a043c02a8125016602dc9368386809b01342828b550a02323408280bb019e0a141408bed0d0e001c1c18f4516d6160cac181c480d301e4577406380a6325c27c8b5509ea13dc6468c9d00b246ec62c4059840a06541bc834708464a5a029c4e100a613ac64e405380a631640268c9909da2d541518bab01c64d842748c8c80a70d7c02984eb09da2a42029d2db193101360048a708087059c34780650c960bd2017c009011d006607480070706025c02c862500321374029806301250066035802f0c7e18e402c8007012e0abc140808500323e9c7d28f771ea2027c82e86eb183e3e6c193881a80330a0402c80070c4a010c034801920563e5c04885bd0f3a107c07585e2803301a40038043010a0a0403582ad009a00bc157862501a60aa405f8db7003201f42de8e08817f001c1c180bf1e81034e00380430706025c157862501a6405c82e85bd1bca178a069c0070086013415786250dd637fc115841d083e16f42c1902280d30a9c0038383012e01a2042c281054e001c1c18097010a034c034c0691e89034e0038281010a337c3d5886f2b060e0c31289310122034c7a08f45017f1e741e44091854e0164017809121ca3e5c18080a3086e1da4458408580b2001cac1806b005e025c15786251f4e3e947bb8ded038a1bac154963280d7001c1c1809700b246dc312806b1c423d040428281017e3e9c6f68f510dd616f42f08873100652dc7d040bf810a0a040358f41012e388402c80070c4a010c05f8f970b7a006204fc059000e0e0c04b82af1f4e3d447ad905d16d63222042c06b1e82575404b8e21005e016400380cf050e014c07880851f4e1614043c6eb191501ae1538059000e0e0c01780970c4a163c3ce82411bee01ac067808700a63e9c7d28f771f0e45648aa80f280d70164017858f054e025c1208df7253e1e740038383236e0134157862527e2107403582d9006604b42f2887310ea200c3d88cdf1bda3e1c445406b805e0a9c94f858f048201ac49f404d805e010404b804d01e2035406580d9000e0abc312809f19be1eac43780f521fa07040e3893121ca1da44d8802f01223e5c39788b081eb001c02680f1013e337c3d7878701b206ac15780fb01ea3c1c0a48f45078601fc3948e2881f7001c04b804d01e2027c66f87af0f0e03640d582af1e5605247a283c300fe1ca472840f5800e013404f958301a71894069409f812e013404f80f1000e0e0c8db958301b206ac3128fa71f4a3ddc77180f503821bac8a784591f363d6c276966b231903c6003802f012e033c02080531f4e3e947bb85e71dc501360d580070706025c31280590392021c26e80531f4e3e947bb86eb22b24c14026409f805e010417580072b060e0c04b91b70356189404f80f1212e3e8487a80d321ed027e156809f02c237b204fc2ad000e025c0b0809e81e3001c061c92307a63d1477140939f4a3ddc7d386eb1cd9021e2438063812e000c029921e80b30104017404d812e0a1c15380cf27ba030c0498063064e01347bb88b300b1018e04b8625121209fc7cd90e30b7208aa02cc0cf012e18943d688712d2245647d2402f805e025c043402f805e3e8c140804c8067057c01986eb025900be153802f009a00bc003805919be018c3d7864908a5018e003802f070616741784059800e0e0c017859d26425384178404d80a6001a017c02f019e03a46f68097009a3ddc02c8ee30362001c3b683d52e4603ec40280790f11016604b802f00b2121c90f4059800e3ddc04b80e91bda03c4026862507aa222c3ff886f22b212247d3402f8b3a016401780630f9500be08980031d6200bc6f64113878616741c1949f08a653e202cc59d00b237b415680971a92044c0b08f6480b33e842ce81171dc601cc47180f105023d442de8097054e01341578625000e4c841c185e3277e1e7420e8b6b0ff63e44391875500b2462c8cc4117890e03c41408f510b7a025c1578625000600dc2f1905d16d503c604b8fa501e2001a089c59d062645a2078c59d012e170c02983830b3a03c4153813c81e3025c9484069837653847104053870601a407480cf1832025c02980ef884a37fa034c38301d2025c067806927de10946c540699bfe01a40748097019e10947608e21083a0a9c16583010a6622c2034c0e900d1)) (q (ReplayFast.packedGroup 6 0x73c42c885b03b2038406f878d0ef6062c0c2810b0626490402e8039026a521201cc0391cae38dc07985630ff602b40a1875281674414075801918ca06d4af796470d3a57ecb5d817308be4dc46308d430746268c633966d2c4902860da804f01d6318c1088c4f096e0004633873903c250fc42d8c5d0ef6043c0718b99054e313c6318c6508224da204bc289061901ee03d80010ff901ee027807b01d606d492a8c6480f718ac0cb810480af490434182b88067188410f401583d600cc58e8015088200645f080e500ae2f5c05980bb09c22f7c39e91ce80af07ac0198b1d0406005400c8be101ca13d45ef873d0a42216c3bd931b155d00ce00a84410032140c27680b2802b2f6400c8015006613d400ac30d00ae2c742818bd701420aac5ef801917c2177c08e866103d649842ad859d239a216c3bd8859107a1e34ba386070c0a1c4c557873d002a254c4ab807922324c6c05a80b903b2038403d8bdb0d7e57ec192407b89660614a1284a080af006404b9368802b2f5400c8be10b4a07ac5ea8aaf00f600645f0800117c61cdc063881510ce46245bb80c517be12dc02b92cf039e18b41ee801501be17742ef81ab09a103160f5807b0189031e0f58bd500f600645f0800117c61cdc42d94ed17be031627a8bd700322f840f5800117c6177c28784f9163900ce27084f701662f5c0f58be117c601bc0638b1d01761d6c0d68b77178e09bc4d180cf225a3a9c0e880c505f200ca063cbe103d6031c4c58b7701662f845f1873700de4a9c4d180d502af02c40f940d583d6031c88c8aae818f13e45ef40b397ae07ac5f08bdd17b20fd44138879016609e45f140b383d62f745f08bd717b20fd44138855248a2f7c417877f09fe031c58e40a58bbe10aa04bc1eb17c2025c05d8bd707362f7c39e82ab014a2f640728609295502962808bdf17c202945ea83a917b61cf44a98be326ae216c4338069016612cc55740b3814a2f541d48bdb07362f7c5f082ab264605a455740698e261a44346862f0c6215642ed8069000d025e5ef8be103d6025c88b40a597be2f841cd89ff155d02860008be2802b0a9c58e8be1002a1cf4b894097955e01e40f5401590b61dec5f081eb0a323adc0858bd7036214045b78bdf155e07ac4ab895317c605140a1800b178e491442b879300de1f4c00a8b7717ba09bca2794808017491442b88650f2621543ef88610e720d44277832b03225c0c36487e301661bc432381630112002c05e401583d652b43e98b768017038405240018cf6025c00082dd057607c2000c0970a0a005c27b82210cf614041148cd10da61b4467b959309d60ebc18f832300161c640ab82c3060e000c00a85330106028400084e51e8a3d045b5818c8017025c33d82290016334467b85010da258a438c831f04f62f9a04bc2290cf6002c66886d10da6055c38c96290062005419284f7062600bc36b959302ee1d0c0aa80970622542c0b8836f0a9d025e8e489728017005c04b800a818f080c063405181aa0142178c04705e10ace2da82b2861f08542534053841e014a186c019043d0bbe29c82ee8453085425d412184520482184c06f19fd06d60da80ea85df152417742ed8bbe43d2121c6eb1e2909062ef8ae483a713d4027415183a62312049c15d012501be10a8151012e00bc0374151848215cc04b8017042a00bc0a84241802e1afa0e7c1cf26f5019e8868066845b08cc4d1417d8d3a08b2015c041048600aa0a5c14b1f1900ae8f380030056005c8db8019026a1074ac1915d0ff61d549f78fa71dc63f5c7c8824102fa123c8b58f3e8483479c001802b002e46dc00c8135083a560c8ae880110c63e347d385850ccd05f68f38003133a495c7ad82ed048100ae8f38003003204d420e93ef23ce000c1869583003204d420e8fa71dc63e840be89550612047c8e0802b0c86123ca35430d803204d420e91e723d50c2e018821e86130f0c017408986aa038c04440ab95e201e40af4063887e02ac74240098012018a180c0090b7d006e004801a834b00240d2421380125af20cec0090425022e045819c85ff022c19f41a38116068a17ec00907f10bc600493408443002411041df8116077a159c08b05650bbe045844285cb022c2c342d781162cca16ac0090c6d08de004823685a7022c79842cd80121f9a165c009195d0b260048ca28587002425742bd80121a9a0abc08b02ad0aee004839c856300244c342af80122432156c0090bf90aae00484c08553002425c42a581161e6214fc08b1af50a6e00495a2852b002478e429381162c4a146c0090ce90a0e0048db684ff0024328427d80120a6a13ac08b0ca909ae004909e84d3022c6a742678116252a131c08b1239097e045891284bb002482e424f80124ad2126c00908d509260459514848f022c46c42418012104a11fc009061108f604586d8846300249f8422f811622b2116c08b2a3108ae00493a0843f0024158421b801222e2102c00911690806004821e83ff002450d41fd8012230a0fdc009117d07e60048a4e83d7002452041e9801228fa0f2c0091495076e0048a0a838f002452b41c5801229620dec009141d06ee0048a2e835f002451641a9801228f20cfc009146906560048a30831f002451c4187801229820bfc009143905ae0048a5c82bf002453941498012284a0a3c00914d9) (q (ReplayFast.packedGroup 6 0x81409c873d000207e49ab835b10b2215442d87d9234a219c0ed8123002a0a8c0d7803106aa182c8c492630ab2167c2ed96ed03d20bf40218235230e1e8c14880e70f861032091d2c10055026e09c802d013606bc305850503f2048c015412d805600b40ed820d0272026c0d7860b0a0a07e4091d7470a0604b204dc02d054600540ed802b06362292016c145061a00040918abd0446038c09c802b0136125c24d81cf178a16743a683210059088e091814500022e1a091c02b04e605141538b0d26ae216c3bd874d04222a5c03c931b234207645be82232a1e0c4c18c812316e5088e25b84b316f22dfc1119654854f1d340a28273005604e439e837d152e00c418984ed00f25d7c5c083a316fe117c34e965709122222139c02b131604e2136c3210155051601581390546005491f924510c21fdc00088f70626051412995af09e60dda129d1e3008258a20a2c015027213cc556400ba48a215c3c982110016051409340bd80ea02f2101c0bb239d04e610180150272094c07182a3054d094e015800103c21ce4110813904225d9498c420384420d7c18d82ca83cb1eec1364039a25a0fccb77402d924200b2015c0391f9200aa01cc02b062600e418241238d3e0c42015c20303ca048c015806f000e094c0a6801504e60794091806f0fb63942139c27315710b1e44980ef1bd909ce39f80790416226c4498e2901be06c421284d084a7080c0f28ab9054609ca0bdc60b0ff20e7c1298896824700ac10181e502462ae40bd82739706125c1908bc082f70a8c091c161005700ac70e87db03c900ae055802b05e22ae41be8272805701bc83a80ab000e2fac1e8802b0a9641f47b5812327dd00ae01590751e0238740bd8ab884e700540f28fc700f208be70e80ab005d034e27b91bb09f213d40fc801509c20494069812c844f5954b298223857e08ba069c05901a5057e1d682d6801f473442b882124c61814007842a8157001c4d78f64811f088c1138f54810b09cc405406795e2019c66280551936019c189875080cf0214033831f17dd019e02a8c9b02be01340478c5b11ee1fd43be820901564684649802f0fda46943f887d91842059c2418bad09f2019c10b89471c51023e02a91bb1935021601780ab1c3901560558af1009a1cf40af82e1287e073c64981d925ae057c0718bad0c420c4c108804d29fa216441e82c70e9a021464a808f0d160152042c69d01090b86163874d15e2257c34e82e106260c4601886c085c300bc70e8af1009a057c16383211842125c1704085810a24ba163ccc518b600bc05582c71c390c2e0f9830c860f10748b240f98e1e0d9c07c862e80f739fc8004019803201ea004c0190011013600c804c8037006400d4135803204d216ec0190d6501ae00c806a859b006416642c380320b0a15ec01905790b2e00c8ac0852b006414a42bb80321442053c019014d0ad600c82b48573006459d41ff803207fa159c01916490aae00c8ba0854f00645c2429b80322a9a14bc01918dd09ee00c8bb2848300645da413b803204ea09cc019027108a600c8b488443006455d421f8032306a101c019180907c600c8c8083d7006463e410d803204320f0c0191811074600c8bb68383006458b41b580322e3a0d1c0191365066600c8ae4832f006463b419180322eba0bbc01917f105a600c8c8482c70064601412980320c2a022c04501fe070416541238032301c2ef8c04820b00641208ae681ef0ebc35f40f39c021bac075cec507d6100206ac07f01f5031e35a83f0818b08041b440bd81c2043a050ce2904b2426204dcabd00f207e2044c201068101ee10f829701b20a1a034c019295a087a02bd4dd09f20a6a01cc69f0e9a026c3604033809e00e427b80a10072015c0df80eb0066317403c8209234202f410a8c6701d600cc62e80e500d2317c0b482090072265c3bc87750efa1e343ec8827110622bc0a180150346086463287fd00f6304c30492772cb2167c2d083530d2a010c9a285bb02521f52019c019006600e4075806918be13e40df8169041224941f984f709c2319c6308193236221440448b99002a086418340bd81d601e4104806918be00e4627802f03323174000801918ca1ff4b218b99017a4a54059c4f9016502f6075806918be313c0cc8c5d0412006463280010ffa590c9b48b988167085c0c68e2880d302cc01780eb189e01f40508069000238a40c6950d0a7902ce0348039228e117c9a3839b0192317405081bf01d6138427b8c6118ce5674426882b291a3194153847912a25b42050c4f9007101a6609803901d61384630804f1f5608240b3806901662e6405e877509f21f7c6338c61037e0284130826f065a30ba05ec04f1f5603ac6098167007213840da820918c202cc5cc80eb060e468462e40b386a6038c27c81bf032603dc09187c70fb2120a050c19318260d4c0758849017a46c407283f31d3e3172034c4f7007101761cd83fe807302840da80eb18c6084401c8c5d23421dec42d805d2bde01a4632925f08ae001c1cd859d077501a6075821105664ba4633405d81d6318c108851c807303ac63183c3036a013c10889930032319439e803907360ea462f95ef02d25d7c99194fd0626490442d82bb0ef6219c6338069021500e663180eb009e0064632809717320f0c0da821100de264c4cb80b329fa) (ReplayFast.packedGroup 6 0x1cdc0788ae3041201e406480d198da10a42ef8503006503260098ae3001a03c403c8fc901560c940b08b470a0a0324186400d802607c45a3850519061cdc0788ae3041201e462b802f13c6590c6368b9f01a2003419280c99c5207dc0cd80c8801b01bc341800c81a3004c57180f1168e00bc03c8e1d09023f22064c89f05f2085a063c06f0d0612040b08ca4817705b40b882d71f59029e3638193263a02ec0d9923b085900b6a41948d005a4682051c39b043901ee896830c8047084429640138046004c02b816b00db01e456c405780fa0352011c4f50046004c27b803300ae16742d2816b00ce014c39b85df0852314427c8b3d01763adc3ad81ad0eee1df45cb8c2d10422194441826f085618bc1f9870f0b161c2437640578026008c01984f700ae05ac033807109f22cf202bc0230066001c27b806d00ae01c42878eb7083e1dd43be884911060d9c43f84e118fd015e0038013070601ec02b8c1880f713dc07480330046177c09a80a71ca101b6003802309ee01b409a80a709f200cc1c184f71696177c6c5406d800e004c727805780ae01bc03640718bbe143a036c3832dbe00ca012d7150619008e01184e103d5008e09d8013009a01f40178199004612d40cb84f509f208a427b8169027600cc75b8775109208e4ace402389f208a427b8169027613d401980bb1b8a0a140818ca48027004c27a80328027107410a802509f2008c115823100da4e0428b81e700e2004c127821307e20fa491c8bb100f5004e009967d01460b9421a845500f501c6b5181df048e0a3c3c5406d82aa107427c80230462145c27c8023083a01b403886610462004406d917280e3107407f80c680db009420e84f9004608c43a58155109e0f0407f83e88047055427c80250e96138420e821500da4e0485781e71a860c34b518ea70c421a7c10c8a0513be008c423824717d101b6012874b09c20854036884f00e10276304812a80e310748578bcd07ca04d41f4406d883a085485783e501a100962708025083a1a743a580c913b601b4b448215090a42ba036c41d0d3a1d2c06489db042a3444186806d05ba42ba036c6b50b5a16cc34e874b268e591cb5d8c11064a07d404282630cba19dc13a40259a2201b427c802480db1d2c0368325268e05d416e8ee480db1a0c0389688804b1074118822b1a220584186869d09c21d2c06489db042a01b4127809d057e086434191732d12213c03d9517004901b6688830d09c2040c3a582bf02c2107434e80c913b613dc10a96890816098c0c0850b23260ab4036407b883a04d416e919316d6092c03d41198b66098c0c092c6822701bc7284109863e0012081c683000903ee171800481cf056c00240d385ce001205fc2e900090196018948480b30bac00240439232220c4509282805700ac000817e8057019402c802b00861b94283405989ee05fc8dd8065009e010c05f802b0226016407d406580ca03ec01581130a0205fc1a384f525b6046a032c50102fe019427a811a80cb07fc151812f0c160d54032409b871e00c43a692dd11b6089c17296ed055209ac1d589bf0b12040ca358277048d019602180bf0d8e00ac0ff873d02265c4c42a80650d1600c43a686c100bb0c8c002404383fe13ac0bf8043025e00ac089809b023646ec07d83472562177c02e409b83fe13ac0bf8737008604bc305802b02260a349ab885510b64694433809b016606f40d386e1067a09840698a5523120a4408c814904a209b2069c1ff025e182c11a829081674d5c42b88650f2621543ef86c9068a0cac09391e10832001204dc02b02264b0407d4043808613ac0bf40438086138408d405d89c6013a021c02b02264b0415180fa805700142818015802a14140bf4015acb6013c27c811b03fe177c07d801510ae219429481bd02b61a0c17482c10212046200ac1ff02360ac48e64005800a010c00a40058056017427a800480bb039c27980d2805b01cc02e40058fea1df41af802b09ee01bc01680e70136034c05980050a7a01e418d80ab1d6e058459385df1ca100163fa809b005a00ac27b8005164e24645fd40058136039c016820f000a06fc2ef82b6800b00ac3a587ef10ca1fd43f587ed01ce1cfc04d834f25a6256c4ae812317ea1b1c1f093552b3a460400286451a3a49cc29a88868247138401540e7805a026c01584f703c20acc1a381230fea039c3cb81772732064c2708162824700ac27b81e1005a0acc1a3873b2c72026a073c0b3005600b415984f703c2026c10780e709c6058a073c7ef10ca1fd43f58797068e1cec0c99355236206dc2ec844e81a700ac27b8abd044200ac016809b15064b4c0e940b38136083c01584f701a602cc0f081770e76088418d889b03ae0ecc27c82b28167026c01584f701ce23dc3f98867033a224c05980bb005a048c59340b3805e067404d80e711ee1fd43be87ed234a1fcc433817b0056034c1af8b7b009e0b345f284cf046602ca091c09b25a6177cb098b1e81cf0c4c015835f01b62aaa069c4f50055026e069802a808746ec015402d89f200ae021802d005608340ed4043805a010c04d81248087010c01681390056081c0738015054606bc305800103f24d5cba39263285621542ee859d0b4a4694b7681e9046a0a44099800681cf00b401592c1000207e2021c02b005a04b409282070436)))) (q (q (ReplayFast.packedGroup 6 0x52340ea8c7108c244b403783f30d42001c87a83670d9a0534283859f060d030600680d1007a2d2c15a801316de148c42d877b00a602f4433839b0182278ca1f948300aa01cc1ff40c1873626e415a8c71220a0fcc35083670d961b342d0859f0b4a0dd2056c053007a003415a8013015a0e6c9a38ae71bde119460e40ad81a20ad45b7852310aa209ca46808f18e2593c02a408f80fa4dca03ac26f1d3d014e009803d001e141c20e800f015200f408b800d056a004c5b7852310aa212407491b107e604ec42b879300de0c340038099225a02c40c3948125b20a0c375868327de3e9a01ec0530356003c00682b500de00f407480a90a362154424807501b2023c052c3f30133547c003408f883a1b1c1e19293039a016a03ac00d056a003c01e851b10b6219c42b882101d201d403780330bbe18bc18686030c12061c0a983f31a8602940ab89a2807b01d4007800d26f6215442d882710921dec01e80d118fe140c01983f518e20404310894104220ad49b28c392b5e2b9c362931b03ae5bba01ec075001a4dec42d886700e2014c1e181ab001e00f4047841d01b2026406f8007015a033a04cd37b0127216c3bd931b15c1023e10882b526f64b9c5ce885b10ce00ccba382790c0631ac04780b122322b82047c06f02a6350c143403d80ea00349bd885b10ce01c4108877b017a215c410885510920ad497380530786003c037809300665d1c13c86030c0a0c3403b808f1336001c067803d0041023e01985df26f6215442483c3011e02d405c815307e6350c9b2842703ca40b2047c5df1da501de2ef82112e8e181c30280b1050202949af9117085a023c1fb81d700ee245c9284093801a01bc06c841d0d8e08441e181ab00b501d602983c30356003c00682b500de04ec0b481eb04221b1c049800d0276068c03a9119033101d6019800d04224ba442d877b017a0f0c05c800700434ba442a88490d8e108421284c52526008469c86c280a7003c00682b500a601d401980070a36215442d88490ef6219c04c813b02d207ac108807d012a043c21081d725250266b0985df084a02540744075883a014c0d5800f001a0ad428d885910b6204c3bd886700ea07ac63f80a90b4a01c403e8095039e0f7406f84d080eb0034157841d00a606ac02b8074812b01f40854057801a0ad428d885b0ef621644098057027605a403e86c72342043c14b80dd03ae038c06f96ef05560fcc310845d07360f6c1ec85a309a1015e00682b50a36216c43388551092169452a96132832182402b81fd03f603a40608195030e01c43b588070a6a0fec262936508be11840e380f511fa085a02bc5a528321814304851b10b6219c1b38859102601f40e783dd03ae037cb7792f9102e34c2029c1ab001e003415a806f02d6014c02a8c550d8e015c049c41d01b2016a038c5a10bba18b202dc007019e0534056809501325bba02bc04d00de0332007c05b001e015c036c07d00d9015e007805b00ae05aa007c05b001a004c03780c700e2024c007813b022e0ac403a8033239a177c42b94fb10420964215842d07e60e0c892895880eb0364067400f861a016c03a807700f20034108809300e2031c26182b5002601bc0d28a890332239c56e937b02a24a2c42b80df006620842ef842b085a003c1f98383023e44140af89588127024c02d407180b601c4049c0e900f22b9a038c30d001a031c04993630356016c038928b00660894a5682ac80e306ac15a8071239e075c93d40d1856a05a40748ba31e064dea063c4ed00b6003415a80c700f2041c54482030051031e049811680b70034037805b018e084418680d101e205a4a89885910b61e343bd810f021607640588199030a062c002814106323eb410f81f3187503c6006805b018e0c3406880f109e200ca078c00d018e4dec42d877b0216001c037842521e9034615a943f00de08a45a08b4b251603361768032818f016c0748117018e001202dc05b012700a4074813b035600348cb806904f901c6a568c3080b7003415a8023005313a4019400d802603c40f8800d049a016c62b85a5000201f464180710e6e00cc4f1964318da2e7c01480928193181c1ab876108c61e82049d369251644b41cd8c7b07e60f6c8d8884b102100a60028013001a0934078805b18ae07c40008c830e6e278c6369643173e169403e8071006600bc4e880930d3a00a43109369076e0a7a02dc0130192001400981f10e6e003402d80f118da0394304824d15c601e498d925f08521df41cd85df110600cc318859d0d060e3c07b83ec80b7016c00240c98002320a021c7370bbe010a02dc01301e2016c03c8ae280b7004c02d80ab0b3657ec064405b802600340d582010002320c0f880f102c2016c019875b035a2e7c61a94ad0a0d016e341806f071e024c02d83e9075a0c3473c810113d1032634180130002320c00681f101e201bc1898267290a16740388033071e007c02d82931f1a034a006c01303e201bc5718b470a0a320c00680c901a202ac281815b290a00cc09a80cc81a303440098b47019200342828c8301e22b8c03c81f100de058406a85030d06056c01982e90bbe37746f990fd09da21dc8d9837f1ca9035603791b503ea097c4428287054a09c418640d180262d1c0f8850519061cdc0788ae3041201e406840c9802607c45a385051906) (q (ReplayFast.packedGroup 6 0x16c02380530bbe5d1c38991cd023a00c442c885b0cc21f6443389e50c5a06ec0b3825a80b7005409f830d006201cc96e4057972a0d1458a40559dd23bbc1258dda80a706a403c8aa8809f0844106802a808f013c1868031008e5bb45c58319000a0c8c0554047833e013c03c8191174a00bc01f4035acb6001200fc03502aa007c1f440398b562cda012c30d004a07bc9ad401f808203ec00f8031061a094cad780411b2a00e410a8131007a00dc02982cf0d3e011a029c01f02b600e201ec1c303e5007e002803900a604c40208d9504a600c4186821502aa057407e801f16620a4c17f82a109b6116c15e83ad16d225e43a5803c803f00e40ae8053008236541298031061a16b42d9821504e200dc143801f12721a941244047826212045ff838d059d00f600085ad008e46bc15180411b2a00e410a83c302aa141c034805303e60a1c01b808504c6001414982c5075a0c2401e883e80a7010407d4047806a05541f4403d8016166c08892da803f055401a83e9061a01046ca85ad235e0bcc89482a11d4e007c06d80888073010402c4035808205541f18135006a00e40a580d28073140c25f40358072011c2d9804107c604d401e8d95042a055465c803500c2017c28184f500620c3410080c5057a0214031403d85de4da4045830c80730104175403781060c32019cacd15924b04542402d9bfe37d46da80871be5000e0018dff1bda00dc0e54029868e488a010c0f31fc5005603e807f0055004e514891a801f09bc15c400d89020012005c015001a003c10880010016004c01489c51aaa00840198ae10332491442a885b104e21243bd802d15ba140c03d8a7f151100ce000801300163554007800d00f212cc6398197248a492442a81d701ca2124949805b01d900860008013001600a46aa89d1002a00340078211056a00cc01c92e910b61dec05e803d00f212cc88c810f18e6065c4d080b90042038c2ef842702ca2e6a01ec00f001a08440008013001600a46aa803325d2216c3bd80bd10ce215c4108855109200544e8806f15c20664082807124c2047403b859d0cc21afc0b0830b1c0100a600a800d001e084400082b5001600a4019852110ae216c3c9882110ce00e401e8ae715c20664082807124c20474b09859d0cc22b6405386bf2bf62a2406a8324807b1104006800f0422000415a852110b6219c3bd8855109221643ec8033001601e425b9119021e075c0ec80e300a6117c01e8c7f18aa07ac5ce95fb2e8e44b460b87131a860c6411682f680a7003c006821100020ad4290885b0ef601e408780e3001612dc47e84e70d462e5a01ed2510992131c07c81688073084415a852110b61dec05e8855104e00cc01c8007078600f403c9119234202e46358c711336008201ecae103320fd456e4029801a003c1088001056a002c014852110aa216c413877b007200f40cc802d15b900f6006800f0422000415a852110b61dec42a8849002a01bc03c91a1021e042c6358c7103ae02c405292928073084403691a115ba12dc62840298a060054006800f0422000415a8441044e01b4290885510b621243bd8867017a043c08581d700522b9c570819911ce23ac56c8a8907464a4c03885a52c2602dca0d85db01920fea014c00f044e00341088001056a148442d877b021e038c0eb8015001612dc02a8c55172e1b1c01c401589d2003400782110002002c0098033002a05a46aa8ae70d3a4dc403c84b70736015492f83a918e1005610892e910b61dec00a8079096e12cc75b91a109da2d0459e8b430d3a024200ac21125d20ad40cc81052e8e4b9c3878a9d249652b42768944801f002c006800f01ea12cc015400f801a002c00780a9007a05ac00080e900261a7409d937107520ac40c386092e8e00a2007c00b001a003c01e816a801f003c08b8503001e045c00080e90276003415a800b0066177c00a809d030d00560028015096603d40ad88852369003e005800d007a003c0b5403d896e00aa007c00d000203a4009824d25d2215441386c7056a1a841f9813b263a117c42e800b00f6061c304942b0b3a0c34694800f01ea05bcb8b88fd03ea05cc0418e79057a00140ae85891561003e248849308960774040400b8002003400982b5001e00f45b7852310b21e34029805703d62d1463f89a71356023c0ec8ae100f206140c59117000a05040d8814306260c640058c17029e30ca047c2b50126148a02bc00d056a004c01e8b6f0a46216c3bd805300ae023c14b80e526320662047c05702d2003415a8013007a2dbc2918855109208a48d8805b87e601ea02bc053001a0ad4009803d16de148c42d877b10aa209c037805726fa0b441fa80b107e60264019405780b602b4029800d056a004c01e8b6f0a46216c433877b10aa212442c8813011e0254b0985a500fa0f74212889d00ae1feca2591b0811f003415a8013007a2dbc291885b0ef6014c05e806f011e1d543fd800721ea177cb90408f874a21ac2c083a080b7433c186800d002600f45b78053011e0ad4007852310aa209ca4680ad109201bc02d8b41236256741f9845f101e141c04c80d72bb625bc8ca405b815a1b1c006800f007a004c5b782b500de44b41f986a121ea141c2ef843700b502b6029800d056a004c01e8b6f001e148c42d886710aa209c4de89b9169603440568c790182) (ReplayFast.packedGroup 6 0xc340008719112a3ddc00582ad04fa224c15c4021800a1a0c02e800502aa0c34174831f004900767bb801380de00143418013003a03ea009c005002600740aa802105020b0c01580370d6a1adc17481c9000a0074174804b1346004c0228231045627bc3928027078626ec2724037800a0114344806b1ee900ae191800b00020b0c18f8281062600740228233221a00dc0e48051019625ec174817d0d6a38c402d83ed009a019c1a18c0d15a207140158c3c806f002c0228231046e0914b3691730a82016c718804d00ce0d8c04f8947068e06848c28075169d009e00e80451e8a013c7ac80531e2a24dc1c8402182aa001400e828700120c8c161800104de00dc01086b51155008600280451c0223bcaa18027084a008201bc00b008a2dd4002801d00721ad417491b70282457c00787af100600da01cc013008a016c70088ef2a8610940c64037808a38a40279531296e2102013c0451c0223bc0779542803709f4a1080388027107400e801b0786009c07d80411bfe0e3c0094027804e0364140801b0786107400e838f000a0c7c16183231bfe00f435a85b30b5a062401b829d0f9a13d411e82010a1100f618f80451e36550a01bc01d008a0e440298f59009e322478a402780360f0c20e801d004e03ec02080371bfe004a013c41d00360f0c0028dff008a0a1c004803716ea014caa1804f004e1ad43d687ab1e2a218c5814037871e006e00e8045003605e407d401b807a036414080b1083a0074189800500020c8c11b800b02aa00dc0268dff00ce571c3fa879700361ad4174814100920d1c16480468093011471481b90591006e00583130162016c1a382c9003500de0aa841d008a005471480370d6a4fbc023c01d008a384471d8e07191238f201ec01d007a2374002403d883a0114143803d000a00246ff81550002019c027954300a61ad4121403d850e1074000800500120b0c137829904e200840aa82bb0f9a00ec371400f801e09f4105894480774a2c1da4021808a005471488ef1c0200ec91387af0f5621bc01082df21ba0152010c0451c0203ac01082fb22cd00de0228c18803b0554002804500b2010401b8017236e0b640ac87ad10c6011c35b801d078616b47a2803d053a1f341348048807b01140278f150516014a00ec037007a016416c804700be0a742c7966d127200744ba405f800201640208037002e011402f8f4500ce013c78a86eb00a5017e02c8037007a01140208017236e0b640ac87a72246011c00a8ff5064e09bc14480451c425a14704403d863e00de02c801f006e011c02282a30016016402085c10002094c08a95af00c647d40338e1d05920d1c23a40378582011c02282a30016016402082eb0002365434f823b00de00dc02f8255002a0ab423a4037854604c401e80371875018e000800b008a00547148e1d1bde0d1c240922280bf38a457f8e1c80b30164002405b808a028202ac04500a9016602c806105b6011c012c7192a120a8c16c82db2392123413293d9295a4d6c012847703da46b4b234059863e0182023c0470009015602a825909f9011e161804680a7011471d824b1fd9013e02286ac808f011c186804f20e20104b76404f861a00c435f404782060162009c013008b055401783c31e8a011465c8005008e0c3401883af081d011e0228cb9005e0a8c0b0801f081d01160028045075e0baa022c047008a11c4002802f042a0104029840f094a3bac02782db189601046ad92270f5e1e1c8b74053805e08540208f8b008e01140028073080e1ebc3c3805321323c5c86490c31d6a06c402d8333045d016e02082db001240f49e1902080a70014017804500e6095c117800905a9011e4d7802e808b011c01780ab008a00bc20e83c31bfe001a027cebb2191011e031802f078604d4003841d1bfd010e0328004807f0b0422281ed066d00de05d8303006e0b4a01ac02f15da04f403c831b1c3900ae18b808d0fae23da011c0010046014c02d800100462aa418c8b91006a0012011c30d0252008c0238043053600ac551805f009e00bc01f8a9e809f46ec552804f0536140c540809b01662a6a02fc0430046011c0948073002a4b7454f402b861a010c8dd8aa5009e00ac14d87370252278c30480e5153e52ac051924880b708bc02bc05d0619010e021830d005601e402e822e808700ac1048023008e0c348dd806f0e9a04a4189831906fa00148c881e3006a06d45878b8d01662e2499886830f1e0e542bc4035861a04a44ea4023861a46ec094802b00460a6c55285df009e02bcba391cd0e26216408e87d90cc2279454c803515025d549b081d904b500d601a830c80470c3401a805f061a46ec015807900b6008c58a804300ae001438882c3171a0c64055405f805601e402d80230bbe0824094830d2e8e4734baa911724921c4c42c811d017202d40ec80e10fb219844f2803512222c3c18c82f50242401a011c209061a46ec0e8873900464ba40e0885910b60df43c6877b06264c648d0975f03b209ec1208183236a0504442405b805601e418691bb005e001c08985df084a23cc0e8402b861a00c4015830d2376063c02d805f096604dc292800480bf043418691bb031e1cf402f81372ebe018e1898061a90a001202fc10d2376063c39e874d12425bb418995010375016e18680012376063c027802b021a))) (q (ReplayFast.packedGroup 4 0xe40a0801d001e09fc714401b800a039c002801f0502005c004801d02120aec88480010062025c2ce83130042006c9c081e300a1008627a83008037002c14a801a803f005c004801d000200c404b82bb050e013c01c87cd09c21b8a002c0170012055402091b70062058400281ab000e00dc061802a800b005c004804102aa007408480010062058404b800500d200e414380b100a60094575401d803a007c010401d804200c40b0802301ce008435a830f0016025c01183130b3a012c02a802d050201640c4801b803a006c15c402d80421ad4187809702aa08541e182870072173c1318643003a0ab48c1802d0089015608481550779008e02b80210d6a02fc08485b30b5a055410a848d000a015432e82690b9a0172010c21500120182002c0210009003e0078022807700ec011405d8232008a01fc03f0009004e0098b6a80b7086400240578512015a02cc9a3004501562bd800480a7004ca714051913e008a027c2990045012e16c8004809309c4011404780263d7a022c0131bd100f60098f6c807309bc0114037802637b2015c0131f41009e009921e804b004c73e8dec801300141d7800880433fd41744009800a0084012832300123f8c0a0830d04de00040ad800f001500960028323002600840028287039202c416f82d90626) (q (ReplayFast.packedGroup 3 0x40038067009a002c017800300de00d4002822f007a011c2ef86eb068e09fc00880190591001600e800100ce003400240078016000400e802f000600541178e29000e016c27c80291bdd001e0058003002a08bc18d8315003a00bc7148097001a00044a28033007200fa002c00b06364b045454003802e002400e803102c2025c00582bb02aa16741898001000a006c11f800303920a1c013804f009200e43e686e300a600ec0268147000e09fc1638eb28007001400b8009006205840208155001e0a0412e80530026000a007c005002e002400e80010062058404b800b057605541438027009e00e43e686e309d2) (ReplayFast.packedGroup 1 0x180430002000c00e800b000e019c0028009045e011c1a384f905910026002801d000e016c8fa4005803a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35171 : (runProg 6 (evenMask 217) (s35171,get4 s35171 0) p35171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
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
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h40 h76 h82 h84 h86 h88 h94 h104 h106 h108 h110 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35171 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R (R Z7381 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z759 15),Z4720,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1899,(R Z5577 u26 26),Z1899,Z1899⟩,⟨Z2800,Z6777,Z2800,Z2800⟩⟩,⟨⟨Z163,Z3830,(R Z7689 u94 94),Z163⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4906 u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2171 106),Z5747,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u124 Z3006 124),(R Z6921 u94 94),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4108 u76 76),Z7842,(R u79 Z346 79)⟩,⟨Z1376,(R Z5033 u76 76),Z1376,Z1376⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z6182 u82 82),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u110 Z3217 110),(R (R Z7111 u40 40) u104 104),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z585,Z4482,Z585,Z585⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5426 u26 26),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2606 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3403,(R Z7248 u82 82),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,Z7450,(R u65 Z27 65)⟩,⟨Z811,Z4756,Z811,Z811⟩,⟨Z1931,Z5616,Z1931,Z1931⟩,⟨(R u127 Z2852 127),Z6826,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R (R Z7726 u94 94) u108 108),(R u65 Z226 65)⟩,⟨Z1181,(R Z4957 u76 76),Z1181,Z1181⟩,⟨Z2212,Z5815,Z2212,Z2212⟩,⟨(R u127 Z3056 127),(R Z6983 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4156,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u124 Z1427 124),(R Z5106 u26 26),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6230 u82 82),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3252 127),(R Z7147 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4529,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1786,Z5461,Z1786,Z1786⟩,⟨(R u20 Z2660 20),(R (R Z6648 u40 40) u104 104),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3464,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,(R Z7607 u108 108),(R u1 Z44 1)⟩,⟨(R Z965 u84 84),(R Z4815 u26 26),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1977,Z5676,Z1977,Z1977⟩,⟨(R Z2906 u104 104),Z6854,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z271 u22 22),Z4006,Z7758,(R Z271 u22 22)⟩,⟨Z1262,(R Z4980 u76 76),Z1262,Z1262⟩,⟨(R (R Z2268 u42 42) u60 60),Z5992,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u124 (R Z3122 u108 108) 124),(R (R Z7009 u40 40) u104 104),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨Z459,Z4334,Z459,Z459⟩,⟨Z1503,Z5140,Z1503,Z1503⟩,⟨(R u113 Z2530 113),Z6428,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),(R Z7182 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u110 Z706 110),Z4554,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1817,(R Z5517 u26 26),Z1817,Z1817⟩,⟨(R u49 Z2717 49),(R (R Z6724 u40 40) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3524,Z7306,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R (R Z7645 u40 40) u104 104),(R u65 Z116 65)⟩,⟨Z1023,Z4851,Z1023,Z1023⟩,⟨Z2095,Z5720,Z2095,Z2095⟩,⟨Z2965,(R Z6884 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4068 u26 26) u76 76),(R (R Z7800 u40 40) u104 104),(R u15 Z305 15)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5007 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u110 (R u106 Z2375 106) 110),Z6070,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3166 127),(R Z7045 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,(R Z4400 u26 26),Z512,Z512⟩,⟨(R Z1627 u24 24),Z5162,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2546 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,(R Z7228 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z741 15),Z4628,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1848,(R Z5539 u26 26),Z1848,Z1848⟩,⟨(R Z2775 u22 22),(R Z6749 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3595,(R (R Z7348 u94 94) u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3644,Z7396,(R u1 Z8 1)⟩,⟨(R u15 Z763 15),(R Z4736 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1907,(R Z5585 u26 26),Z1907,Z1907⟩,⟨(R u63 Z2814 63),(R (R Z6786 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z189 u76 76),Z3845,(R Z7696 u94 94),(R Z189 u76 76)⟩,⟨Z1129,(R Z4910 u76 76),Z1129,Z1129⟩,⟨(R u110 (R u106 Z2181 106) 110),Z5755,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u106 Z3011 106),Z6929,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4112 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1388,(R Z5053 u76 76),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6196 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7122 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z589,Z4500,Z589,Z589⟩,⟨Z1735,Z5431,Z1735,Z1735⟩,⟨(R u113 Z2621 113),Z6626,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3420,(R Z7254 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,(R (R Z7472 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4765,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5626,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R Z2880 u40 40),(R (R (R Z6832 u40 40) u94 94) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R Z7736 u108 108),(R u65 Z237 65)⟩,⟨(R u88 Z1217 88),(R Z4965 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2237 u108 108),Z5861,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z6987 u94 94) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4170,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,Z5116,Z1452,Z1452⟩,⟨(R u49 Z2510 49),(R (R Z6268 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),(R (R Z7155 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z669,Z4534,Z669,Z669⟩,⟨Z1796,Z5469,Z1796,Z1796⟩,⟨(R u124 Z2678 124),(R Z6655 u108 108),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3489,(R Z7281 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R (R Z7615 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u20 Z972 20),(R Z4821 u26 26),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z2001 u40 40),Z5702,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2926 49),Z6862,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z277,Z4014,Z7766,Z277⟩,⟨Z1271,(R Z4987 u76 76),Z1271,Z1271⟩,⟨(R Z2318 u46 46),(R (R Z6002 u40 40) u104 104),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3128 63),(R (R Z7019 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4356,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5145,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2534 113),Z6454,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7187 u82 82),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u110 Z715 110),Z4572,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1822,(R Z5522 u26 26),Z1822,Z1822⟩,⟨(R u113 Z2732 113),Z6729,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3542,(R (R Z7325 u40 40) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3792,Z7651,(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),Z4856,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2107 u42 42),Z5726,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z6894 u40 40) u104 104),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4078 u76 76),(R Z7810 u108 108),(R u15 Z315 15)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5012 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u110 (R u106 Z2379 106) 110),Z6079,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨Z3184,(R Z7050 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z519 15),(R Z4418 u26 26),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1631 u24 24),Z5179,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2550 49),Z6547,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,(R (R Z7233 u82 82) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z745 79),Z4646,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5545 u26 26),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2779 u22 22),(R Z6754 u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3602,(R (R Z7355 u40 40) u104 104),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R (R Z7427 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),(R Z4740 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1917,Z5598,Z1917,Z1917⟩,⟨(R u63 Z2826 63),Z6808,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3854,(R (R (R Z7705 u40 40) u94 94) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1151 u24 24),(R Z4917 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2191,Z5765,Z2191,Z2191⟩,⟨(R u63 Z3035 63),(R (R Z6964 u40 40) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4131,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1393,Z5093,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3240 63),(R (R Z7130 u40 40) u104 104),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4516,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u106 Z1752 106),Z5442,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2632 113),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3697,Z7568,(R u1 Z36 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4802,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1956,Z5655,Z1956,Z1956⟩,⟨(R (R Z2884 u24 24) u40 40),Z6839,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z247,Z3978,Z7742,Z247⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4969 u26 26) u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2247,(R Z5963 u82 82),Z2247,Z2247⟩,⟨(R u124 Z3108 124),Z6995,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4180,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1491,Z5124,Z1491,Z1491⟩,⟨(R u49 Z2520 49),Z6338,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3260 127),(R Z7165 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z688,Z4540,Z688,Z688⟩,⟨Z1800,Z5482,Z1800,Z1800⟩,⟨Z2685,Z6710,Z2685,Z2685⟩,⟨Z3496,(R Z7290 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3741,(R Z7633 u94 94),(R Z87 u82 82)⟩,⟨(R u20 Z979 20),Z4827,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2019,Z5709,Z2019,Z2019⟩,⟨(R u113 Z2943 113),(R (R Z6867 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4036,(R (R Z7779 u40 40) u104 104),(R u86 Z287 86)⟩,⟨Z1283,(R Z4992 u76 76),Z1283,Z1283⟩,⟨(R u110 Z2327 110),Z6008,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3151 127),Z7025,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z491,(R Z4374 u26 26),Z491,Z491⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5151,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6494 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3300 127),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4580,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1832,(R Z5529 u26 26),Z1832,Z1832⟩,⟨(R u113 Z2743 113),Z6738,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3559,Z7333,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z139,Z3814,Z7665,Z139⟩,⟨(R u86 Z1052 86),Z4865,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2113 106),Z5731,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u124 Z2995 124),(R Z6908 u82 82),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4086 u76 76),(R (R Z7822 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1362,(R Z5020 u76 76),Z1362,Z1362⟩,⟨(R u110 Z2383 110),Z6130,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R Z3200 u46 46),Z7066,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z555 79),Z4450,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1659,Z5191,Z1659,Z1659⟩,⟨(R u113 Z2570 113),Z6562,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3378,(R (R Z7238 u82 82) u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z749 79),Z4690,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5551 u26 26),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u86 Z2789 86),(R Z6761 u82 82),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3616,(R (R Z7363 u40 40) u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R Z7441 u94 94),(R u65 Z23 65)⟩,⟨(R u79 Z792 79),(R Z4747 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1922,Z5604,Z1922,Z1922⟩,⟨(R u127 Z2846 127),(R Z6818 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3868,(R (R (R Z7715 u40 40) u94 94) u104 104),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),(R Z4953 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2198,Z5783,Z2198,Z2198⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6974,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4146,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u20 Z1402 20),(R Z5102 u26 26),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2454,(R (R Z6214 u82 82) u108 108),Z2454,Z2454⟩,⟨(R u127 Z3248 127),Z7135,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4520,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1761,Z5455,Z1761,Z1761⟩,⟨(R u113 Z2636 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,(R Z7264 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,(R (R Z7590 u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z935,Z4809,Z935,Z935⟩,⟨(R u110 Z1967 110),Z5662,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u88 Z2892 88),Z6845,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z260,(R Z3995 u26 26),(R (R Z7751 u40 40) u104 104),Z260⟩,⟨(R Z1256 u26 26),(R (R Z4975 u26 26) u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R Z2263 u42 42) u60 60),Z5978,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u124 (R Z3118 u108 108) 124),Z7000,(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4322,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1495 u94 94),Z5134,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2526 113),Z6410,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),(R (R Z7177 u82 82) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z696 u46 46),Z4549,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1812,(R Z5509 u26 26),Z1812,Z1812⟩,⟨Z2700,(R Z6720 u94 94),Z2700,Z2700⟩,⟨Z3514,Z7299,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R Z7637 u94 94),(R u1 Z92 1)⟩,⟨(R u20 Z986 20),Z4839,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2027 u104 104),Z5714,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6877 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4050 u76 76),(R Z7788 u108 108),(R u86 Z293 86)⟩,⟨Z1317,(R Z5002 u76 76),Z1317,Z1317⟩,⟨(R u110 Z2331 110),Z6026,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3162 127),(R Z7038 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4384 u26 26),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5157,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),(R Z6511 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3321,(R Z7217 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z735 15),Z4606,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1840 u40 40),(R Z5534 u26 26),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2753,(R Z6743 u108 108),Z2753,Z2753⟩,⟨Z3575,Z7342,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3826,(R (R Z7671 u40 40) u104 104),(R u20 Z158 20)⟩,⟨(R u86 Z1059 86),Z4873,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5742,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u124 Z3002 124),(R Z6914 u82 82),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4098 u76 76),(R (R Z7830 u40 40) u104 104),(R u79 Z340 79)⟩,⟨Z1369,(R Z5025 u76 76),Z1369,Z1369⟩,⟨(R u110 (R u106 Z2387 106) 110),Z6147,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨Z3208,Z7099,Z3208,Z3208⟩⟩,⟨⟨Z579,Z4470,Z579,Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5421 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2593 u82 82),(R (R Z6575 u40 40) u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3394,(R (R (R Z7243 u82 82) u94 94) u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z754 79),Z4706,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1893,(R Z5556 u26 26),Z1893,Z1893⟩,⟨(R u86 Z2795 86),(R Z6768 u94 94),(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3620,Z7376,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R (R Z7382 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),Z4726,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1900,(R Z5578 u26 26),Z1900,Z1900⟩,⟨Z2806,Z6778,Z2806,Z2806⟩⟩,⟨⟨Z174,Z3831,(R (R (R Z7690 u40 40) u94 94) u104 104),Z174⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4907 u26 26) u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2172 106),Z5749,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u124 (R u106 Z3007 106) 124),Z6922,(R u124 (R u106 Z3007 106) 124),(R u124 (R u106 Z3007 106) 124)⟩⟩,⟨⟨Z349,(R Z4109 u76 76),(R Z7848 u108 108),Z349⟩,⟨Z1381,(R Z5044 u76 76),Z1381,Z1381⟩,⟨(R u110 (R u106 Z2392 106) 110),(R Z6184 u82 82),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u110 Z3220 110),(R Z7118 u94 94),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z586,Z4492,Z586,Z586⟩,⟨Z1712,(R Z5427 u26 26),Z1712,Z1712⟩,⟨(R u49 Z2608 49),Z6606,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3412,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R (R Z7461 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4757,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1934,Z5617,Z1934,Z1934⟩,⟨Z2855,Z6828,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z227 65),Z3879,Z7733,(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4958 u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2214,Z5836,Z2214,Z2214⟩,⟨(R u127 Z3057 127),(R Z6984 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4158,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u124 Z1433 124),(R Z5111 u26 26),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R Z2479 u40 40),(R Z6232 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3253 127),Z7150,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4530,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1787,Z5463,Z1787,Z1787⟩,⟨(R u20 Z2663 20),(R (R Z6650 u40 40) u104 104),(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3465,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,Z7611,(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R Z4816 u26 26),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1989,Z5677,Z1989,Z1989⟩,⟨Z2912,(R (R Z6856 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R Z272 u22 22),Z4007,(R Z7760 u108 108),(R Z272 u22 22)⟩,⟨Z1264,(R Z4981 u76 76),Z1264,Z1264⟩,⟨Z2295,Z5994,Z2295,Z2295⟩,⟨(R u124 (R Z3123 u108 108) 124),Z7010,(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨Z460,Z4348,Z460,Z460⟩,⟨Z1504,Z5142,Z1504,Z1504⟩,⟨(R u113 Z2531 113),(R Z6430 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7183 u82 82) u108 108),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z708,Z4556,Z708,Z708⟩,⟨Z1818,(R Z5518 u26 26),Z1818,Z1818⟩,⟨(R u49 Z2719 49),Z6725,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3525,(R Z7321 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R Z7647 u108 108),(R u65 Z117 65)⟩,⟨Z1037,Z4853,Z1037,Z1037⟩,⟨Z2102,Z5721,Z2102,Z2102⟩,⟨(R (R Z2986 u42 42) u60 60),Z6885,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4074 u76 76),(R (R Z7801 u40 40) u104 104),(R u15 Z308 15)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5008 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u110 Z2376 110),(R (R Z6074 u40 40) u104 104),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3175,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z513 15),(R Z4406 u26 26),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1628 u24 24),Z5164,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2547 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,(R Z7229 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),Z4634,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1854,(R Z5541 u26 26),Z1854,Z1854⟩,⟨(R Z2776 u22 22),(R Z6751 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3596,(R Z7350 u94 94),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R Z7412 u94 94),(R u1 Z9 1)⟩,⟨(R u15 Z764 15),(R (R Z4737 u26 26) u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1911,Z5587,Z1911,Z1911⟩,⟨(R u63 Z2815 63),Z6790,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z190 u84 84),Z3847,(R Z7697 u94 94),(R Z190 u84 84)⟩,⟨Z1141,(R Z4911 u76 76),Z1141,Z1141⟩,⟨(R u106 Z2182 106),Z5757,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3018,Z6931,Z3018,Z3018⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4118 u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1389,(R Z5055 u76 76),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6198 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z7123 u94 94) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z590,Z4502,Z590,Z590⟩,⟨(R Z1736 u42 42),Z5434,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2622 113),(R (R Z6630 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3432,(R Z7255 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R (R Z7473 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4767,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5647,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R Z2881 u24 24),(R (R Z6834 u94 94) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z238 65),Z3958,Z7739,(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z4966 u26 26) u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2238 u108 108),Z5867,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3099 124),(R Z6991 u94 94),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z429,Z4174,Z429,Z429⟩,⟨Z1470,Z5118,Z1470,Z1470⟩,⟨(R u49 Z2511 49),Z6272,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R (R Z7156 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,Z4535,Z671,Z671⟩,⟨Z1797,Z5470,Z1797,Z1797⟩,⟨Z2679,Z6662,Z2679,Z2679⟩,⟨Z3491,(R Z7282 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R (R Z7616 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u20 Z973 20),(R Z4822 u26 26),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2002 u40 40),Z5704,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2930 49),(R (R Z6863 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u86 Z281 86),Z4018,Z7774,(R u86 Z281 86)⟩,⟨Z1274,(R Z4988 u76 76),Z1274,Z1274⟩,⟨(R Z2319 u46 46),(R (R Z6003 u40 40) u104 104),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3136 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4358,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5147,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2535 113),(R (R Z6466 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7191 u82 82) u94 94),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4576,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1826,(R Z5523 u26 26),Z1826,Z1826⟩,⟨(R u113 Z2733 113),(R Z6731 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3543,Z7330,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R (R Z7653 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),Z4858,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2108 u42 42),Z5727,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R (R Z2991 u26 26) u42 42) u60 60),(R Z6901 u82 82),(R (R (R Z2991 u26 26) u42 42) u60 60),(R (R (R Z2991 u26 26) u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4079 u76 76),(R Z7811 u108 108),(R u15 Z317 15)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5016 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z6102 u82 82),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨Z3195,Z7058,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z531 15),Z4422,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u88 Z1649 88),Z5180,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2551 49),Z6548,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3372,(R Z7235 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z746 79),Z4676,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1867 u104 104),(R Z5547 u26 26),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2781,(R Z6755 u82 82),Z2781,Z2781⟩,⟨Z3613,Z7359,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R Z7434 u94 94),(R u65 Z20 65)⟩,⟨(R u15 Z768 15),(R Z4741 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1918,Z5599,Z1918,Z1918⟩,⟨(R u127 Z2834 127),(R (R Z6811 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z194,Z3855,(R Z7706 u94 94),Z194⟩,⟨(R Z1153 u24 24),(R Z4918 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2192,Z5767,Z2192,Z2192⟩,⟨(R u63 Z3036 63),(R Z6966 u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4134 u26 26),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1394,Z5096,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6210 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),Z7131,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4517,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 Z1753 106),Z5445,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2633 113),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,(R Z7259 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3699,(R (R Z7571 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z917,Z4803,Z917,Z917⟩,⟨Z1957,Z5658,Z1957,Z1957⟩,⟨(R (R Z2885 u24 24) u40 40),Z6840,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z249,Z3990,(R Z7743 u108 108),Z249⟩,⟨Z1235,(R (R Z4970 u26 26) u76 76),Z1235,Z1235⟩,⟨Z2249,(R Z5964 u82 82),Z2249,Z2249⟩,⟨(R u124 Z3110 124),(R Z6996 u108 108),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4186,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1492,Z5128,Z1492,Z1492⟩,⟨(R u49 Z2522 49),Z6346,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3261 127),(R Z7173 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4541,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1801,Z5485,Z1801,Z1801⟩,⟨(R u124 Z2687 124),Z6713,(R u124 Z2687 124),(R u124 Z2687 124)⟩,⟨Z3508,(R Z7291 u82 82),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7634 u94 94),Z88⟩,⟨(R u20 Z980 20),Z4830,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2022,Z5711,Z2022,Z2022⟩,⟨(R u113 Z2947 113),(R (R Z6868 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z289 86),Z4038,(R (R Z7780 u40 40) u104 104),(R u86 Z289 86)⟩,⟨Z1285,(R Z4993 u76 76),Z1285,Z1285⟩,⟨(R u110 Z2328 110),(R Z6012 u108 108),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3152 127),(R Z7029 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4377 u26 26),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5153,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2539 113),(R Z6497 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3317,(R Z7199 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z730 15),Z4588,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1833,(R Z5531 u26 26),Z1833,Z1833⟩,⟨(R u113 Z2744 113),Z6739,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3560,(R (R Z7336 u40 40) u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z141,Z3816,(R (R Z7667 u40 40) u104 104),Z141⟩,⟨(R u86 Z1053 86),Z4867,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u106 Z2115 106),Z5738,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2997 106),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4088 u76 76),(R (R (R Z7824 u40 40) u104 104) u108 108),(R u79 Z331 79)⟩,⟨Z1363,(R Z5021 u76 76),Z1363,Z1363⟩,⟨(R u110 Z2384 110),Z6138,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R Z3201 u46 46),(R (R Z7075 u40 40) u104 104),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z556 79),Z4454,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5418 u26 26),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2572 113),Z6566,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,(R (R Z7239 u82 82) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z750 79),Z4692,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,(R Z5553 u26 26),Z1871,Z1871⟩,⟨Z2790,(R Z6762 u82 82),Z2790,Z2790⟩,⟨Z3617,(R (R Z7370 u40 40) u104 104),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R Z7442 u94 94),(R u65 Z24 65)⟩,⟨(R u79 Z793 79),(R Z4748 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1923,Z5605,Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z6819,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3873,(R (R (R Z7716 u40 40) u94 94) u104 104),(R u1 Z213 1)⟩,⟨(R u88 Z1161 88),(R Z4954 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2199,Z5785,Z2199,Z2199⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6975 u40 40) u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4148,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u20 Z1411 20),(R Z5103 u26 26),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R (R Z2475 u40 40) u46 46),(R (R Z6215 u82 82) u108 108),(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨(R u127 Z3249 127),(R (R Z7138 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4521,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,Z5458,Z1765,Z1765⟩,⟨Z2645,(R (R Z6644 u40 40) u104 104),Z2645,Z2645⟩,⟨Z3460,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R Z7592 u108 108),(R u1 Z41 1)⟩,⟨Z960,Z4810,Z960,Z960⟩,⟨(R u110 Z1968 110),Z5663,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u88 Z2898 88),Z6846,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z262,Z3998,(R (R Z7752 u40 40) u104 104),Z262⟩,⟨(R Z1257 u26 26),(R (R Z4976 u26 26) u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2264 u42 42),Z5982,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u124 Z3119 124),Z7001,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u65 Z450 65),Z4326,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1496 u94 94),Z5135,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2527 113),Z6412,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),(R Z7178 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z697 u46 46),Z4550,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1813,(R Z5510 u26 26),Z1813,Z1813⟩,⟨(R u49 Z2706 49),Z6721,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,(R (R Z7300 u40 40) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,(R (R Z7638 u94 94) u108 108),(R u1 Z103 1)⟩,⟨(R u20 Z990 20),Z4848,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2028 u104 104),Z5716,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),Z6881,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z295,(R Z4052 u76 76),(R Z7789 u108 108),Z295⟩,⟨Z1318,(R Z5003 u76 76),Z1318,Z1318⟩,⟨Z2339,Z6028,Z2339,Z2339⟩,⟨(R u127 Z3163 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4385 u26 26),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5159,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6522 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3323,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z737 15),Z4608,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1843 u40 40),(R Z5536 u26 26),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2755,Z6745,Z2755,Z2755⟩,⟨Z3577,(R Z7343 u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z159,Z3827,(R (R Z7672 u40 40) u104 104),Z159⟩,⟨Z1064,Z4877,Z1064,Z1064⟩,⟨(R u110 (R u106 Z2168 106) 110),Z5743,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u124 (R u106 Z3003 106) 124),Z6917,(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4100 u76 76),(R (R Z7831 u40 40) u104 104),(R u79 Z341 79)⟩,⟨Z1370,(R Z5026 u76 76),Z1370,Z1370⟩,⟨(R u110 Z2388 110),Z6148,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u110 Z3209 110),(R (R Z7100 u40 40) u104 104),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z580,Z4472,Z580,Z580⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5422 u26 26),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,(R (R Z6576 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3395,(R (R Z7245 u82 82) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z755 79),Z4710,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1894,(R Z5558 u26 26),Z1894,Z1894⟩,⟨(R u86 Z2797 86),(R (R Z6772 u40 40) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3632,(R (R Z7377 u40 40) u104 104),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R Z7389 u108 108),(R u1 Z5 1)⟩,⟨(R u15 Z761 15),Z4728,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1901,(R Z5581 u26 26),Z1901,Z1901⟩,⟨(R u63 Z2808 63),(R Z6782 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z180,Z3832,(R Z7691 u94 94),Z180⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4908 u76 76),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u110 (R u106 Z2179 106) 110),Z5751,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3009,Z6924,Z3009,Z3009⟩⟩,⟨⟨Z353,(R Z4110 u76 76),Z353,Z353⟩,⟨Z1382,(R Z5046 u76 76),Z1382,Z1382⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z6186 u82 82),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R Z3225 u94 94),(R Z7119 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z587,Z4494,Z587,Z587⟩,⟨(R Z1733 u42 42),(R Z5428 u26 26),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2610 49),Z6618,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,(R Z7251 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R (R (R Z7469 u40 40) u104 104) u108 108),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4758,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1943,Z5621,Z1943,Z1943⟩,⟨Z2859,(R Z6829 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R (R Z7734 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4962 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2230,Z5857,Z2230,Z2230⟩,⟨(R u127 Z3061 127),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4166,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5112 u26 26),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6244,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3254 127),(R (R Z7152 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4532,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1788,Z5464,Z1788,Z1788⟩,⟨(R u20 Z2666 20),(R (R Z6651 u40 40) u104 104),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3467,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3730,(R (R Z7612 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R Z4817 u26 26),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1990,Z5679,Z1990,Z1990⟩,⟨(R u49 Z2920 49),Z6860,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z273 u22 22),Z4008,(R Z7761 u108 108),(R Z273 u22 22)⟩,⟨Z1265,(R Z4982 u76 76),Z1265,Z1265⟩,⟨(R Z2316 u46 46),Z5996,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3124,(R Z7011 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z470,Z4350,Z470,Z470⟩,⟨Z1510,Z5143,Z1510,Z1510⟩,⟨(R u113 Z2532 113),Z6438,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R Z7185 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u110 Z710 110),Z4560,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1820,(R Z5520 u26 26),Z1820,Z1820⟩,⟨(R u113 Z2727 113),(R Z6726 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3536,Z7322,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,Z7649,(R u65 Z118 65)⟩,⟨Z1038,Z4854,Z1038,Z1038⟩,⟨(R Z2104 u42 42),Z5722,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R (R Z2988 u26 26) u42 42) u60 60),Z6891,(R (R (R Z2988 u26 26) u42 42) u60 60),(R (R (R Z2988 u26 26) u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4076 u76 76),(R (R Z7802 u40 40) u104 104),(R u15 Z309 15)⟩,⟨(R Z1337 u94 94),(R Z5009 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u110 Z2377 110),(R (R Z6075 u40 40) u104 104),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3177,(R Z7047 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z517 15),(R Z4408 u26 26),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1629,Z5169,Z1629,Z1629⟩,⟨(R u49 Z2548 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z743 79),Z4636,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1860,(R Z5542 u26 26),Z1860,Z1860⟩,⟨(R Z2777 u22 22),(R Z6752 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3598,(R Z7351 u94 94),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R (R Z7416 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z765 15),(R Z4738 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1912,Z5588,Z1912,Z1912⟩,⟨(R u63 Z2821 63),Z6792,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3848,(R (R (R Z7698 u40 40) u94 94) u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨Z1142,(R Z4912 u76 76),Z1142,Z1142⟩,⟨(R (R u106 Z2186 106) u108 108),Z5758,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3030 63),(R Z6935 u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4120 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1390,(R Z5088 u26 26),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7127 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z591,Z4510,Z591,Z591⟩,⟨(R Z1737 u42 42),Z5439,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2623 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3434,(R Z7256 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R Z7481 u108 108),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4799 u26 26),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5653,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6836 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3959,Z7740,(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z4967 u26 26) u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2240 u108 108),Z5960,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3101 124),Z6992,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4176,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,Z5119,Z1471,Z1471⟩,⟨(R u49 Z2515 49),Z6310,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),(R (R Z7157 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z679,Z4536,Z679,Z679⟩,⟨Z1798,Z5472,Z1798,Z1798⟩,⟨(R u124 Z2681 124),Z6669,(R u124 Z2681 124),(R u124 Z2681 124)⟩,⟨Z3493,(R (R Z7284 u82 82) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,(R (R Z7617 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u20 Z974 20),(R Z4823 u26 26),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2015,Z5706,Z2015,Z2015⟩,⟨(R u49 Z2932 49),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z283 86),Z4028,Z7775,(R u86 Z283 86)⟩,⟨Z1280,(R Z4990 u76 76),Z1280,Z1280⟩,⟨Z2321,(R (R Z6004 u40 40) u104 104),Z2321,Z2321⟩,⟨(R u63 Z3138 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4366,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5148,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2536 113),(R (R Z6467 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7192 u82 82),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4577,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1827,(R Z5526 u26 26),Z1827,Z1827⟩,⟨(R u113 Z2738 113),Z6732,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3553,Z7331,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,Z7654,(R u65 Z129 65)⟩,⟨Z1049,Z4859,Z1049,Z1049⟩,⟨(R u106 Z2110 106),Z5728,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u124 Z2992 124),(R (R Z6906 u82 82) u94 94),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4080 u76 76),(R (R (R Z7818 u40 40) u104 104) u108 108),(R u15 Z318 15)⟩,⟨Z1341,(R Z5017 u76 76),Z1341,Z1341⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z6103 u82 82),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R Z3198 u46 46),(R (R Z7061 u40 40) u104 104),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z550 79),Z4426,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u88 Z1650 88),Z5187,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2568 113),(R Z6552 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3375,(R Z7236 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z747 79),Z4680,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1868 u108 108),(R Z5548 u26 26),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u86 Z2783 86),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3614,Z7360,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R Z7436 u94 94),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),(R Z4742 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1919,Z5602,Z1919,Z1919⟩,⟨(R u127 Z2837 127),Z6816,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3861,(R (R (R Z7712 u40 40) u94 94) u104 104),(R u1 Z199 1)⟩,⟨(R Z1154 u24 24),(R Z4920 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2193,Z5778,Z2193,Z2193⟩,⟨(R u63 Z3037 63),Z6972,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4138,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u20 Z1399 20),Z5098,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6211 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3244 63),(R Z7132 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4518,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z1755 106),Z5450,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2634 113),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3455,(R (R Z7260 u82 82) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,(R (R (R Z7581 u40 40) u94 94) u104 104),(R u1 Z38 1)⟩,⟨(R u20 Z922 20),Z4804,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u110 Z1958 110),Z5659,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z2886,(R (R Z6841 u40 40) u104 104),Z2886,Z2886⟩⟩,⟨⟨Z251,(R Z3993 u26 26),(R (R Z7748 u40 40) u104 104),Z251⟩,⟨Z1247,(R (R Z4971 u26 26) u76 76),Z1247,Z1247⟩,⟨Z2251,Z5968,Z2251,Z2251⟩,⟨(R u124 Z3112 124),Z6998,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4314 u26 26),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1493,Z5129,Z1493,Z1493⟩,⟨(R u49 Z2524 49),Z6402,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R Z7175 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4542,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1808,Z5496,Z1808,Z1808⟩,⟨(R u124 Z2690 124),(R Z6714 u82 82),(R u124 Z2690 124),(R u124 Z2690 124)⟩,⟨Z3510,(R Z7296 u94 94),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R Z7635 u94 94),(R u1 Z90 1)⟩,⟨(R u20 Z984 20),Z4833,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z2024 u104 104),Z5712,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),Z6872,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z290 86),Z4046,(R (R Z7781 u40 40) u104 104),(R u86 Z290 86)⟩,⟨Z1286,(R Z4999 u76 76),Z1286,Z1286⟩,⟨(R u110 Z2329 110),Z6018,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3153 127),(R Z7030 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4378 u26 26),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5154,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,(R Z7200 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),Z4600,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1834,(R Z5532 u26 26),Z1834,Z1834⟩,⟨(R u113 Z2745 113),(R (R Z6741 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3561,(R Z7338 u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3817,(R (R (R Z7668 u40 40) u104 104) u108 108),(R u20 Z147 20)⟩,⟨(R u86 Z1057 86),Z4870,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2116 106),Z5739,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2998,(R Z6911 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z334 79),(R Z4090 u76 76),(R (R (R Z7825 u40 40) u104 104) u108 108),(R u79 Z334 79)⟩,⟨Z1364,(R Z5023 u76 76),Z1364,Z1364⟩,⟨(R u110 (R u106 Z2385 106) 110),(R (R Z6143 u40 40) u104 104),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R Z3202 u46 46),Z7079,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u79 Z557 79),Z4458,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5419 u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2573 113),Z6568,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3392,(R (R Z7240 u82 82) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z751 79),Z4696,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1873,(R Z5554 u26 26),Z1873,Z1873⟩,⟨(R u86 Z2792 86),(R Z6763 u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3618,Z7371,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R Z7443 u94 94),(R u65 Z25 65)⟩,⟨(R u79 Z794 79),(R Z4750 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1924,Z5607,Z1924,Z1924⟩,⟨(R u127 Z2849 127),(R (R Z6822 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3874,(R (R (R Z7717 u40 40) u94 94) u104 104),(R u65 Z221 65)⟩,⟨(R u88 Z1162 88),(R Z4955 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2210,Z5787,Z2210,Z2210⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6980,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4152,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1421,(R Z5104 u26 26),Z1421,Z1421⟩,⟨(R (R Z2476 u40 40) u46 46),(R Z6222 u82 82),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨(R u127 Z3250 127),Z7139,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4522,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1770,Z5459,Z1770,Z1770⟩,⟨Z2647,(R (R Z6646 u40 40) u104 104),Z2647,Z2647⟩,⟨Z3462,(R Z7266 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,Z7594,(R u1 Z42 1)⟩,⟨Z961,Z4812,Z961,Z961⟩,⟨Z1969,Z5666,Z1969,Z1969⟩,⟨(R u88 Z2900 88),Z6847,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z268 u22 22),Z4002,(R (R Z7753 u40 40) u104 104),(R Z268 u22 22)⟩,⟨(R Z1259 u26 26),(R (R Z4978 u26 26) u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2265 u42 42) u60 60),(R Z5986 u94 94),(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R u124 (R Z3120 u108 108) 124),(R (R Z7002 u40 40) u104 104),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4328,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1497 u94 94),Z5138,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2528 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),(R Z7180 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z702,Z4551,Z702,Z702⟩,⟨Z1814,(R Z5511 u26 26),Z1814,Z1814⟩,⟨(R u49 Z2707 49),Z6722,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3521,Z7304,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R Z7641 u94 94),(R u1 Z104 1)⟩,⟨(R (R u20 Z995 20) u24 24),Z4849,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2029,Z5717,Z2029,Z2029⟩,⟨(R u113 Z2958 113),Z6882,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z300,(R Z4062 u76 76),Z7796,Z300⟩,⟨Z1324,(R Z5004 u76 76),Z1324,Z1324⟩,⟨Z2341,(R Z6035 u82 82),Z2341,Z2341⟩,⟨(R u127 Z3164 127),(R Z7043 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4387 u26 26),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5160,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6530 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,(R Z7221 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z738 15),Z4618,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1844 u40 40),(R Z5537 u26 26),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2764,Z6746,Z2764,Z2764⟩,⟨Z3578,(R Z7345 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3828,Z7685,(R u20 Z160 20)⟩,⟨Z1065,Z4882,Z1065,Z1065⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5744,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u124 Z3004 124),Z6919,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4104 u76 76),(R (R Z7832 u40 40) u104 104),(R u79 Z343 79)⟩,⟨Z1371,(R Z5028 u76 76),Z1371,Z1371⟩,⟨(R u110 Z2389 110),Z6158,(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u110 Z3211 110),Z7101,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z581,Z4474,Z581,Z581⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5423 u26 26),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),Z6590,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,(R (R Z7246 u82 82) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z757 79),Z4712,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1896,(R Z5574 u26 26),Z1896,Z1896⟩,⟨(R u86 Z2798 86),(R Z6774 u108 108),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3633,(R (R (R Z7378 u40 40) u104 104) u108 108),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,Z7395,(R u1 Z6 1)⟩,⟨(R u15 Z762 15),(R Z4733 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1906,(R Z5583 u26 26),Z1906,Z1906⟩,⟨(R u63 Z2811 63),Z6783,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3842,(R Z7694 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4909 u76 76),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z5753,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u106 Z3010 106),(R (R Z6925 u40 40) u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z354,(R Z4111 u76 76),Z354,Z354⟩,⟨Z1387,(R Z5051 u76 76),Z1387,Z1387⟩,⟨(R u110 Z2398 110),(R Z6194 u82 82),(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨(R u63 Z3232 63),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z588,Z4498,Z588,Z588⟩,⟨(R Z1734 u42 42),(R Z5430 u26 26),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2619,Z6622,Z2619,Z2619⟩,⟨Z3418,(R (R Z7252 u82 82) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R (R Z7471 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4759,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5622,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z2860,(R Z6831 u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z233 65),Z3881,Z7735,(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4963 u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2236 u108 108),Z5859,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3062 127),(R Z6986 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4168,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1447,(R Z5114 u26 26),Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R (R Z6266 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),(R (R (R Z7153 u40 40) u104 104) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4533,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1789,Z5468,Z1789,Z1789⟩,⟨(R Z2668 u60 60),(R (R Z6652 u40 40) u104 104),(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3488,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3732,(R (R (R Z7613 u40 40) u104 104) u108 108),(R u65 Z63 65)⟩,⟨Z969,(R Z4820 u26 26),Z969,Z969⟩,⟨(R Z1998 u40 40),Z5686,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2921 49),Z6861,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z276 86),Z4012,(R Z7762 u108 108),(R u86 Z276 86)⟩,⟨Z1268,(R Z4983 u76 76),Z1268,Z1268⟩,⟨(R Z2317 u46 46),Z5998,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3127 63),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4354,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1516,Z5144,Z1516,Z1516⟩,⟨(R u113 Z2533 113),Z6446,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),(R Z7186 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u110 Z712 110),Z4568,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1821,(R Z5521 u26 26),Z1821,Z1821⟩,⟨(R u113 Z2731 113),Z6728,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3540,Z7324,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,Z7650,(R u65 Z126 65)⟩,⟨(R Z1045 u22 22),Z4855,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2105 u42 42),Z5724,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R (R Z2989 u26 26) u42 42) u60 60),Z6893,(R (R (R Z2989 u26 26) u42 42) u60 60),(R (R (R Z2989 u26 26) u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4077 u76 76),Z7806,(R u15 Z314 15)⟩,⟨(R Z1338 u82 82),(R Z5011 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u110 Z2378 110),(R (R Z6076 u40 40) u104 104),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3182,(R (R Z7048 u82 82) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z518 15),(R Z4410 u26 26),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1630 u24 24),Z5171,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2549 49),Z6545,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,(R Z7232 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z744 79),Z4638,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5543 u26 26),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2778 u22 22),(R (R Z6753 u82 82) u94 94),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3601,(R Z7352 u94 94),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R Z7423 u94 94),(R u1 Z18 1)⟩,⟨(R u15 Z766 15),(R Z4739 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1913,Z5589,Z1913,Z1913⟩,⟨(R u63 Z2824 63),(R Z6807 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3849,(R Z7704 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1150 u24 24),(R Z4915 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2189,Z5760,Z2189,Z2189⟩,⟨(R u63 Z3031 63),Z6962,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4130,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1392,Z5089,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),Z7128,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z618,Z4514,Z618,Z618⟩,⟨(R u106 Z1749 106),Z5440,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2624 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3437,(R Z7257 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3688,(R Z7567 u94 94),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),Z4800,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u110 Z1955 110),Z5654,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6838 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z244,(R Z3976 u76 76),(R (R Z7741 u40 40) u104 104),Z244⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4968 u26 26) u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2241,(R Z5962 u82 82),Z2241,Z2241⟩,⟨(R u124 Z3106 124),(R (R Z6994 u40 40) u104 104),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4178,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1490,Z5122,Z1490,Z1490⟩,⟨(R u49 Z2518 49),(R (R Z6323 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),(R Z7164 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z683,Z4538,Z683,Z683⟩,⟨Z1799,Z5478,Z1799,Z1799⟩,⟨(R u124 Z2684 124),(R Z6678 u108 108),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3495,(R (R Z7285 u82 82) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,Z7621,(R u65 Z70 65)⟩,⟨(R u20 Z978 20),(R Z4825 u26 26),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2016,Z5708,Z2016,Z2016⟩,⟨(R u113 Z2940 113),(R (R Z6866 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4034,(R (R (R Z7777 u40 40) u104 104) u108 108),(R u86 Z285 86)⟩,⟨Z1282,(R Z4991 u76 76),Z1282,Z1282⟩,⟨(R u110 Z2326 110),Z6007,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3140 63),(R Z7022 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4370 u26 26),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5149,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),(R (R Z6468 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),(R Z7194 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4579,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1828,(R Z5528 u26 26),Z1828,Z1828⟩,⟨(R u113 Z2739 113),(R Z6737 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3557,(R Z7332 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R (R Z7660 u40 40) u104 104),(R u65 Z130 65)⟩,⟨(R u86 Z1051 86),Z4864,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 Z2112 106),Z5729,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u124 (R u106 Z2994 106) 124),(R Z6907 u82 82),(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4084 u76 76),(R (R Z7820 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1343,(R Z5018 u76 76),Z1343,Z1343⟩,⟨(R u110 Z2382 110),Z6118,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3199,Z7065,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z551 79),Z4448,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1655 u94 94),Z5189,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2569 113),Z6558,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3376,(R Z7237 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z748 79),Z4684,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5550 u26 26),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u86 Z2788 86),(R (R Z6759 u82 82) u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3615,Z7361,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R (R (R Z7437 u40 40) u94 94) u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z787 79),(R Z4746 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1920,Z5603,Z1920,Z1920⟩,⟨(R u127 Z2840 127),Z6817,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R u1 Z200 1)⟩,⟨(R u88 Z1156 88),(R (R Z4952 u26 26) u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2197,Z5780,Z2197,Z2197⟩,⟨(R Z3042 u60 60),Z6973,(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨(R u88 Z391 88),Z4142,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1400,Z5099,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),Z7134,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4519,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u106 Z1756 106),Z5454,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2635 113),(R (R Z6642 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,(R Z7263 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3704,(R (R Z7583 u94 94) u108 108),(R u1 Z39 1)⟩,⟨Z934,Z4807,Z934,Z934⟩,⟨(R u110 Z1959 110),Z5660,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u88 Z2889 88),(R Z6843 u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z258,(R Z3994 u26 26),(R (R (R Z7749 u40 40) u104 104) u108 108),Z258⟩,⟨Z1248,(R (R Z4973 u26 26) u76 76),Z1248,Z1248⟩,⟨Z2260,Z5970,Z2260,Z2260⟩,⟨(R u124 Z3115 124),Z6999,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4318,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1494 u94 94),Z5130,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2525 113),(R Z6406 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),(R Z7176 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z695 u46 46),Z4544,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1809,Z5503,Z1809,Z1809⟩,⟨(R Z2696 u84 84),Z6715,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3512,Z7297,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R (R (R Z7636 u40 40) u94 94) u104 104),(R u1 Z91 1)⟩,⟨(R u20 Z985 20),Z4838,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z2025 u104 104),Z5713,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6876 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z292 86),Z4048,Z7785,(R u86 Z292 86)⟩,⟨Z1287,(R Z5001 u76 76),Z1287,Z1287⟩,⟨(R u110 Z2330 110),Z6022,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3154 127),(R Z7037 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z502,(R Z4379 u26 26),Z502,Z502⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5156,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2541,Z2541⟩,⟨Z3320,(R Z7215 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z732 15),Z4604,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1838,(R Z5533 u26 26),Z1838,Z1838⟩,⟨Z2750,Z6742,Z2750,Z2750⟩,⟨Z3572,Z7340,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3823,(R (R Z7670 u40 40) u104 104),(R u20 Z153 20)⟩,⟨(R u86 Z1058 86),Z4872,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2135,Z5740,Z2135,Z2135⟩,⟨(R u106 Z3001 106),(R (R Z6912 u82 82) u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4092 u76 76),(R (R (R Z7826 u40 40) u104 104) u108 108),(R u79 Z335 79)⟩,⟨Z1366,(R Z5024 u76 76),Z1366,Z1366⟩,⟨(R u110 (R u106 Z2386 106) 110),(R (R Z6144 u40 40) u104 104),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R Z3203 u46 46),Z7098,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R Z562 u76 76),Z4466,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5420 u26 26),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),(R (R Z6574 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3393,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z752 79),Z4700,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1880,(R Z5555 u26 26),Z1880,Z1880⟩,⟨(R u86 Z2794 86),Z6767,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3619,Z7375,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,(R (R Z7446 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R Z810 u76 76),(R Z4754 u26 26),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1930,Z5611,Z1930,Z1930⟩,⟨(R u127 Z2850 127),(R Z6824 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3875,(R (R Z7724 u94 94) u108 108),(R u65 Z225 65)⟩,⟨Z1167,(R Z4956 u76 76),Z1167,Z1167⟩,⟨Z2211,Z5803,Z2211,Z2211⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6982 u94 94),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z406,Z4154,Z406,Z406⟩,⟨(R u124 Z1424 124),(R Z5105 u26 26),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2477 u46 46),(R Z6227 u82 82),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u127 Z3251 127),Z7143,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4524,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1783,Z5460,Z1783,Z1783⟩,⟨(R u20 Z2654 20),(R (R Z6647 u40 40) u104 104),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3463,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3725,Z7597,(R u1 Z43 1)⟩,⟨(R Z964 u84 84),(R Z4813 u26 26),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1973 u104 104),Z5671,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u88 Z2903 88),(R (R Z6849 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z270 u22 22),Z4005,Z7757,(R Z270 u22 22)⟩,⟨(R Z1260 u26 26),(R Z4979 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2266 u42 42) u60 60),Z5990,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u124 (R Z3121 u108 108) 124),Z7007,(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨Z455,Z4332,Z455,Z455⟩,⟨Z1499,Z5139,Z1499,Z1499⟩,⟨(R u113 Z2529 113),Z6426,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u110 Z704 110),Z4552,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1815,(R Z5512 u26 26),Z1815,Z1815⟩,⟨(R u49 Z2712 49),Z6723,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3522,Z7305,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,Z7644,(R u65 Z115 65)⟩,⟨(R (R u20 Z996 20) u24 24),Z4850,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z2083,Z5719,Z2083,Z2083⟩,⟨Z2961,Z6883,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z302 15),(R Z4064 u76 76),(R (R (R Z7798 u40 40) u104 104) u108 108),(R u15 Z302 15)⟩,⟨Z1330,(R Z5006 u76 76),Z1330,Z1330⟩,⟨Z2347,Z6062,Z2347,Z2347⟩,⟨(R u127 Z3165 127),(R Z7044 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4388 u26 26),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1606,Z5161,Z1606,Z1606⟩,⟨(R u49 Z2545 49),Z6536,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3325,(R (R Z7227 u82 82) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z739 15),Z4620,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1847,(R Z5538 u26 26),Z1847,Z1847⟩,⟨Z2767,(R Z6748 u82 82),Z2767,Z2767⟩,⟨Z3589,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3829,(R Z7688 u94 94),(R u20 Z161 20)⟩,⟨Z1075,Z4902,Z1075,Z1075⟩,⟨(R u106 Z2170 106),Z5746,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u124 (R u106 Z3005 106) 124),Z6920,(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4106 u76 76),(R Z7835 u108 108),(R u79 Z344 79)⟩,⟨Z1375,(R Z5030 u76 76),Z1375,Z1375⟩,⟨(R u110 Z2390 110),Z6166,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3214,(R Z7107 u94 94),Z3214,Z3214⟩⟩,⟨⟨Z583,Z4478,Z583,Z583⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5425 u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z6602 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,(R (R Z7247 u82 82) u94 94),Z3399,Z3399⟩⟩,⟨⟨Z758,Z4718,Z758,Z758⟩,⟨Z1897,(R Z5576 u26 26),Z1897,Z1897⟩,⟨(R u86 Z2799 86),Z6776,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3635,(R (R Z7380 u40 40) u104 104),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35171 ok35171)
