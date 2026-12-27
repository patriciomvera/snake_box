import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s29835 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 113263120072776) (lf 15100813469) (lf 15100813469)) (node (lf 102158438020456222141603906) (lf 7305793433487435923464) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121131109) (lf 8707908131370195288106) (lf 8121131109) (lf 8121131109))) (node (node (lf 9740205143287027277828) (lf 1597516) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 130853629116558) (lf 8265096218100487585864) (lf 130853629116558) (lf 130853629116558)) (node (lf 9224371956933029609626) (lf 97865930522636) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980484317) (lf 108863999754296) (lf 16980484317) (lf 16980484317))) (node (node (lf 79724190736521) (lf 109960827043856) (lf 79724190736521) (lf 79724190736521)) (node (lf 16845856947) (lf 1062926485121916940) (lf 16845856947) (lf 16845856947)) (node (lf 1892581) (lf 7453286327881157722132) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 129757136912476) (lf 3490073) (lf 3490073))) (node (node (lf 6107389979) (lf 10469605404) (lf 6107389979) (lf 6107389979)) (node (lf 1477237857281687620) (lf 990907373118521426) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7315742795) (lf 8560118002699601379364) (lf 7315742795) (lf 7315742795)) (lf 3424585))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 125355399856260) (lf 117661569302606) (lf 125355399856260) (lf 125355399856260)) (node (lf 64327672045651) (lf 9127755784) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 107759924707376) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624254603) (lf 16643981347) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 1135024762163740748) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057741) (lf 8707745985290935238668) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056439) (lf 1062950674914705464) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 8043708236831480463376) (lf 12013707411) (lf 12013707411)) (node (lf 2105505) (lf 9932890132) (lf 2105505) (lf 2105505)) (node (lf 7315726437) (lf 108861583835156) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 10478164982626875818004) (lf 963856087936237596) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 58829040082955) (lf 7231754255613330292744) (lf 58829040082955) (lf 58829040082955)) (node (lf 68727060930637) (lf 8707773020082839044132) (lf 68727060930637) (lf 68727060930637)) (lf 3195219))) (node (node (node (lf 10000343173) (lf 1116982327450206224) (lf 10000343173) (lf 10000343173)) (node (lf 15637733513) (lf 14630649946) (lf 15637733513) (lf 15637733513)) (node (lf 117112082825364) (lf 8559955859918876213260) (lf 117112082825364) (lf 117112082825364)) (node (lf 1153058410315186360) (lf 127551134302256) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 86321394720901) (lf 1116999922454822970) (lf 86321394720901) (lf 86321394720901)) (node (lf 93696104730989123407855638) (lf 8265123246295321624660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218653) (lf 8560280119092047478796) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249018081) (lf 8560280149878373056580) (lf 17249018081) (lf 17249018081))) (node (node (lf 85771907383428) (lf 12482723864) (lf 85771907383428) (lf 85771907383428)) (node (lf 125908377215173) (lf 11409285162) (lf 125908377215173) (lf 125908377215173)) (node (lf 1062977070777794724) (lf 990873289667346452) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3178801)) (node (node (lf 14832345237) (lf 8265123215508996046876) (lf 14832345237) (lf 14832345237)) (node (lf 51132458688525) (lf 8707529810309797806088) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 8707745999584586399782) (lf 7584210991) (lf 7584210991)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 954870333855924252) (lf 11208302727) (lf 11208302727)) (node (lf 129205167055019) (lf 1008906378532192310) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133398278219) (lf 8560036924712169029644) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 8117477217419641045042) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892706443) (lf 136350381572208) (lf 13892706443) (lf 13892706443)) (node (lf 3825655833) (lf 14966390792) (lf 3825655833) (lf 3825655833)) (node (lf 1585337444088922204) (lf 7231871355800711905300) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3293449) (lf 1044943972986585158) (lf 3293449) (lf 3293449))) (node (node (lf 14429905047) (lf 119852807847960) (lf 14429905047) (lf 14429905047)) (node (lf 98531217785703672605851654) (lf 13153894463) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 990882084149395492) (lf 66527500755017) (lf 66527500755017)) (lf 3506491)) (node (node (lf 1269911) (lf 113261912113206) (lf 1269911) (lf 1269911)) (node (lf 13893165199) (lf 93467615510536) (lf 13893165199) (lf 13893165199)) (node (lf 1990771) (lf 101166478721066) (lf 1990771) (lf 1990771)) (lf 3309929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 13422690376) (lf 1335331) (lf 1335331)) (node (lf 133605092925651) (lf 8707745983091911983112) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676557187077582389332) (lf 11945787440) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13490004101) (lf 14227767363) (lf 13490004101) (lf 13490004101)) (node (lf 167133284016174) (lf 9298276015816687157320) (lf 167133284016174) (lf 167133284016174)) (node (lf 53332555817037) (lf 7231952416195958210572) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056863) (lf 8560199078488010473528) (lf 1056863) (lf 1056863))) (node (node (lf 9731940489) (lf 117657408552976) (lf 9731940489) (lf 9731940489)) (node (lf 138001260109979) (lf 1004393986301149204) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876131) (lf 101165002326036) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 15838642284) (lf 3391773) (lf 3391773))) (node (node (lf 12550643867) (lf 119857237147676) (lf 12550643867) (lf 12550643867)) (node (lf 13490512069) (lf 14967079004) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 107763145932836) (lf 16040960235) (lf 16040960235)) (lf 3244363))) (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 138552290541646) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 64327135158293) (lf 8707908112678497615880) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 13556596784) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13624369291) (lf 16912449571) (lf 13624369291) (lf 13624369291)) (node (lf 3422855189) (lf 1135026961187029068) (lf 3422855189) (lf 3422855189)) (node (lf 51132995575837) (lf 8707754992490189996044) (lf 51132995575837) (lf 51132995575837)) (node (lf 1958111) (lf 891820486144081988) (lf 1958111) (lf 1958111))) (node (node (lf 12013756563) (lf 963849492611383312) (lf 12013756563) (lf 12013756563)) (node (lf 614467) (lf 1062930883168428052) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 111060607123476) (lf 7852630117) (lf 7852630117)) (lf 3211559)) (node (node (lf 86322065875085) (lf 1116978477548535836) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233316286277107722) (lf 8707493781512778776584) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788193594314408012) (lf 11006804004) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3342675))) (node (node (node (lf 11074117765) (lf 1597464) (lf 11074117765) (lf 11074117765)) (node (lf 15637880969) (lf 136354475212896) (lf 15637880969) (lf 15637880969)) (node (lf 12618104422856248672278) (lf 6272631652368769122316) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140754200363192) (lf 8560118010396182773810) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 85771571798154) (lf 138546787221539) (lf 85771571798154) (lf 85771571798154)) (node (lf 135802102669491) (lf 981902374027870294) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135030266232520860) (lf 1044912087149379596) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3187075) (lf 1044942873474957380) (lf 3187075) (lf 3187075))) (node (node (lf 954848892909928580) (lf 14227767320) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 954873085387358340) (lf 122609103093808) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040927463) (lf 7305658340891777351716) (lf 16040927463) (lf 16040927463)) (lf 3326257)) (node (node (lf 270359) (lf 102266258800686) (lf 270359) (lf 270359)) (node (lf 59928551661581) (lf 90169080578056) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 8707755006783841157158) (lf 16040911055) (lf 16040911055)) (lf 3473761))) (node (node (node (lf 11208417415) (lf 1116999920441557020) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578863022218) (lf 9298086854736732602422) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 67626072629275) (lf 8560054939110678544396) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732084845) (lf 127555295051826) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1187857) (lf 927820693310210064) (lf 1187857) (lf 1187857)) (node (lf 1515703) (lf 1062924286098661384) (lf 1515703) (lf 1515703)) (node (lf 1585337444088922144) (lf 828743699055116308) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3244301) (lf 129755928952906) (lf 3244301) (lf 3244301))) (node (node (lf 84626873552489231146975240) (lf 1135020364117164056) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 113812943986823) (lf 122608700784708) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196226605860044900) (lf 7305712384087305895972) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195205)) (node (node (lf 1826967) (lf 123157516910646) (lf 1826967) (lf 1826967)) (node (lf 13893181585) (lf 9127198728) (lf 13893181585) (lf 13893181585)) (node (lf 8255332403) (lf 107763548586026) (lf 8255332403) (lf 8255332403)) (lf 3260781)))) (node (node (node (node (lf 1335429) (lf 3244411) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 14227767372) (lf 417827) (lf 417827)) (node (lf 133605361377491) (lf 891787500795248648) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896951) (lf 12348489776) (lf 7986896951) (lf 7986896951))) (node (node (lf 2885787659) (lf 15033172003) (lf 2885787659) (lf 2885787659)) (node (lf 3959873587) (lf 1135020364117164108) (lf 3959873587) (lf 3959873587)) (node (lf 68725718605909) (lf 8560117989505461846028) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 127555697705016) (lf 974959) (lf 974959))) (node (node (lf 1204243) (lf 136349106503696) (lf 1204243) (lf 1204243)) (node (lf 16980074653) (lf 801722103908155412) (lf 16980074653) (lf 16980074653)) (node (lf 1892515) (lf 7453367392674450538516) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 1062977063193772136) (lf 3522845) (lf 3522845))) (node (node (lf 12550627467) (lf 138548935098396) (lf 12550627467) (lf 12550627467)) (node (lf 15638012101) (lf 15839518828) (lf 15638012101) (lf 15638012101)) (node (lf 16040943819) (lf 882795694703280164) (lf 16040943819) (lf 16040943819)) (lf 3391821))) (node (node (node (lf 4630585349) (lf 10939924496) (lf 4630585349) (lf 4630585349)) (node (lf 12282290311) (lf 136353669906516) (lf 12282290311) (lf 12282290311)) (node (lf 64327135043605) (lf 6272559594774731063308) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943288) (lf 14093533232) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 42332338626571) (lf 107214061273134) (lf 42332338626571) (lf 42332338626571)) (node (lf 7852204069) (lf 138546787516492) (lf 7852204069) (lf 7852204069)) (node (lf 123709890978005) (lf 8560199054298754662412) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067569) (lf 909834884653596740) (lf 8658067569) (lf 8658067569))) (node (node (lf 1946361877) (lf 1116971880479064080) (lf 1946361877) (lf 1946361877)) (node (lf 1663171) (lf 1004403882979688484) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 8117513229723985657876) (lf 7852564517) (lf 7852564517)) (lf 3162411)) (node (node (lf 14832345243) (lf 8265096193911231774748) (lf 14832345243) (lf 14832345243)) (node (lf 981897982089117834) (lf 6272559592575707807752) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554371817700) (lf 1044925281288912932) (lf 138554371817700) (lf 138554371817700)) (lf 3473751))) (node (node (node (lf 13221798021) (lf 138551552344088) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279761125512) (lf 138555109113976) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 135804116164759) (lf 7231862344203410636812) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615675) (lf 107764085456946) (lf 8389615675) (lf 8389615675))) (node (node (lf 3154255887) (lf 963883580894396494) (lf 3154255887) (lf 3154255887)) (node (lf 100617327796375) (lf 9150593986731289870426) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 6789140490831622602772) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 8707773038774536716358) (lf 3285391) (lf 3285391))) (node (node (lf 3691192343) (lf 917528) (lf 3691192343) (lf 3691192343)) (node (lf 1630279) (lf 1826864) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 6789167521225479897124) (lf 16040911047) (lf 16040911047)) (lf 3408183)) (node (node (lf 221199) (lf 119858445107246) (lf 221199) (lf 221199)) (node (lf 1695823) (lf 738665113464373256) (lf 1695823) (lf 1695823)) (node (lf 62129856946225) (lf 129753513033766) (lf 62129856946225) (lf 62129856946225)) (lf 3162467))) (node (node (node (lf 1122313) (lf 13087719478) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 1116992771199991862) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510733439179) (lf 882782497342357516) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227619420) (lf 8707908135768241799218) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 26939175837705) (lf 85771570872336) (lf 26939175837705) (lf 26939175837705)) (node (lf 1531963) (lf 882782499154460684) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 9932505108) (lf 843877) (lf 843877)) (node (lf 3408145) (lf 1062960570519355466) (lf 3408145) (lf 3408145))) (node (node (lf 10330428900450345598984) (lf 1008926169741606936) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8486430125394151096454) (lf 945866978798223434) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860028488) (lf 8560090981101837107236) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3342661)) (node (node (lf 2214830105) (lf 109963645616186) (lf 2214830105) (lf 2214830105)) (node (lf 13826064528) (lf 97865662087176) (lf 13826064528) (lf 13826064528)) (node (lf 16846315731) (lf 8707755008982864412714) (lf 16846315731) (lf 16846315731)) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 917580) (lf 1466531) (lf 1466531)) (node (lf 8929206032956583854226) (lf 115457848393736) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130775) (lf 909834881834975280) (lf 16712130775) (lf 16712130775))) (node (node (lf 5033517067) (lf 917539) (lf 5033517067) (lf 5033517067)) (node (lf 837769598262853778) (lf 1117009263874179148) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725718605853) (lf 7453367388276404027404) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 8707854095871248138296) (lf 2105595) (lf 2105595))) (node (node (lf 5570207763) (lf 8265042144118633463824) (lf 5570207763) (lf 5570207763)) (node (lf 516151) (lf 909808494965243924) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 8560172037099036901396) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 15944730714125) (lf 837755297698627612) (lf 15944730714125) (lf 15944730714125)) (node (lf 1044945627757707400) (lf 129750157590623) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224444023324234301610) (lf 8707755005684329529380) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457359))) (node (node (node (lf 2483200005) (lf 927831143100301328) (lf 2483200005) (lf 2483200005)) (node (lf 11208532105) (lf 14362214486) (lf 11208532105) (lf 11208532105)) (node (lf 117112149942421) (lf 7305577262904345001996) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710125199416) (lf 15838576688) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9887797112474236461066) (lf 954863187500105782) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1387172460663029780) (lf 8265105228598277226574) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 121510733455517) (lf 120955675049996) (lf 121510733455517) (lf 121510733455517)) (node (lf 8657969249) (lf 120959433146436) (lf 8657969249) (lf 8657969249))) (node (node (lf 5704458261) (lf 85769423388696) (lf 5704458261) (lf 5704458261)) (node (lf 97926681115943860034904130) (lf 14966620196) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241445) (lf 127553281785876) (lf 15638241445) (lf 15638241445)) (lf 3326251)) (node (node (lf 121506840682637) (lf 8043744272225569259548) (lf 121506840682637) (lf 121506840682637)) (node (lf 51132458688581) (lf 7231790284410349322248) (lf 51132458688581) (lf 51132458688581)) (node (lf 16913375460) (lf 8707691956389057855526) (lf 16913375460) (lf 16913375460)) (lf 3490139))) (node (node (node (lf 4764803079) (lf 900827138327379996) (lf 4764803079) (lf 4764803079)) (node (lf 10994520702000933650442) (lf 9150593962542034059310) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1108007568553951382) (lf 8707601870102859120652) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 108863597101106) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731956871) (lf 1135023667417153620) (lf 9731956871) (lf 9731956871)) (node (lf 1107986675685277846) (lf 74773166424072) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1827035) (lf 90169885884436) (lf 1827035) (lf 1827035)) (node (lf 3482023) (lf 129755660517446) (lf 3482023) (lf 3482023))) (node (node (lf 12282159251) (lf 100063074762776) (lf 12282159251) (lf 12282159251)) (node (lf 56630687948871) (lf 14966734898) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 801730896981262372) (lf 15503777959) (lf 15503777959)) (lf 3522871)) (node (node (lf 1319067) (lf 138550143057966) (lf 1319067) (lf 1319067)) (node (lf 13893198023) (lf 91268592222216) (lf 13893198023) (lf 13893198023)) (node (lf 70926084153393) (lf 1044926380800540710) (lf 70926084153393) (lf 70926084153393)) (lf 3342691))) (node (node (node (lf 40133852274697) (lf 13423108168) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403384938639) (lf 1116994970222952506) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510733373595) (lf 1062926485121531916) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599021) (lf 107764488110136) (lf 16980599021) (lf 16980599021))) (node (node (lf 10035244958226898321416) (lf 9150287701274697891856) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11585104751532957909034) (lf 14966423564) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 942187) (lf 81371645476884) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 14093811794) (lf 3522833) (lf 3522833))) (node (node (lf 3959660571) (lf 95667980976156) (lf 3959660571) (lf 3959660571)) (node (lf 57729259987013) (lf 1062972121162809418) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 7305739405685070168100) (lf 15638241481) (lf 15638241481)) (lf 3260743)) (node (node (lf 6509830169) (lf 12483166266) (lf 6509830169) (lf 6509830169)) (node (lf 1728595) (lf 801715508247674888) (lf 1728595) (lf 1728595)) (node (lf 8121131123) (lf 120957688315946) (lf 8121131123) (lf 8121131123)) (lf 3506545))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (node (lf 1319057) (lf 116561655005256) (lf 1319057) (lf 1319057)) (node (lf 102158438002440724053245970) (lf 7453367386077380771848) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121131093) (lf 828760191729549360) (lf 8121131093) (lf 8121131093))) (node (node (lf 9731907719) (lf 13825761358) (lf 9731907719) (lf 9731907719)) (node (lf 1071952929991475342) (lf 9150539933640156676168) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9224371956382669815962) (lf 8117369110137863028748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606910172) (lf 8707755016679445807160) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 9731956877) (lf 9664299024) (lf 9731956877) (lf 9731956877)) (node (lf 12550758555) (lf 1062972117002059788) (lf 12550758555) (lf 12550758555)) (node (lf 1925349) (lf 97866467393556) (lf 1925349) (lf 1925349)) (node (lf 3522841) (lf 14764900444) (lf 3522841) (lf 3522841))) (node (node (lf 85232590957988797898440714) (lf 113260167282716) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1477220814650114056) (lf 1044950569250971730) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7315742763) (lf 8707691955289546227748) (lf 7315742763) (lf 7315742763)) (lf 3490121))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 123159127523406) (lf 1368103) (lf 1368103)) (node (lf 51132995624981) (lf 8560280116893024223240) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 945864778902454320) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476787339) (lf 16644333688) (lf 11476787339) (lf 11476787339)) (node (lf 3825623077) (lf 1008926169741606988) (lf 3825623077) (lf 3825623077)) (node (lf 53332555702301) (lf 882782500563746828) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056431) (lf 108864805060676) (lf 2056431) (lf 2056431))) (node (node (lf 14161191059) (lf 9150512881256066826256) (lf 14161191059) (lf 14161191059)) (node (lf 17181376672) (lf 14966489108) (lf 17181376672) (lf 17181376672)) (node (lf 7852597349) (lf 8560181044298291658772) (lf 7852597349) (lf 7852597349)) (lf 3309861)) (node (node (lf 10478164982626875817996) (lf 981870486714155036) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 99740291233317385855918146) (lf 7453115184498247565320) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016824881924623630630988) (lf 120957285662756) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3227987))) (node (node (node (lf 11074084997) (lf 1116999919636250640) (lf 11074084997) (lf 11074084997)) (node (lf 12416491657) (lf 136354072559706) (lf 12416491657) (lf 12416491657)) (node (lf 990909030104334484) (lf 8707529812508821061644) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754200477880) (lf 129750157590576) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 702640716170477700) (lf 954873077803057187) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 93696104730989123407757334) (lf 1008922872280514644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053717661) (lf 8707854071681992327180) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105593) (lf 8707854102468317904964) (lf 2105593) (lf 2105593))) (node (node (lf 954848892909928580) (lf 13422362648) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125907571875973) (lf 122606955954218) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 1044916485195890708) (lf 7047274567) (lf 7047274567)) (lf 3211569)) (node (node (lf 14832345229) (lf 9150593952646429409308) (lf 14832345229) (lf 14832345229)) (node (lf 59928551710733) (lf 666607519426314248) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 882796794214907942) (lf 7449731119) (lf 7449731119)) (lf 3375457))) (node (node (node (lf 13355786375) (lf 963859940924637212) (lf 13355786375) (lf 13355786375)) (node (lf 837765199679471754) (lf 100063074943030) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 67626206978075) (lf 8707610877302113878028) (lf 67626206978075) (lf 67626206978075)) (node (lf 16846250171) (lf 8707773027779420438578) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745222791) (lf 1135043458626453624) (lf 11745222791) (lf 11745222791)) (node (lf 8120639543) (lf 990866691188293640) (lf 8120639543) (lf 8120639543)) (node (lf 1585320401457348640) (lf 747678909788897300) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326217) (lf 115462277578826) (lf 3326217) (lf 3326217))) (node (node (lf 963870385950048390) (lf 123151745384472) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98531217821732469624815622) (lf 13154115652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 90167738499108) (lf 66528037642341) (lf 66528037642341)) (lf 3350935)) (node (node (lf 1269903) (lf 116560447045686) (lf 1269903) (lf 1269903)) (node (lf 16040714383) (lf 8560054936911655288840) (lf 16040714383) (lf 16040714383)) (node (lf 8255348851) (lf 8560118005998136262698) (lf 8255348851) (lf 8255348851)) (lf 3342697)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 136352864600136) (lf 303139) (lf 303139)) (node (lf 118211795902611) (lf 882780301540491272) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 1044932977064558640) (lf 2023543) (lf 2023543))) (node (node (lf 13490069641) (lf 14362894422) (lf 13490069641) (lf 13490069641)) (node (lf 1369155862660497424) (lf 954876376337989708) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 68725987057755) (lf 7453313345080875483148) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 8707773031077955321912) (lf 1007735) (lf 1007735))) (node (node (lf 10805715085) (lf 119856431841296) (lf 10805715085) (lf 10805715085)) (node (lf 1126002723126591642) (lf 765693306889125908) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925351) (lf 8560117993903508357140) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 8707908158857985982556) (lf 3440925) (lf 3440925))) (node (node (lf 14698127515) (lf 123155772080156) (lf 14698127515) (lf 14698127515)) (node (lf 15638012103) (lf 15570108511) (lf 15638012103) (lf 15638012103)) (node (lf 16846266603) (lf 8117450188125295378468) (lf 16846266603) (lf 16846266603)) (lf 3260747))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 119860995244116) (lf 12282355879) (lf 12282355879)) (node (lf 64327672045637) (lf 1044909888126124040) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926621122665) (lf 990902974870536240) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13624500363) (lf 16912769148) (lf 13624500363) (lf 13624500363)) (node (lf 7852154917) (lf 123152819290188) (lf 7852154917) (lf 7852154917)) (node (lf 68725718491165) (lf 7748542315054057996300) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153058960071049438) (lf 111063828348996) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 14161240211) (lf 9298122862643030704144) (lf 14161240211) (lf 14161240211)) (node (lf 680003) (lf 1062972117538930708) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 8707773011286746021908) (lf 7315693637) (lf 7315693637)) (lf 3227943)) (node (node (lf 10537361557) (lf 1134992876326453276) (lf 10537361557) (lf 10537361557)) (node (lf 99740291233317385788735498) (lf 630578722407284744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788191944845590604) (lf 8560280132286187012132) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3490133))) (node (node (node (lf 13221601413) (lf 10939367448) (lf 13221601413) (lf 13221601413)) (node (lf 101166211170440) (lf 138553498501216) (lf 101166211170440) (lf 101166211170440)) (node (lf 12618104422856248573974) (lf 738667307924226060) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 8707691962986127622194) (lf 2056315) (lf 2056315))) (node (node (lf 85771370446980) (lf 138551552344140) (lf 85771370446980) (lf 85771370446980)) (node (lf 101717107859607) (lf 9298140915524447191126) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135028616763703452) (lf 1062926485658894348) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3219847) (lf 1062957271984472132) (lf 3219847) (lf 3219847))) (node (node (lf 116558702747780) (lf 14362001432) (lf 116558702747780) (lf 116558702747780)) (node (lf 1026930679425286276) (lf 115455096930352) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 8117315080136474017828) (lf 16577798375) (lf 16577798375)) (lf 3391797)) (node (node (lf 270351) (lf 109962840309806) (lf 270351) (lf 270351)) (node (lf 59929625468941) (lf 8117306057544056471560) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911023) (lf 7748542329347709157414) (lf 16040911023) (lf 16040911023)) (lf 3490145))) (node (node (node (lf 13355901063) (lf 11678277678) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 7896161326730020814902) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961290) (lf 8707628891700623392780) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366109) (lf 11946328114) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 26939175854093) (lf 954842291477086224) (lf 26939175854093) (lf 26939175854093)) (node (lf 16711622839) (lf 122604674252808) (lf 16711622839) (lf 16711622839)) (node (lf 17248821469) (lf 882786895388868628) (lf 17248821469) (lf 17248821469)) (node (lf 3293453) (lf 13556940874) (lf 3293453) (lf 3293453))) (node (node (lf 10330320810210796666888) (lf 1008922871206674456) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 118210990497927) (lf 945864779774967878) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040712) (lf 7453286336677250744356) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227973)) (node (node (lf 1826959) (lf 12214730806) (lf 1826959) (lf 1826959)) (node (lf 15101190289) (lf 6789203534629336137736) (lf 15101190289) (lf 15101190289)) (node (lf 7718199347) (lf 8707746001783609655338) (lf 7718199347) (lf 7718199347)) (lf 3342701)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 14362001484) (lf 1351843) (lf 1351843)) (node (lf 133605361344659) (lf 111059801817096) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986667575) (lf 990893079265738800) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033271307) (lf 15033720928) (lf 5033271307) (lf 5033271307)) (node (lf 32439284424723) (lf 963886874261880908) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398294557) (lf 8707691942095406694412) (lf 51133398294557) (lf 51133398294557)) (node (lf 974943) (lf 129754720993336) (lf 974943) (lf 974943))) (node (node (lf 1543675923) (lf 138548129792016) (lf 1543675923) (lf 1543675923)) (node (lf 2072733) (lf 1004400583371014164) (lf 2072733) (lf 2072733)) (node (lf 1990891) (lf 7748515297854340235284) (lf 1990891) (lf 1990891)) (lf 3359007)) (node (node (lf 14698111115) (lf 7600842270470639566876) (lf 14698111115) (lf 14698111115)) (node (lf 13490495625) (lf 950367) (lf 13490495625) (lf 13490495625)) (node (lf 16846250187) (lf 7453376408669798318116) (lf 16846250187) (lf 16846250187)) (lf 3359055))) (node (node (node (lf 1409392645) (lf 9664225296) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 138552693194836) (lf 100617059360903) (lf 100617059360903)) (node (lf 12544308438262509764628) (lf 666609713886167052) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13872528070710259515448) (lf 115456506216496) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 42333143965709) (lf 1008913530592428078) (lf 42333143965709) (lf 42333143965709)) (node (lf 7852204053) (lf 1135043453861691468) (lf 7852204053) (lf 7852204053)) (node (lf 139103322218715) (lf 8707773006888699510796) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067553) (lf 115461874925636) (lf 8658067553) (lf 8658067553))) (node (node (lf 46731190542357) (lf 10469212184) (lf 46731190542357) (lf 46731190542357)) (node (lf 1728707) (lf 909817291058266148) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 8707809040083765051412) (lf 6778560549) (lf 6778560549)) (lf 3195179)) (node (node (lf 10805813397) (lf 954848890426392604) (lf 10805813397) (lf 10805813397)) (node (lf 1053955576127045770) (lf 666607514862911496) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906717924) (lf 1062939679798427684) (lf 15906717924) (lf 15906717924)) (lf 3490135))) (node (node (node (lf 1105927) (lf 10469269532) (lf 1105927) (lf 1105927)) (node (lf 127555698213000) (lf 8265042160611307880494) (lf 127555698213000) (lf 127555698213000)) (node (lf 135804116066455) (lf 7453223273088327909388) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 8117450195821876772914) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301739535) (lf 1117005970372755534) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418983) (lf 9298167939321234718810) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 7231862348601457147924) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 115462009143366) (lf 3293443) (lf 3293443))) (node (node (lf 5838675991) (lf 16643981336) (lf 5838675991) (lf 5838675991)) (node (lf 47834058006599) (lf 122610311200816) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 7305676355290286866468) (lf 16040911015) (lf 16040911015)) (lf 3424567)) (node (node (lf 188431) (lf 123156980039726) (lf 188431) (lf 188431)) (node (lf 12322920488879339946054) (lf 6567788562548890320904) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129856913457) (lf 11141021734) (lf 62129856913457) (lf 62129856913457)) (lf 3195235))) (node (node (node (lf 13745036271623) (lf 12483584058) (lf 13745036271623) (lf 13745036271623)) (node (lf 96218744414351) (lf 900822185156345914) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003542139091) (lf 909804095509233676) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227553884) (lf 1044932977870307378) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 26940249612301) (lf 7600761199080276983824) (lf 26940249612301) (lf 26940249612301)) (node (lf 32439015923739) (lf 909804095509356556) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 990873288056373268) (lf 876645) (lf 876645)) (node (lf 3440913) (lf 120960372670546) (lf 3440913) (lf 3440913))) (node (node (lf 10330428900450345582600) (lf 136347495825432) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8486466154191170060422) (lf 13556768842) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016103) (lf 8707664933691781955620) (lf 16712016103) (lf 16712016103)) (lf 3162439)) (node (node (lf 2214830097) (lf 12482871354) (lf 2214830097) (lf 2214830097)) (node (lf 15034073232) (lf 8117369107938839773192) (lf 15034073232) (lf 15034073232)) (node (lf 16846315699) (lf 891806192492920874) (lf 16846315699) (lf 16846315699)) (lf 3441009)))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 16643981388) (lf 1351717) (lf 1351717)) (node (lf 8929206034056095482002) (lf 120955406614536) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 13153894448) (lf 16712130743) (lf 16712130743))) (node (node (lf 9597722763) (lf 1335408) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376620322978) (lf 1135023662652096588) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332555767885) (lf 107761535320076) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105591) (lf 990893080876646456) (lf 2105591) (lf 2105591))) (node (node (lf 5570453523) (lf 963849490866470928) (lf 5570453523) (lf 5570453523)) (node (lf 516143) (lf 1004413777510744084) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 8707745989688981749780) (lf 1990819) (lf 1990819)) (lf 3522847)) (node (node (lf 51129237020685) (lf 900805692481929244) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663051) (lf 129757338304620) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 891802893958037540) (lf 1941613) (lf 1941613)) (lf 3490127))) (node (node (node (lf 4630683653) (lf 927848735286345744) (lf 4630683653) (lf 4630683653)) (node (lf 15637733541) (lf 136353804124246) (lf 15637733541) (lf 15637733541)) (node (lf 121510330671253) (lf 7453151215494289850380) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775456441) (lf 950320) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9887797112474035109892) (lf 1116992774085738550) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1499191) (lf 1135020364117442638) (lf 1499191) (lf 1499191)) (node (lf 139103053766813) (lf 127552744914956) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050873) (lf 127556503011396) (lf 17249050873) (lf 17249050873))) (node (node (lf 5704491029) (lf 1116978477548142616) (lf 5704491029) (lf 5704491029)) (node (lf 97926681079912863791333380) (lf 990882084351082532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 129752305074196) (lf 15906676933) (lf 15906676933)) (lf 3359023)) (node (node (lf 14832378013) (lf 8265105201110486532124) (lf 14832378013) (lf 14832378013)) (node (lf 59928551710789) (lf 7305577260705321746440) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 7305793449980110340134) (lf 1957999) (lf 1957999)) (lf 3178845))) (node (node (node (lf 4765048839) (lf 89620667269148) (lf 4765048839) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 7822257256844736544822) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1108007568553853078) (lf 738667312487628812) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 8117459203021131530290) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745239183) (lf 117658683834454) (lf 11745239183) (lf 11745239183)) (node (lf 1107986675685179542) (lf 882780300131205128) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1827031) (lf 8560027921910960783380) (lf 1827031) (lf 1827031)) (node (lf 3383707) (lf 13288505414) (lf 3383707) (lf 3383707))) (node (node (lf 14429642899) (lf 1135007169977434136) (lf 14429642899) (lf 14429642899)) (node (lf 47834057990151) (lf 1062972119552196658) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908841) (lf 828752495148138532) (lf 1908841) (lf 1908841)) (lf 3359035)) (node (node (lf 1319063) (lf 102266795671606) (lf 1319063) (lf 1319063)) (node (lf 16040714443) (lf 8707610875103090622472) (lf 16040714443) (lf 16040714443)) (node (lf 13577380161132323242088) (lf 1062940779310055462) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178857))) (node (node (node (lf 9739988966106397196292) (lf 13422362691) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96218677297294) (lf 9150566947541339553850) (lf 96218677297294) (lf 96218677297294)) (node (lf 9224371956933029675210) (lf 76973598965772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599005) (lf 8117450199120411656248) (lf 16980599005) (lf 16980599005))) (node (node (lf 10035244966473436872716) (lf 95667175669776) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 11585104751532957909018) (lf 990868890211549196) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942147) (lf 6789203541226405904404) (lf 942147) (lf 942147)) (node (lf 3375385) (lf 990907374527807570) (lf 3375385) (lf 3375385))) (node (node (lf 6107144219) (lf 100066027552796) (lf 6107144219) (lf 6107144219)) (node (lf 40136939708425) (lf 122609103437898) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016073) (lf 7453313358275015016484) (lf 16712016073) (lf 16712016073)) (lf 3293511)) (node (node (lf 6509830161) (lf 136351925076026) (lf 6509830161) (lf 6509830161)) (node (lf 50033618231379) (lf 101164197019656) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389566579) (lf 127554758180906) (lf 8389566579) (lf 8389566579)) (lf 3539313))))) (node (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 15100813457) (lf 117661166649416) (lf 15100813457) (lf 15100813457)) (node (lf 102158438020455122562727954) (lf 107761266884616) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389566565) (lf 882803388063301680) (lf 8389566565) (lf 8389566565))) (node (node (lf 13490004103) (lf 13826023502) (lf 13490004103) (lf 13490004103)) (node (lf 62125695688721) (lf 9298113886230101524552) (lf 62125695688721) (lf 62125695688721)) (node (lf 1810525) (lf 8560090967907697573900) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 111063023042616) (lf 1056887) (lf 1056887))) (node (node (lf 9731956873) (lf 113259361976336) (lf 9731956873) (lf 9731956873)) (node (lf 16845856939) (lf 122604942688268) (lf 16845856939) (lf 16845856939)) (node (lf 1990885) (lf 8560090972305744085012) (lf 1990885) (lf 1990885)) (node (lf 3244315) (lf 129757942218856) (lf 3244315) (lf 3244315))) (node (node (lf 10537361555) (lf 116558702215196) (lf 10537361555) (lf 10537361555)) (node (lf 1477237857281687560) (lf 1062972121699680338) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 8255266891) (lf 828752499174735908) (lf 8255266891) (lf 8255266891)) (lf 3539273))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 13825343566) (lf 56628540203047) (lf 56628540203047)) (node (lf 64327135158341) (lf 8707854069482969071624) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 13288128560) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13624270987) (lf 16643981379) (lf 13624270987) (lf 13624270987)) (node (lf 3825623061) (lf 119854284357708) (lf 3825623061) (lf 3825623061)) (node (lf 68725987057693) (lf 108861046964236) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056415) (lf 8560181070686570725444) (lf 2056415) (lf 2056415))) (node (node (lf 12013723795) (lf 9150539902853831098384) (lf 12013723795) (lf 12013723795)) (node (lf 565315) (lf 990873288258060308) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 891794097865015316) (lf 7047258181) (lf 7047258181)) (lf 3326245)) (node (node (lf 10478164980977407000588) (lf 1008892084881031196) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99739700883462732043010058) (lf 76974940848136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429788193594314408036) (lf 127554355527716) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277139))) (node (node (node (lf 13221568645) (lf 107212852920344) (lf 13221568645) (lf 13221568645)) (node (lf 15637880997) (lf 138553095848026) (lf 15637880997) (lf 15637880997)) (node (lf 120960574849172) (lf 666609718449569804) (lf 120960574849172) (lf 120960574849172)) (node (lf 136905708339384) (lf 101167015591986) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 702640716170477700) (lf 116553870311459) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101717107957927) (lf 9298167936022699835476) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232520916) (lf 990868891620835340) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105569) (lf 990899677946413124) (lf 2105569) (lf 2105569))) (node (node (lf 116558702747794) (lf 622616) (lf 116558702747794) (lf 116558702747794)) (node (lf 125908377182341) (lf 107758515421232) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274535) (lf 1062930883705405460) (lf 7047274535) (lf 7047274535)) (lf 3244337)) (node (node (lf 8117288054694580748428) (lf 9298167905236374257692) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 59929625468997) (lf 6567779555349635563528) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943823) (lf 7453376409769309945894) (lf 16040943823) (lf 16040943823)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 1008913529384468508) (lf 11208351879) (lf 11208351879)) (node (lf 1053944579064422562) (lf 1116992771199696950) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 67626072694859) (lf 747674511742386188) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846119099) (lf 115460666966066) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706439) (lf 702640708586242064) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136281) (lf 1044909887320743944) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 765693303735009300) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178765) (lf 120959835799626) (lf 3178765) (lf 3178765))) (node (node (lf 18143619751945) (lf 136347495530520) (lf 18143619751945) (lf 18143619751945)) (node (lf 98531217821735768159698950) (lf 14966882372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 6789203550022498926628) (lf 66527500738633) (lf 66527500738633)) (lf 3547567)) (node (node (lf 1826971) (lf 117659958689846) (lf 1826971) (lf 1826971)) (node (lf 8781650092016033906830) (lf 8707628889501600137224) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 8707691958588081111082) (lf 7852679251) (lf 7852679251)) (lf 3178861)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 138551887888456) (lf 319523) (lf 319523)) (node (lf 133605361361107) (lf 108860778528776) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147479) (lf 1062947375842476080) (lf 8121147479) (lf 8121147479))) (node (node (lf 900799099506311300) (lf 14631067738) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 167133284016144) (lf 963883575726948428) (lf 167133284016144) (lf 167133284016144)) (node (lf 53332555816989) (lf 101164465455116) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 115461069619256) (lf 1007727) (lf 1007727))) (node (node (lf 10805715081) (lf 123154966773776) (lf 10805715081) (lf 10805715081)) (node (lf 1532061) (lf 81370236190740) (lf 1532061) (lf 1532061)) (node (lf 1990887) (lf 8707691946493453205524) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 1044956067614490716) (lf 3473693) (lf 3473693))) (node (node (lf 12550627475) (lf 10469900316) (lf 12550627475) (lf 12550627475)) (node (lf 13490512009) (lf 15571083368) (lf 13490512009) (lf 13490512009)) (node (lf 15906726091) (lf 8560172045895129923620) (lf 15906726091) (lf 15906726091)) (lf 3293515))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 11745419399) (lf 123159530176596) (lf 11745419399) (lf 11745419399)) (node (lf 51132995510293) (lf 1062924286635638792) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 1062960569982206000) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7453250302387237781643) (lf 16912449603) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852154901) (lf 1117015860944044108) (lf 7852154901) (lf 7852154901)) (node (lf 105181121531399715726983244) (lf 111060070252556) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105473) (lf 8117477227315245695044) (lf 2105473) (lf 2105473))) (node (node (lf 14161436819) (lf 981863891120898064) (lf 14161436819) (lf 14161436819)) (node (lf 1614019) (lf 122605479559188) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 909808496374530068) (lf 7315693605) (lf 7315693605)) (lf 3309863)) (node (node (lf 10537361549) (lf 7896161312436369653788) (lf 10537361549) (lf 10537361549)) (node (lf 120410416439435) (lf 6051198663690790535176) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314358860) (lf 990882085760368676) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3359063))) (node (node (node (lf 11074183301) (lf 13086851096) (lf 11074183301) (lf 11074183301)) (node (lf 127555698213028) (lf 16643981424) (lf 127555698213028) (lf 127555698213028)) (node (lf 135804116164807) (lf 6567779557548658819084) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615723) (lf 7305793456577180106802) (lf 8389615723) (lf 8389615723))) (node (node (lf 85771571798148) (lf 954876381639639118) (lf 85771571798148) (lf 85771571798148)) (node (lf 135802102669479) (lf 1008923971792142422) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232471708) (lf 738671705970737172) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3227907) (lf 7748542346939895201862) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 14630469656) (lf 1237015) (lf 1237015)) (node (lf 8412670170696942895236) (lf 122609640030256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 8707610890496253411364) (lf 15638257863) (lf 15638257863)) (lf 3424565)) (node (node (lf 778273) (lf 11677564974) (lf 778273) (lf 778273)) (node (lf 12249052438445024641036) (lf 8560027915313891016712) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040714415) (lf 8560199068592405823526) (lf 16040714415) (lf 16040714415)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 13087653934) (lf 13356032135) (lf 13356032135)) (node (lf 26941189349415) (lf 8265096208204882935862) (lf 26941189349415) (lf 26941189349415)) (node (lf 104576584825608357357961242) (lf 801717702841729036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 8560280139982768406578) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 26939175854089) (lf 1008885487810838544) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622839) (lf 1004384090159480844) (lf 16711622839) (lf 16711622839)) (node (lf 15101304993) (lf 909808493555744788) (lf 15101304993) (lf 15101304993)) (node (lf 3326221) (lf 8707854105766852788298) (lf 3326221) (lf 3326221))) (node (node (lf 10330428900450345598996) (lf 116555749425176) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8486466157489772093634) (lf 13288333382) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196222757368004680) (lf 97867541135396) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3260741)) (node (node (lf 999887088542466190) (lf 136351656640566) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15101141137) (lf 7231925392399170682888) (lf 15101141137) (lf 15101141137)) (node (lf 16577880275) (lf 882798993238163498) (lf 16577880275) (lf 16577880275)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 14630469708) (lf 1368227) (lf 1368227)) (node (lf 8043744303020015894674) (lf 8560199052099731406856) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130803) (lf 1062950674377408560) (lf 16712130803) (lf 16712130803))) (node (node (lf 2885902347) (lf 15033172035) (lf 2885902347) (lf 2885902347)) (node (lf 133603213631667) (lf 981901273039798348) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605901) (lf 828739305035202572) (lf 68725718605901) (lf 68725718605901)) (node (lf 909407) (lf 12348981304) (lf 909407) (lf 909407))) (node (node (lf 1812111379) (lf 8264925050528321617936) (lf 1812111379) (lf 1812111379)) (node (lf 16912957596) (lf 882786897200971796) (lf 16912957596) (lf 16912957596)) (node (lf 1925315) (lf 107762072190996) (lf 1925315) (lf 1925315)) (lf 3408159)) (node (node (lf 14698373275) (lf 819740899189112860) (lf 14698373275) (lf 14698373275)) (node (lf 128106595131529) (lf 1826932) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 108862657576996) (lf 16846250155) (lf 16846250155)) (lf 3408207))) (node (node (node (lf 2483134469) (lf 13087408144) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 119861129461846) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510330785989) (lf 6567707499954620760076) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872496543863466164280) (lf 14764703792) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9887580933094851559428) (lf 1116999921649516590) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7852040213) (lf 954876378217087054) (lf 7852040213) (lf 7852040213)) (node (lf 123709890977949) (lf 909804098328018956) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034801) (lf 8117513256112264724548) (lf 8658034801) (lf 8658034801))) (node (node (lf 1677893637) (lf 900805692213133336) (lf 1677893637) (lf 1677893637)) (node (lf 1613893) (lf 945846088077295652) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 945837293393559572) (lf 15906709733) (lf 15906709733)) (lf 3244331)) (node (node (lf 121506840682645) (lf 9150539909450900865052) (lf 121506840682645) (lf 121506840682645)) (node (lf 1053962173196812426) (lf 6567707497755597504520) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16913375466) (lf 7305676356389798494246) (lf 16913375466) (lf 16913375466)) (lf 3359067))) (node (node (node (lf 1006706695) (lf 10940022812) (lf 1006706695) (lf 1006706695)) (node (lf 127555698196616) (lf 1008901980485681198) (lf 127555698196616) (lf 127555698196616)) (node (lf 1108007568553951430) (lf 90169349013516) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114248065300118170422165562) (lf 8707746006181656166450) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 5301985295) (lf 981901280086278228) (lf 5301985295) (lf 5301985295)) (node (lf 828762948696850582) (lf 9298276025712291807322) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 778319) (lf 7305649324896429572116) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 120959567364166) (lf 3318163) (lf 3318163))) (node (node (lf 3691175955) (lf 16912449560) (lf 3691175955) (lf 3691175955)) (node (lf 56630151028807) (lf 129757338239024) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577781959) (lf 8117333094534983532580) (lf 16577781959) (lf 16577781959)) (lf 3473719)) (node (node (lf 778263) (lf 11677859886) (lf 778263) (lf 778263)) (node (lf 12322920488879339945998) (lf 7231871349203642138632) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129722695729) (lf 990883185271996454) (lf 62129722695729) (lf 62129722695729)) (lf 3228003))) (node (node (node (lf 40133315338247) (lf 13087752250) (lf 40133315338247) (lf 40133315338247)) (node (lf 131403384971431) (lf 954865381221695546) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439131) (lf 9395634188) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020088513050675347548) (lf 1062947376379822130) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 26940249612297) (lf 8264843985735028801552) (lf 26940249612297) (lf 26940249612297)) (node (lf 67623924949019) (lf 9395757068) (lf 67623924949019) (lf 67623924949019)) (node (lf 876647) (lf 1044916484390125588) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 127557442535506) (lf 3457297) (lf 3457297))) (node (node (lf 1269787) (lf 138546787516440) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 14966931530) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257865) (lf 801730901410463780) (lf 15638257865) (lf 15638257865)) (lf 3211591)) (node (node (lf 6509830173) (lf 116560715481146) (lf 6509830173) (lf 6509830173)) (node (lf 123159128375440) (lf 8560090965708674318344) (lf 123159128375440) (lf 123159128375440)) (node (lf 16309182643) (lf 7748542331546732412970) (lf 16309182643) (lf 16309182643)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 1315106069256880132) (lf 16912449612) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1744981) (lf 127552476479496) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 990899676335603760) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403029131) (lf 917571) (lf 10403029131) (lf 10403029131)) (node (lf 1089971177395601554) (lf 981902372551442508) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725987057749) (lf 8117450174931155845132) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105583) (lf 8707908139066776682552) (lf 2105583) (lf 2105583))) (node (node (lf 10134659219) (lf 981863889644388368) (lf 10134659219) (lf 10134659219)) (node (lf 1515681) (lf 945837291984273428) (lf 1515681) (lf 1515681)) (node (lf 8929278100447367282850) (lf 882786898610257940) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 10477894764999764770828) (lf 7822320292945868685340) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 50033081294923) (lf 5460866824533992112136) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722712141) (lf 7748542328248197529636) (lf 62129722712141) (lf 62129722712141)) (lf 3539279))) (node (node (node (lf 4630814725) (lf 954852740864573456) (lf 4630814725) (lf 4630814725)) (node (lf 12416508041) (lf 138552827412566) (lf 12416508041) (lf 12416508041)) (node (lf 120960574963908) (lf 7748299120674179547148) (lf 120960574963908) (lf 120960574963908)) (node (lf 141303956185273) (lf 1062970465587003440) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9887797112474236461060) (lf 927843788759089210) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 93694038668630720082395158) (lf 9298276019115222040654) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103322218709) (lf 129751768203276) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050849) (lf 129755526299716) (lf 17249050849) (lf 17249050849))) (node (node (lf 117108525670547) (lf 11677319192) (lf 117108525670547) (lf 117108525670547)) (node (lf 97926681115941660810297348) (lf 14966636582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 9933062164) (lf 15906676901) (lf 15906676901)) (lf 3440943)) (node (node (lf 10537312397) (lf 963856089681149980) (lf 10537312397) (lf 10537312397)) (node (lf 42336231399437) (lf 81372987424776) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 107763280150566) (lf 7584211047) (lf 7584211047)) (lf 3244381))) (node (node (node (lf 9597689991) (lf 927831143905607708) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 900819986133090358) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 9076798001593970114710) (lf 7231871351402665394188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 891810590539431986) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892722831) (lf 1117012567442522202) (lf 13892722831) (lf 13892722831)) (node (lf 1107986125593821334) (lf 945830694914506760) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827023) (lf 8707601874500905631764) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 990900777458040902) (lf 3178761) (lf 3178761))) (node (node (lf 12282159239) (lf 954873077803057176) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821735768226848834) (lf 97864320278578) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642343) (lf 882795691481890852) (lf 66528037642343) (lf 66528037642343)) (lf 3391803)) (node (node (lf 1319055) (lf 109963377180726) (lf 1319055) (lf 1319055)) (node (lf 13893197967) (lf 7231889363602151653384) (lf 13893197967) (lf 13893197967)) (node (lf 13577380161132323242032) (lf 828755793683021866) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3211625))) (node (node (node (lf 9740205138888510980100) (lf 13423370312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130853629149350) (lf 954873077803089992) (lf 130853629149350) (lf 130853629149350)) (node (lf 8191345281055680184474) (lf 6789203536828359393292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050861) (lf 8560172056890246201400) (lf 17249050861) (lf 17249050861))) (node (node (lf 10035244966473436872712) (lf 100065222246416) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12550824107) (lf 1004423672578670604) (lf 12550824107) (lf 12550824107)) (node (lf 942115) (lf 7231925398996240449556) (lf 942115) (lf 942115)) (node (lf 3408153) (lf 8707908153360427843666) (lf 3408153) (lf 3408153))) (node (node (lf 3959644179) (lf 102265050841116) (lf 3959644179) (lf 3959644179)) (node (lf 57729259986953) (lf 14093639762) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425608) (lf 101166076067876) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3342663)) (node (node (lf 10805813393) (lf 138550948364346) (lf 10805813393) (lf 10805813393)) (node (lf 63227757764691) (lf 8707691939896383438856) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867093) (lf 129753781469226) (lf 68727597867093) (lf 68727597867093)) (lf 3277173))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 1843361) (lf 123158724870216) (lf 1843361) (lf 1843361)) (node (lf 120410953392339) (lf 8560172030501967134728) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389566549) (lf 945853783786012720) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731907717) (lf 14227767331) (lf 9731907717) (lf 9731907717)) (node (lf 167129056133136) (lf 1008916275210747976) (lf 167129056133136) (lf 167129056133136)) (node (lf 53332555817045) (lf 8707664920497642422284) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056879) (lf 8117477220718175928376) (lf 1056879) (lf 1056879))) (node (node (lf 88520417976457) (lf 116557896908816) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816351084699) (lf 738671709124853780) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 8707664924895688933396) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 15570206824) (lf 3375389) (lf 3375389))) (node (node (lf 10537361547) (lf 117658213859356) (lf 10537361547) (lf 10537361547)) (node (lf 1477237857281671176) (lf 14764728412) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7181262891) (lf 7453367401470543560740) (lf 7181262891) (lf 7181262891)) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 136353267253326) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 46734814781461) (lf 990866692597579784) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 108859436351536) (lf 2039929) (lf 2039929))) (node (node (lf 11476885643) (lf 16644595832) (lf 11476885643) (lf 11476885643)) (node (lf 7852204083) (lf 1117012562409111628) (lf 7852204083) (lf 7852204083)) (node (lf 68725718556749) (lf 8560181039900245147660) (lf 68725718556749) (lf 68725718556749)) (node (lf 2023663) (lf 8707755023276515573828) (lf 2023663) (lf 2023663))) (node (node (lf 14161207443) (lf 8043744265628499492880) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 1004423673115541524) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 7748542319452104507412) (lf 7047258149) (lf 7047258149)) (lf 3162407)) (node (node (lf 10478164982626875768844) (lf 85769423781916) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 99740291179273090748661770) (lf 8559919828922833928200) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429734148749317144652) (lf 129753378816036) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3293523))) (node (node (node (lf 10000375941) (lf 1335320) (lf 10000375941) (lf 10000375941)) (node (lf 15637717129) (lf 15033303136) (lf 15637717129) (lf 15637717129)) (node (lf 1761367) (lf 6125057699778824273932) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186360) (lf 8117396152626348228658) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 79174300680324) (lf 123158389325900) (lf 79174300680324) (lf 79174300680324)) (node (lf 101717107957911) (lf 8265123247394833252438) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008927827197329564) (lf 8707908114877520871436) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3162371) (lf 8707908145663846449220) (lf 3162371) (lf 3162371))) (node (node (lf 116558232961156) (lf 13825064984) (lf 116558232961156) (lf 116558232961156)) (node (lf 1026937276696404162) (lf 111057050353712) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6912794663) (lf 6272640672762163413028) (lf 6912794663) (lf 6912794663)) (lf 3309873)) (node (node (lf 270363) (lf 100067235512366) (lf 270363) (lf 270363)) (node (lf 51132458639373) (lf 6789140484234552836104) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943791) (lf 8560181054193896308774) (lf 16040943791) (lf 16040943791)) (lf 3440993))) (node (node (node (lf 13355835527) (lf 107212853608476) (lf 13355835527) (lf 13355835527)) (node (lf 1053937981793255562) (lf 1135007169977614390) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 50033349713947) (lf 93467883945996) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 120958225186866) (lf 2072701) (lf 2072701))) (node (node (lf 13892968591) (lf 9663873040) (lf 13892968591) (lf 13892968591)) (node (lf 8120639513) (lf 1062924286098399240) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450695200) (lf 801722100888240148) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195149) (lf 127556905664586) (lf 3195149) (lf 3195149))) (node (node (lf 31337759285257) (lf 138546787221528) (lf 31337759285257) (lf 31337759285257)) (node (lf 118211393167559) (lf 990899676537126980) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 7231925407792333471780) (lf 66528037642313) (lf 66528037642313)) (lf 3178821)) (node (node (lf 1237135) (lf 119858981978166) (lf 1237135) (lf 1237135)) (node (lf 15101190345) (lf 765686711228645384) (lf 15101190345) (lf 15101190345)) (node (lf 7852679219) (lf 7453367404769078444074) (lf 7852679219) (lf 7852679219)) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 13825065036) (lf 352291) (lf 352291)) (node (lf 120410819158163) (lf 8707754990291166740488) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147447) (lf 882806686598234160) (lf 8121147447) (lf 8121147447))) (node (node (lf 1138699) (lf 14631329882) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 981897974504865868) (lf 1466419) (lf 1466419)) (node (lf 51133398294605) (lf 8117396131735627300876) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007711) (lf 120958627840056) (lf 1007711) (lf 1007711))) (node (node (lf 720655664502898824) (lf 9664593936) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 2072763) (lf 122605479002132) (lf 2072763) (lf 2072763)) (node (lf 1892547) (lf 7305793440084505690132) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 1062970466124005468) (lf 3490077) (lf 3490077))) (node (node (lf 14698111123) (lf 136349911810076) (lf 14698111123) (lf 14698111123)) (node (lf 128106595147913) (lf 15838576735) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 8707745998485074772004) (lf 15906726059) (lf 15906726059)) (lf 3342667))) (node (node (node (lf 2483101701) (lf 1335363) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 14227996756) (lf 15503581351) (lf 15503581351)) (node (lf 64327672045589) (lf 6051198665889813790732) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515496) (lf 111058459639856) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1155085) (lf 16913031292) (lf 1155085) (lf 1155085)) (node (lf 3825508373) (lf 1135030259721961548) (lf 3825508373) (lf 3825508373)) (node (lf 105180088500219139439820828) (lf 8117477196528920117260) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8658067577) (lf 8707773037675025088580) (lf 8658067577) (lf 8658067577))) (node (node (lf 1220629) (lf 9150566924451595370512) (lf 1220629) (lf 1220629)) (node (lf 1630403) (lf 765702102982148132) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 115458653700116) (lf 7852564549) (lf 7852564549)) (lf 3326247)) (node (node (lf 121506572230797) (lf 8043735265026314502172) (lf 121506572230797) (lf 121506572230797)) (node (lf 1053962173398212802) (lf 6124985639985762959368) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554371817700) (lf 8707908128071660404772) (lf 138554371817700) (lf 138554371817700)) (lf 3424599))) (node (node (node (lf 13221666949) (lf 119859854393368) (lf 13221666949) (lf 13221666949)) (node (lf 127554490237064) (lf 16912449648) (lf 127554490237064) (lf 127554490237064)) (node (lf 118211661586583) (lf 6789140486433576091660) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 7453367409167124955186) (lf 8389615707) (lf 8389615707))) (node (node (lf 1171471) (lf 954876383787122766) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 9298167937122211463254) (lf 135802102669463) (lf 135802102669463)) (node (lf 794719) (lf 6567779561946705330196) (lf 794719) (lf 794719)) (node (lf 3252619) (lf 111063962566726) (lf 3252619) (lf 3252619))) (node (node (lf 1677910035) (lf 15033171992) (lf 1677910035) (lf 1677910035)) (node (lf 1026937276495052932) (lf 778288) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 6567806592340562624548) (lf 15638257831) (lf 15638257831)) (lf 3359031)) (node (node (lf 221207) (lf 116559910174766) (lf 221207) (lf 221207)) (node (lf 12249124504285601103884) (lf 8707601867903835865096) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1076488969238724782) (lf 120957419880486) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3539297))) (node (node (node (lf 7305658333200028598407) (lf 12215148598) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122169870) (lf 8265123229802647207990) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 104576584825608357357895706) (lf 828739301008605196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227619436) (lf 8707854092572713254962) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 18143082815497) (lf 79172353589264) (lf 18143082815497) (lf 18143082815497)) (node (lf 2039993) (lf 738667311078342668) (lf 2039993) (lf 2039993)) (node (lf 1153045214564941984) (lf 945837291111579668) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375377) (lf 8707908148962381332554) (lf 3375377) (lf 3375377))) (node (node (lf 10330428896601853558792) (lf 1117009263874179096) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7896134315035445444742) (lf 14966898758) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196226605860044872) (lf 8117369123332002562084) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3293509)) (node (node (lf 1318945) (lf 138550679928886) (lf 1318945) (lf 1318945)) (node (lf 15034073288) (lf 7748434226463977652232) (lf 15034073288) (lf 15034073288)) (node (lf 16577880243) (lf 7453376411968333201450) (lf 16577880243) (lf 16577880243)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 15033172044) (lf 1400995) (lf 1400995)) (node (lf 8929188018558074372242) (lf 8707773004689676255240) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130791) (lf 101162854842416) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033385995) (lf 15033983072) (lf 5033385995) (lf 5033385995)) (node (lf 133602945163411) (lf 1008922871206674508) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398229021) (lf 7305793435686459179020) (lf 51133398229021) (lf 51133398229021)) (node (lf 115457138689183988937637950) (lf 8560280143281303289912) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3422724115) (lf 7822320286348798918672) (lf 3422724115) (lf 3422724115)) (node (lf 516155) (lf 1004411578487455764) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 8117450179329202356244) (lf 1925283) (lf 1925283)) (lf 3440927)) (node (node (lf 1286173) (lf 7822239228152575868956) (lf 1286173) (lf 1286173)) (node (lf 15638012041) (lf 1062972122370768988) (lf 15638012041) (lf 15638012041)) (node (lf 15772246187) (lf 8117459195324550135844) (lf 15772246187) (lf 15772246187)) (lf 3440975))) (node (node (node (lf 4630618117) (lf 107212048007184) (lf 4630618117) (lf 4630618117)) (node (lf 12416508069) (lf 123159664394326) (lf 12416508069) (lf 12416508069)) (node (lf 121510330785941) (lf 7231790286609372577804) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259417144) (lf 15570108464) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9887797105876965343236) (lf 927841589735833654) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1387139474911428628) (lf 8043744299713359953998) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 139103053766869) (lf 115458116829196) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034785) (lf 945863681672626244) (lf 8658034785) (lf 8658034785))) (node (node (lf 46730922074117) (lf 85767007469592) (lf 46730922074117) (lf 46730922074117)) (node (lf 46734412161093) (lf 11006631972) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 120956211920916) (lf 15638241477) (lf 15638241477)) (lf 3309867)) (node (node (lf 10805813389) (lf 9298113862040845713436) (lf 10805813389) (lf 10805813389)) (node (lf 8634058124478159274122) (lf 6789068426640514777096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554371817700) (lf 101166210285606) (lf 138554371817700) (lf 138554371817700)) (lf 3391835))) (node (node (node (lf 2617319431) (lf 10469531676) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 8265096203806836424750) (lf 1400875) (lf 1400875)) (node (lf 999917328870719638) (lf 8117306059743079727116) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599027) (lf 882803391284674610) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731956875) (lf 1117009268907638868) (lf 9731956875) (lf 9731956875)) (node (lf 1107986675685277862) (lf 738665112055087112) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1843423) (lf 7453223277486374420500) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 127556637229126) (lf 3350935) (lf 3350935))) (node (node (lf 5838921751) (lf 954858784151683096) (lf 5838921751) (lf 5838921751)) (node (lf 43435608825863) (lf 14966226992) (lf 43435608825863) (lf 43435608825863)) (node (lf 16577781927) (lf 8707628904894762926116) (lf 16577781927) (lf 16577781927)) (lf 3506487)) (node (node (lf 86441664369572614215221262) (lf 136351119769646) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12322920488879339913230) (lf 7453232278088559411208) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926084186161) (lf 8707908129171172032550) (lf 70926084186161) (lf 70926084186161)) (lf 3309923))) (node (node (node (lf 13745036271621) (lf 13422362659) (lf 13745036271621) (lf 13745036271621)) (node (lf 131403384971407) (lf 102262098198586) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003542139083) (lf 990868890009862156) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025498824900700) (lf 7453367412465659838520) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10035172900632860393480) (lf 702640714223419408) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11584834533905444192282) (lf 9396019212) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 942183) (lf 1062930883168043028) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 129756465823826) (lf 3490065) (lf 3490065))) (node (node (lf 1946378251) (lf 1135043453861691416) (lf 1946378251) (lf 1946378251)) (node (lf 1646665) (lf 990902975072010314) (lf 1646665) (lf 1646665)) (node (lf 16712016101) (lf 7231952429390097743908) (lf 16712016101) (lf 16712016101)) (lf 3227975)) (node (node (lf 2214797329) (lf 123157785346106) (lf 2214797329) (lf 2214797329)) (node (lf 15034024080) (lf 8707664918298619166728) (lf 15034024080) (lf 15034024080)) (node (lf 1126035163082014898) (lf 8560199070791429079082) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 15369281669) (lf 116562057658446) (lf 15369281669) (lf 15369281669)) (node (lf 51132995625029) (lf 129751499767816) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 1062957271447273520) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476770955) (lf 1597552) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376418857106) (lf 1008923970718318668) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555767837) (lf 8560172032700990390284) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105567) (lf 1044936276405190712) (lf 2105567) (lf 2105567))) (node (node (lf 10403094675) (lf 1116971880478769168) (lf 10403094675) (lf 10403094675)) (node (lf 2105529) (lf 1004418175557320724) (lf 2105529) (lf 2105529)) (node (lf 1876069) (lf 7453376399873705295892) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 85837127537679366701088780) (lf 954848888547278876) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 58829174317131) (lf 6051162634893771505672) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129722662989) (lf 8117477209723059650596) (lf 62129722662989) (lf 62129722662989)) (lf 3162451))) (node (node (node (lf 9463472261) (lf 963877532305375248) (lf 9463472261) (lf 9463472261)) (node (lf 15637880999) (lf 123159932829786) (lf 15637880999) (lf 15637880999)) (node (lf 120960574963860) (lf 81373255860236) (lf 120960574963860) (lf 120960574963860)) (node (lf 140754200477928) (lf 120954064437296) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 86321394720907) (lf 963872585778118714) (lf 86321394720907) (lf 86321394720907)) (node (lf 93696104730989123407855654) (lf 8265105231896812109908) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709890928797) (lf 9396191244) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105597) (lf 13154287684) (lf 2105597) (lf 2105597))) (node (node (lf 117108525670533) (lf 12214255640) (lf 117108525670533) (lf 117108525670533)) (node (lf 97926681115943859833552900) (lf 122606687518758) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 8707854076080038838292) (lf 15369543845) (lf 15369543845)) (lf 3506479)) (node (node (lf 121506572181645) (lf 9298122869240100470812) (lf 121506572181645) (lf 121506572181645)) (node (lf 59929625469003) (lf 8559955857719852957704) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211023) (lf 8560172046994641551398) (lf 7584211023) (lf 7584211023)) (lf 3277149))) (node (node (node (lf 10134560903) (lf 954852741669879836) (lf 10134560903) (lf 10134560903)) (node (lf 102816082649227) (lf 954863182198439990) (lf 102816082649227) (lf 102816082649227)) (node (lf 1794139) (lf 91268860657676) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 111062620389426) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745222795) (lf 1117015863829921888) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 9127583752) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 738671710534139924) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 8707908146763358076998) (lf 3211529) (lf 3211529))) (node (node (lf 14429642887) (lf 116553870311448) (lf 14429642887) (lf 14429642887)) (node (lf 98530627489893313900199942) (lf 14966784056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 11006246948) (lf 62129454243913) (lf 62129454243913)) (lf 3440955)) (node (node (lf 1826977) (lf 12214435894) (lf 1826977) (lf 1826977)) (node (lf 16040714439) (lf 7453250292487068925960) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132323209264) (lf 97867943788586) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3260777))) (node (node (node (lf 9740205143286557491204) (lf 1335372) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130853629149326) (lf 1117002666804346952) (lf 130853629149326) (lf 130853629149326)) (node (lf 9224371956933029675162) (lf 7231925394598193938444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050845) (lf 8707746009480191049784) (lf 17249050845) (lf 17249050845))) (node (node (lf 10035244966473436856328) (lf 102264245534736) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 12550824091) (lf 1062926485121654796) (lf 12550824091) (lf 12550824091)) (node (lf 106994141370981130044981282) (lf 7305712375291212873748) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 127558113624156) (lf 3424537) (lf 3424537))) (node (node (lf 3959644171) (lf 109961632350236) (lf 3959644171) (lf 3959644171)) (node (lf 57729259970569) (lf 14966997074) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 8117396144929766834212) (lf 1925227) (lf 1925227)) (lf 3375433)) (node (node (lf 1319069) (lf 13422395464) (lf 1319069) (lf 1319069)) (node (lf 63228026183699) (lf 828737106011947016) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389599349) (lf 11409457194) (lf 8389599349) (lf 8389599349)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p29835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da436587dd055a391411c81251b6e38440f685450baa04042b58f9d86ee02327ccc04301953cbe11c856b0a8a36da10ec107037a047408080c280071424283800b002e0874001853f1cf200dc01d8c8d1a1206f47ce4003843a14242818b5f1afa00d464680031f323782001c21d00c236dc7cb8e93041a018c740854300a638441368f2f00053e5e29e853b1afa00f473c421d8a12140c5af8f971bc208746468f9984d2017c02e800b020e1c9e18181ec843b3e5c6f0872700c236dc7cc8e79043a35f429e8e9300c63a041bc8543064e014c00b851f07920cec3b386c90ee60d841e8853d1d260f241068e950a0e140c7d1858107663a127d1c51f06761d9c36487d109fe179c7accf591c893e863b58f9f8ffe1f9a7cbc72700c236dc7cc8e79043a35f429e8e930b06018c7408379041a0c9c28f8f9f191a0f24048833b0ece1b243988f9704b53e7e02f805d002e002c284850716be041c0f681ad1f3b020c0614107836e041c0614f9b835a07b210ec0611b6e083428f821c9f33083428f853f043a35f27cac53f1af91c9e02980631d021c74364872700c236dc1068543044e3e546f08f9784da38427cac0631d02150c0308db70e3a1b243938053041a089c13585090a06099a7bdcf7b0e6106d61bb81b49f271dbc36a87231e353e461dd83c91f1f3a140508c8c9f1b0ecc7c5c3d107b23a042a1805906c13e2674784711d193e1e28f8f1a8fcb35f42cd80351d2a082c28f85090a0a0c9419a83c90a823e1c15a8e451a12048414f82f105fa3784048858304ba1cc436487670fca0cfc30385aa9f0f14e47c2cd7d1eff0aac74a4f698ab6166c108851f0bce150427f85451ed236da7bbc62302c20b627b4c23917f6384407880b69eb3142428282fd053d06d60da8e851f0a1dbc36a87230a3e3dda0dacf59064a147c280808f004200540da87670ed61b2436787870fa21f9c7b48e910a7214d46be8e931d2a082c2c085ab074e17ec1e884ff06e20d547404f699eb206d43b386c90f0e0c94280808f004200541bc8e8106e20f441d385871bc2027c646876b0d9e1ba4192851f011e3dfc05b4f59806e00c47b441b59d2a0c9428f833f083a1414010801d1eca10ac2128d091d1e3a3420c81b51d020dec7ac8f6997f63da464641b58042141400e84190326105c2808015001a2d7c1b8844f01c207b40da81489eb3117c192808f06f20dec7488bfb1eda14d40748e930b0202dc7ac83a89f0b0c9428f8505004200740508c8d006e0cfc20e8e95085610947478f839d1a3de623884189ee3023c29f85390a7a39e47488e93064a160c7b88c8d01423a147c1833b0ece1b243c38f789f070dfc7b48bfa9f031e1c7bdc80d0ecd3dc629c8e910a7e39e42808021002a3dc41bc8e8106e20f6400a800d0a723a4429f8e791ee2140401083791d020dc41f080af064a3a5412b801d1d0a3dec19f8f65015a1074684818702913dc629e8e930b0614fc73c83250a723a4419d876b0d9e1f9c7b84f7f8ede1b5439187670d921e1c074808f1e3635f429e8e930b023de27becbfb01e238427bdc7670d921e1c04785871ef30e9c1e883f09eef028464680370156378410785010042005410e8d7d0a723a447bac3791d023dce1ec83709e93141400f801d0a7e3a546be82ab053e3912798c53b1d2614fc6be808f004200347ad8d091ee632341e183490a763a4c2c083291d2a147c21d84391d1e3a3433584611e923cc41d44f738a7e35f47ad8d090a763a4c2c083290416147c0478021001a3da45fd8349005e10ec21c821d1d1e3a3438e83bf08c21b243c383a89ee3169c7b7c5d51c213db600a800d01193dae01b820f0a6608727b4c015001a04240464f67864a3d94684801d001a0ce419d842b006e3a3c64681bf02853d96297803b08620cfa7b1c5f30cca0a7a7b0c62302c211627afc1f503ae139438988230f853d760eb87b7102e1c527adc2b51d293d663c3880d0dc93d5e025834a9eab054c30681711ea718dc7a8c7010f9a202a7a7c1dd03b60a0435382da9e9b0c640a8860f058618dc3a788231001052e32d847e828b052c00781448b5b027c061411f8662047a2d4c5ad09e616a27a5c11d02813d262c083bf0b55047e2cb80ab0765047608f811d03d93cfe79f87269e8f13742e683e48e5f14e476446d78dae1cba3bdc7c10ef53d160de80cc9e8720343c34f418d921dca79fc80d0fb53cf640687308007000c000858304b51e961df8e1c8da31b443d24f3b8a860d8279cc6cb0fb93cb629b8f2c8eeb1b2c3ba4f378a7e3c9279ac7890ffe1e8a3c6c3a70f1a1cda799c5ab1e631e1c40687e49e5f3ca41134729901e1ca2796c32d07220d2a795c5371b211e3636a878c9e531ca440787329e4f203439347358ffe1cd2792c21304413c8e3e486f58fee1bd22dcc15b02be009a2dac5b90a0616d20acc15d02b2009a207c4d901ba0364013840f08fe11f42c983b28db7196c0c5847e8db3170435c84d101a207ec27387c30f921b6c36c87b50dea1fd423780fb07861772790c1210539020e0418087004d3c7e78f8e8b079239da78fc3c3077a39fa78ec37906fe303278dc20b04393c66032806903d93c5e02381489e2b3c5478b802b005e30ba78bcf15175a00d45ce4f15805a00cc01c8b9e9e273c4c65e83c71e013c4e1e483c51971) (ReplayFast.packedGroup 6 0x1b5c3ec4fd78b2e02ac1344fd58d5e17fc3384fd3841e024412c4fd184fa3f3e2e585c70a393f36107809104b93f2e1cc83df06e93f267e48ebb06fa3a8a7e4c37f06f63b5a7e2cc8d02ce30fa657c6c5064532766578fc5193a0eec6614fc5995e3f141dc8ca09f8f0dfc292833c8f1b02441e1878c9f8b0efc657ccb3195e0f1464c4fc3809a0502558c6a10d32191a555caa51562122c555478d8652161c3c68fbc9f830f041de8ec29f7f00dc7dd4fbd841e026412e4221842608827ddc52b067d3dee1e4852b0b060c941078091006e09747bd833e8edf1f043b74221809208827dcc13b03413ede29a854f1f0509be2e0831b050a03441374fb5902a205c3f84fb3899e1ae42734fb19e7a1c727d7cf830d761aaa7d6c32f09ba136c1ba463d8c7618f43554fab8132096a7d4c4b1096628ca7d3ca170b42292a7d2cfa50a6214b47654fa59b1e14a46c84fa3825a106a160c31905813e7632287689f3300c419d4f97865e019c0738374852f009c0ac829705b13e5605083b09f23062c0c383b09f1f136c2dc8027030a07b239dc8230e753e3626784e7033e3e2e3e28f89902e1c227c1c6590cae1472066c48d14290326064800d01993de605083b29ee71b0c17583229ee3074407d4f6f82f611ba7b4c0a107693d2632e840d08fd3cc629a8f2f8b1a16ca3e5c7cd0f951f9e023811d004d1f96329818105f51f7626b84bf09dd1e1e027834a8ee7081c19147318bea04b414e46df81b61b56101810e8d9f151c02d83628d973c6c364c07d0c931c7c322c80f0dbd13f602381408007000c74885371cf214e429a8e930fca32346be8e95056a0aac6848e45036b048427d4003800606d42ad825489f7011c0de814089f3192434d8644843b070c06541b58a7a3a4c74a800317f614fc73c837f043a06d474283bb0b020ca428f833b0ed21b2c3ee876b0d9e1f9c7b7851f0ae217fc2d1421d806200bc7ca8e78836b06d42838503043a0c9c74083d9076508760da800317f6147c2838503043a39e429f8d7d07663c6c38e86c90ee63e2c1ec837d1d0113de7cf872086731eb441186fa843b3a540da800317f60dfc10e87670d921dcc28385031f19087628f85070a060cf421584251f120ed20dac00317f63a5428f801d0142323401581b51cf20c941bf821d1e920cf47c18f711d1d08760018bfb01423234015851f0ede1b54391821d1d2614f478d8d7c843b1dac36786e90ece1b243e8873100062fec0da8e79064a0284646802b01563784107808f003a3a547c885831e5e3da472241b580062fec0508c8d005602ac6f0820f003a005474a851f0a0e140429f853b1afa3a4c2c18f1b0e3a1c8436486cf0fa21f9c0808e8f036a3a3419585e509fe150c74083891ee506d62838505086a3de2080c66b079616aa001c003036a39e429f853b1afa3a4c0808003036a3cc473c41b59d2a087427d80030a3e13dc747842b1f0606d419c87670d921cc427e8c8d013e13e46f044fd843a13ec74a84f71d1e10ac28f80031f0606d419c87670d921cc43c38e8509f202ac6f044f79d2a08742f28e8d00060074283850509fa3a140508f7108e2323420d8037088e3a542f28e8d08e213ec27b851f0a0e140c1d783d107b23a041bc833d06ba3dd67a0876689fb000c0068787191a04240e180cc89f33a5410e85e71c8a13f427c8003011e0074797c5090a0a3cba3c3ce95043a179c72284fd09f613e427b8003011e007428f85090a0a0ef40da8f490ece1b2439887871bc23cbe12e82f1053d1e1e01b8fa2843b000c3c38e930a7639e47978f831d1e3dd46f0809f015608727c1c3c707723e3a7bac51f0f0e3a4c7cb853d1afa3c6c39186d50ede14ec73c83250006007400a8e950a0e14047c18e851ee20cf41bb8f749f07147c3c38e931f2e14f46be8f1b0e3a1b243e88f2f0a7639e4192820b0006005400683bd0b0e323427f81090a863a041c6808c9ee3141c282841d084a3e0a7b3c6810b693cbe3c38e930a7639e429e8d7d1f2e000c74a851f036a3e4c7a447878006023c74a851f1e5e35f429f8e79064a3e440da8f490ece1dac36486cf0fa21e1c3748e85015602846f08c8d041e160c01b80b709fe03a42a18f71071a3a027a4c325067210747b347878b02000c7978d7d0a7e39e47c88325011e007400a851f0f0e1f441d383d11eb23a042a18f4909fd3d662838501071a0dc27a4c20f04223d646f04f2f8b36000c2ad821b0a823cbc798c3931e613cbe00181019d0a0284646803502021cc4364871d1f0d04060018e85015637842c1855b0b36086c2a0820b011e09741788f4880073a5400181011afa142428382b50556342472280410242009a10ecc8d02230ef47424101800614242838043004e14f4749853f1cf23a5428f8503020232341e48037043a04440748f2f0ed21b2c3a182391b6e3844145826b04da099c6f04f2f864a3d9419f8d09084a048c74641118a7e39e401b853d1d260f2408883251d2a147c7cc8d090242048c7228e8d0bce109419f87670ed21b24365879f0fba100c2238f2f0a0e14041bb837906e63a027ccc53f1cf214f474983c9064a010c74a851f1eca1da436587dd1f3a3cba10ec53d1ede3a4a080c0030a12141c02180270a7e39e4192853d1d263a5428f8b5f020e08746848f99030a070c74783c51eca)) (q (ReplayFast.packedGroup 6 0x13a480581709f831ae47e09014a0bf012c1a4505d84f60a042e38268a0b71a0435e820709dd416637f86f2a0af3c8c27450558e761bba829c4b309dd4146329839d08dd413e0ac82daa09b03541eb504b8cca120a824c4830902101c26650298b7e40a2823c047018940d62d086b1095605ec327839d0ce640d423747159f121c5240fc6730e231c4440f504584ce0c2a821cfc1202d3dc67b881a2a08314ec1a3503f82a605c281ec18b090140ee2df83d4a07315641b950378c9e11ba81ac783103940ae0fa902aa06706543328480a06307d480b502f81b609fa816c4c1203940ae80a8f8b034540a606983d4a04f068c7c59016a04b081427750239f121bf2810c2df0645407e80984e8a03b0804277438586a60e1280dd01720271f2c3fc47fb8ff603f27fcc5cd04fd3fa66978fe89fbb14dc1a34fc78da21db27e0c6731f7f1ff43e24fbba02a3c8c07e4fb78e721c5a7d5ce151bba383c7bd8c6e9f331f443e14f8d8da61f0a7b7c1ff06451c4e02e805f03d9002600487129ebf02cc2d086b103e63d3607d85dd0ff71be43fd4f3b81a603f2416c6b3094a405a415c0df04f520a609685f5053d209e0fa9012881f035c2074825899e3d7a36cc4890db1208e1be8fdc904307d47c646cb805e1b2a272c6b709c904062948100902f0b947a6481589ae3fe20c9c4d9032511b6268846c90230f0c7e0480f87923efa406c0311f8d09c618d8270900f08547db47ff864a3eea3fbc3251f311f362c38faa8f8313447b747b9864e3cea083c03f020d1d962938f1a84bb083c12e425b841e096a1d5c32907550d76193835c86c70c9c1b142c386320b0a114c20d0451089e1068226874f0ca41d342bf86320afa15ec31905790be618b82f884b3083c12c433b864a0cea19fc325067d100e195840286bf0c9c1af4361864e0d821b2c32706c91006195840088df134423743d589aa0f52235c4d108d51c263b287088eb31d943ac47038eca1c0a37cc7650df1075e3e681d68f571f343d5470f8f9a1c3a3cdc7cd0f351e0e3e687b88def1f3437b47638f9a1e0a380c7cd0e011d263b187488e4b1d8c39246ed8ec61bb2371c7630dc500263e080088dd71f0437547a78f821e9a3fac7f70fe91e663fb87988e9b201c3a647af900e1eba3c0c8070f011ff640b88148f6f205c3db4791902e1e423aec8170eb91d2e40b874a8fa3208c3e846d390461b4a3dac8230f691eb641187ac8f27208c3c9475b90461d6a3a7c8230e9d1fb63f687fc8f7f1fb43df46558ffe19520c1c7ff03051ef63ff87bc8f131ffc3c447458ffe1d12374c7ff0dd11d0e40787428e33203438c46c7901a1b1a3cfc80d0f3d1a5e41486968fb320b434b47d7904a1a5a3eac82b0d2d1f4e41386968fa3208434b46559022195227fc7d509fd1c6e3e984fe8e331f4427f47178fb213fa389c7d709fd075e38c81d68e131c6c0eb47058e2e075a369c71303ad060e382818280131b4c00446cd8d9a0022363c6c70011139e0fa84cf09ce1f1440b870902f2068440a86510ce21f0c411875b055a0bea80cc04f08760d3a17bc31705ed0bee18b82fa8893134c224444b89a6112a1e9c4d507a50f5e26a83d6874b0ca41d243a986520ea21d1c329074510161958404a02f133c27244e1899e1382271c4cf09c540061969000829713640a54caf840e32ba7f3c32d1fcd3f961998fe4a02b07ec7d94fbd8b0e3ef27c8c3311f213e561988f949f4717d47d14f6986623da27b2c3251ec91f7610087dc9eb3018c7ac4f6384323d8a3f2c3170fc93de61988f788d9f0c9c3674787865a1e1a7abc32d1ead3d2626c8f488db712ec36d4f2b8a723caa397c53f0e5d0f9626e83e484c7085c1314267842e099a132c21704c90d36196834c86970cb41a5447b89b211ea1a4c32d06910d3e196834e868f0cb41a343b786620eda1d8c33107610ebe19883ae9e4308647904235842a08d2134c21704d10a6610c8298853b086414e441b8666106a20ac33308290dce197837288bb136c22e445b89b6116a22cc4db08b10a8610c82a08537086414d429f84320a7a1bac32f06e90dc6197837086db0cbc1b6436f865e0dba1d9c33107650ed619883b488330ccc20c445589b6115222bc4db08ad13be26b84ee89071364241447f89b211fa23ec4d908f9120626c84809ff70cbc7fd4fd7842e3f5a7b0c4db1ec11cc610c87309e5b012c7965013899e13943e288170e120c5c0bc8f5f0346033c808c0af021d403e1018322a01b05b4805c7c70dff201c37f500982460522803c5f505b91c5638a81d6a00b00ec19e47b38f9a1eca3a9c8070ea5400e03281eca00314ec1a74fff80c201b41cc4ffd8d5609e40f64ffb80da15641ba433d864a0cf27fcc4bd09dd34be6978429084a3452697cd2f08623aca20bc333082d3ad62148eb48327064c06b81ec9fef1adc24f8fed1feb07d47f9c7cf03421c463b2871088db060432983fb08d913a626784e89fe306140134fef8f8e201640388049fdb133c0fa849f09c932d61dd83c919693bee6a08ec5084e3bea7f5c69b0d421a0a20bc5f5082d3fa67108cf9084e38ca20bc12d082d1ce63b187389fcf01441a74fe5824610627f1c5570aa61aaa7f0c3330246105a7efc333082d3f762a180590ada01fc7edc7e10dc31f04370427181a209c27ecc4ff0452) (ReplayFast.packedGroup 6 0x160c7ec51b3855a0ad46264fb19f6232fa8d8c54306fa15b28d7c3eb06e146b68cb8f1a9f633c24282851f0052003c8d68bd105522fe414f82f105fa3ec45f351ad8232147c014832b1b52082c78d871d0e461bac8d6807581260f0c36380b700ea29f28d6ca0306fa3bac8d18edaa3570f0c1d351a9858a0a723dcc37d0f71469e69c8f07056a36927d8c5831e363ec47e651a587920cea87bc62321ed468e281850107b20dc400a83b29e67024c2c083c31e660e9a8d0c035005e2e828cfc22705161cae3a2872aa33b011c8cdc1492333007406551978e521c7a7f2c4711fc917ae08d85eb080946561dd85810b55464e1428226a323201431c518f9e4e089a8a6c03f22994636007918b803a03128c4c6810b6d461e29a857c8203160c08044f789ee169a8c2c07d1fb615aa8c1d17f0e3946062a1856aa2ff3d0c1d347378e6e1bac89d517d80620cf47ce807ca2f7161c7db8fbca2f3140411051778ea61c128bac50b0b5d45ce3cc87b08ad33ce42b4517182a643cc8b7cf5102d945b60cb84cca2d7002c00b8146a2d3167438c516785360a6428680170469459604880b6a2c717542b550a3a14615b28b0c5830e31457e2c383a6a2bb003c1a7515b8a160eca8acc6d10ef11b660c086530db1455e3248f1aa2ab135406a81d68f4f1e9c39151538ab201b411a5151875e0ec428580150469453e29b83910f0d4536046914b802a03121aec54306b945262388f68a28f018c1b951458132161c1d45143812602ea8a0c58d0b5d44fe022834aa27b14f4110513b812202ea374c6e90e4144e61be854300b20d8a89bc54d06e544d60918146872b01141ca834aa05717048155133862e19443e85131842e085413e45ef8be617ba15fc60f05220b8c15f512f8ca219ca36cc2850db144b62c785aea2570f2468a50b98c1a054c225482d8916193c35981f5217220b2864c1fb01a64324274468781a61ec43d687990f860f5c3439114a25307e4893c16d0dfe1f1c2745125832a199423f51238d76190a85dc6b3217544863608642a23f07e403c9076a23b035c06c8026a237194417d51198d66122c80b511783e61f0c3e486d30dea066407b508783f6421a88ac1fb09d1444e309815705854446101910585de4412887c30d20b944360a9860d0891207e255881e83130624065510b8eba1f5a884c5a11289441e7df8676a20b1b0c191475989d243f43ac87ce8fcf027c10b87e6a207027c06551019f4e291a87fc2e51d5943f617281510c1e0b0a87dca07129e291c4f48567102d43e687c8a45091a264287cc48b094a262287bc16108b943d60fc8170a1e718343194eed82a2054c4f24ead82a24392095cc9d10223ab41e48eec824f04ac09381eca1e33ba465e83bd1d7943be2d08a50a1db25542d08950a1d7101c22a50e987ca0fba789cf131d71439e1c99092936f1284251849b136d439635b906183f24182871c5a1143506260c481eca0fb01e483e50b182ae42c2870c16303d9437e0bd84931f713d360f986b101663d323f7c7d10fdd3dc60f986f70e1e3dc2791cf2301f5415e0fd905701f9437601f80c2a1b7101c22c4f8d899e054c7c684e8938705e418b81f31386067407580f10e0a1bfc0b449c38e161c1c37f86d301da05a23f2c9c30fca293286cc057045142ce2e690b2a1af09ec0f382dca1ab01e40b847e5861a1f92833c6c509dd3f062ca82688fcb286c2d087e50942129c52490d314611f963588fc10d8a32bc4fd865105d219cc4f6881305221d6c3f2906714853f064fd8a490ca23f02869c6c50fb9270e4e18910a1a304c40f881a0998707d441649c3949a1ac433389c3019216d450d898f0b4202cc0f989530262310c0a284ab1986069c38784b1103a290c867c64f0ce5270e4e1898ea0570a142ee49c39386433c50d85a1016607cc3588a49202a3f0481587c70f8a1a2c0e787531f121ff40d3867713da0acc15682c0a19f263c3338a1b0b4202cc85480c90b6a42f463c50cd82e21c043ab50a58ca205e417d90a50341270e86689c309562ab2866c4a5094226a2273c6b309cd3d8e14f8f630bea11fa865c041011943261ea90c78f321f22862c2910fc9430e24e81f9217542de0ab90b6a183048414c50bf82c2116a85ec28513ad42ee80b90b99f7e19c285bc4d3062e184c14882c10fb31d643ec50438d66410a85ac333066211f2859c0e7050142c630982c0a15f005c0a050ad8e121e72855c18f03d929ee328864f14f542a617483230d361a7485050a78e22068a852c70f0ec1207e0bc8651103e068a273c4a509cd428e79c871aa14308ac14081e705b53fe60738ff8a13f0cec84ec0b721371bb43b8506385c2418a84ccf390ed1425e0388223212b156c129500180964002849c045069142462aa8372a11f0fe4220507583ea04cc83a8feca11b04840a3508b808614f479250898f5e1f1a843c0d301f53d362d08f4ca10b1eb4841c7c309d140b635e902c830f06140c380829f1f03047c7508180e205c283fc185030e009a83ec15102e141ee37c8784a0f31edc3ca47ef8fde177283bc4e920eb402c0b95073877a387a838c39d0b860f522f7c5ef0d5541be0268f24a0db3ce438f4f4d81a217047a6506b8b1e0992834c79b0fa9419e25a84eea0cb01e407e46e79e721b9a80fd01f0bb9418e0fd807920c3))) (q (q (ReplayFast.packedGroup 6 0x2e16244901496f705ec5aa4b7983ea06825aac1f503452d0e35b90f2876f2dec1db8b4296a71adc0fc9085221926ee26d84d90946123454e49a189ae136c26c89a1137212244dd4b4d9f2a2dd25a4c8050c652cb62138b7e965706f48234b279e4e1b7258fc09f04cd2c6e02381bd1611157e20f83b90abd2c4e2d18b22961346ac06545a38b46442c0df84d709b2131c2d1910b16122c4c58d4b09837e012458482210196140400a8fac9637136c26e8b6f22f20db2589c5a322160d4458484d709ba0fba584c43b037e0e640848afda31a3f0a464c20f0a4245822d1c6a50d3e46dc34185a3236e457446488cb15fa1aa435281eb03ca06f4110823705020c54281850505d23f0c790801d20892bf657e8b030cd62c12576c29d061523262d191b711922e32465c1df0d3e0c8a464d06f0a06141480988c9172e2d4c2ea8a4e9193135c26c84dd075e232452288cb220217542448aaa91972de42308b84919313645a48b55169a0efc8dc45a3a36e45745c686a50d3e136c26c84dd15da2c245958b270a422cb4341866b1f2a2c6c1948581077e23244658aa908c22c7c7d18b130bce13fc7cf85a2a36f45748db51b988c22aa28dbd13d15f118263358608a07315142a19038a36b0c9421581011f42203a8d9c26d233d46ae00e8140a34f015c36551938ee21bb48b2517586ee0fba8aec0af221707ac26b81df09ba0fcc1f7808b021d42b609081409fcf14fc7f3509f8a4a03c41bf909ea1370dfc3fb4b178a8a015c1134b0f8b1e09a22d1c5a30baa2c3a584c4db09ba15142a18b091ff62c5a84cd0ad07a9415e0699056a073136c26e8b3d1ff62dba809c4db09b2341a7dbc4d709b2124c7db4fbd88c228527dbc49f1545010e0218f249f6344ec84d87fe9f0f07e435b90171e6b3fbc31b4e278a0a45726ccc50122e9364e1de833e9aa70e4c89f43b789b213740558597076d354626d84d919ad353601e8f93067d352626d84d9153a122c5504d2da026177a694c65322164312040d1570101347e13682269a0f048c20d4cdf8fda1f7a66bc3331f45311e2b5919300f9311629e906e9873136426e858d075d30c625086331fde405a5e2c215042609325dbc06d20712ed6267849d0bfa13945d8cfef0c652ebe84c856a975b016c11348c38eba0bea3dcc7b905560ab45d647b9976a0ad45e247a18b5e142c2c585890c7a461a3bac54d06e102d605a87748f3f45642004775808a013c5de47398d0244b22f5c65b08f5157e2308a948807163c2d943458e3a3c6a05ac0b5056a01140288bc88687165c1da40b5808a308203ac04b008a01440278029001a14ec1a183450a6e001c03a8429184200340148075085232fc006802900ea10a46d4800d005201d405a84291e1102d6006802900ea10a4783851f1e361c743918f410dc21bac214850308060ecc1e88d470abe04e409d807b000a02d22afc0f12346389a201ceeb1c7603c4162c093078602da03acd39177a147c61f80750a06147c66c82c51a510ffe26284cd0753062c24142c587663c6c38e8f4107a2351c1ec8d2080eb01d469d411b8556341a03accd90786024c78d871d0e463d0c37588c5016e0f4407483f0800f1414281851f0a0200a4007800d00160cac1fc91a70e720b140038c43185e311410585e51f0e1c7479e8f410f3e01d461d85810e32150c61c8373055630d408d8c311f7a3d8417882a08237141400782fd1ec20a8203ac3b50766117c1e884011a8e111c1b98c38800f34ec28285030a3e140408d8cd91e361c747a0800700ea34b41d983d907a2351c69240759e361c847cf87230dd61c747a1820b0656024c2c083c300ea157c1ff83a8800f3c6c38f8f390e423e7c38e820b06561794003855f175e100a2afc58107861c642d3855f14f9100e1fc8d1f06e63d8414e40078bca3c6c38e879f1e820ed41d9845f07a210142008007088e0dcc3dc8d208237140c28f850111861c7478d8cdf199e179408d840319ae0ed41d983d908be0f4466a85eb0a860df402c87a10eea0d82201c0930b020f0c53e837d19aa0dc41b983d1088e0e9c79a84029187140c280832b0f3e230c66f8ccf0bca084408d85eb0806117c22383b506e6335c66a809300b21b1a461c51f0a06230a5d7c54306fa1c6453e859d0ad5231604985812355230e78d87230dd6082c681879f0656046c2f5807508be0ed469442c586562f045d68bc3173a179410585050a3e0aac1588bb5176e0a7414f82c505e20bf45d78bb10a8a160c7db8fcc8e73003c006800b1f621ce415a8bc88e73141428f8c470e720ad42f281191b4e0ab4281850111861e843d187750f1223141e18d6b07660f641e88d691a8f150c1be805906c123162808a7d06fa35a41b891a307a235ac0498581074d230e2018405088e117c1b983b51ad246cc6b547398a02147c15a85e502321414281832b05660a7414f87390efa1ea43f18403080a111c22f8373076a23142a1837d00b20d842b588c314fa0e7438b859d1b4123161788d791b32364c16282fd078635246a988c50a8a45ea39cc2f105761ce436b8c491a8e0b146c18fcd05fa35426a3c2f11a9a3f3417e8d469f9b160c7e651b387860df453e4fd986fa3b62623c5e50656311c8d94c498a8a4362623c2b505660a7414f8c59189e0aec16282fd188e3124106854500ae) (ReplayFast.packedGroup 6 0xf7c1b885cf002a01ac8fb872720b93a9e35481bd1e953a0e8f98808904b0a6c14e830d231518a632a85cd0fc917662ec86290a721a9c34e864124322932314c5d9048618a44128ddb840602f605e88a983ce043a412c5d90c52087c11b82df05de0ba4526895113d6054429f85030a02487c2e783eb07d20f7c5238a0921ca0df41bf8ea68c573f6c03e4629a4222934314895105d227ac0a88319121e090c11b853f0a3e1a8c34e88a90b9a376c4ea85ff0c0618ac0688a4f145e1a0c189830f097a12144c689f9148e05e441248a98a7e140c28086a30d3a173c13592090bfe180c5278a2f11521a0a5fec4bd0d0518a69088a4d048608dc9098fad242e17fc52745d98d3a18a480785390d4e1a7432085d9195e0c8c0ed81ff17fa01c411c82db2432263c524895313da04c4170907697fb1a7429f85391d8632bc35386410a3e472c912856707e60f6c1ef909f0c5a39fc5fe8c931d0603c478f80591f394896488865512a608ac4f682e117fa03c4649509fa3d2427a910c5cd07e5486600191e78c5a3c2284fcecb199630b484f8ef09f3332bc1f94ec38d3a0c8c0db80c88c53140c2808243063a3b0c31486df021e0f8c2e7462985d20bbc18e8243046e0b7c2ec85390a7e140c28f85010b76488424286290b9e19548f388fb11fa239c18d860f1bb6180c2ff8907122612f425b830f121a242c47f84cf03f2405c3298f989bb70f6c6ed51e78ace0a144e588ad87be0e6232ad0bd122118a629f826b0b9a48243f286290c0617e42ff86551226241c454c4bd07e519562ae85d90b76195418783f3097a479c8788a108cab141428f8a33115a22a451489ef12aa486491284d501a60c640a881f705e22644098816d0df61e4c36987d107aa05ec2c2c5850caa13fa3f2c91112a627b451387e502a21354189830f131e48344fd5225897e0fca910c2e905de0c74121823705be14fc281851f0a023eb43f292210b9e0f6c6ed85ff2447276414289129bb73b2c6ed8c2d23d21da2910cfad0fca14fc28286a30b7609ac2e692090bfe244c51489ef12aa1354069831902a207dc90c830d132204c40b686fb0f261b4c1ea817502f60e6c2408a44a43327bc14d89fd05222fdc0788c868fcb29443f289109d870ba4177831d043e090c11b85d90a0a140c28086a3015e48647618485038648842e783eb07d2032c00e809f013a0a7418590ab029a209c2b3897f140e250c4f8813102f22082413ca49131e209c4fd5221a20647da761c2e905de087c121823705be176429f85030a023eb490b921f0b9e0fac1f48ec314a2159c5064ec38bfe254c4f68a0b143629240a8906109420dfc761521f8a0647dc90ed013013e0c34065521b946617fc5185219843e090c11b8f4524263eb490b921b2432244a90dc53f1f5a485c90d8a510c061114519521b8bfe1f9290cc5ff1221485e29f85030a3e3b2c6ed8c2d1e1e1da41dc91e31de14856341921383860322908c539241f1a74353863ea41b04c44e1520b81ba043a904cecb1bb6332c61680f1164d3cd679a84e8a40f0584902c22b05b5480e09c89848dd70f6c08f42c58dd60b1205ec5030a0247ac08790ab01b6173a05cc60f0c6d000605e800101710626005806b03113e76018807d1f3a1fda900cfef09d147fe1e48a18a3fb14e478251fb8d6a183c8fcc5db0c6e20143f951f781b609ea8fac7c923e71fd42ed51f1a3e2361c1e18c50a3e30f241dd8c52a3df06fc8ce51ed8c0e180c52851eb83b2078c08751df87d2477a8f4cecb1de20ef466551e78a0614041ed8fd71057173c41583b2964f00c41bf8057162e2c9c03e51e5821200fc06351e387b63de28f0c15320c1018e0318370975f2ebc19d47698a8a1da26abc26b04ea1f346ab51df84d6173a7acc3df1eb1427e049909ea3b307f408751bb8fa2311e40086328ed300c41bf909b0dc7015c3b387710ed23c9c3718f39188d103e0f1840ea13f00dc84f517b865245ea83bc1f920ed3e360fc8f8c852f146414b46098a5218225dac6af1769458e2909162a1871acc861507d83ee41f28cac54923753c8e0fd8f2296f712345bd5155806a3c6a6c9c0371b2541c62959194a0a30c6c8aa40d581aa41c20c0c18120a1139626784e4846314cc8ec415d82ba08c28eec02f0ec93ede2548fb6a34300f48d051db8d7a2052407c325101d2036192880c8f9b083c3e645a3825e168a36dc4d90db5476601e833aa137149484d51d78a7e08828eac09123a7160c12d51d188e20ed285fc623217d473e2a4854b0d550e5629b8394a38b12e48e251cd8c1e0b028e5c24b0a72094a8e4c09f013609fa8e3d017218e0f5a8e2c407237d441e35c85a1220e330a8e1c01d001e042c0dc80c4a3833c148c08ed8a37f062c23f51bd8a1e141c2be436f80d60dba8ddc5890a6a14728dcc55106e146de35384db02be116c8bcc06703d908c611882daa2c307f406c81ec9ce715141134d259ce60aac1548d249ce733fc15a8e5c9a0b458473982b51a09458615582a91a85393675482ab1c99371e1bf837b1b8d44362f7829ea157137406e81ec927724ec09c89b4a10b127c69b42b985220ae2791c28501a23c8c80a506781a616fc1eb5045840e419a324c0a908f20ed203dc03501e23c6c324807aa027027c1344fad8d3a1a8c3414fa38d7618fa5cbc4d92155)) (q (ReplayFast.packedGroup 6 0x8fc2bc895113d62934504860f02a21bac3bf85cf07d6209a375c90f00f22f4487286eb148d05fe18e82df05d20bbc127895113d6293411190fd0eae1f2c6ba817f07da291c6a7c6b715af07e4274417f93d6054418c85050a021aa448781f702fe275411a80d100160054034806503da05d491281d715de03c456b417f93d60c64351826b0b9a09e413a8289144a37643a084d501a63cf40eb8175061627e4148817f1ae6474c6a74d7593d6088c87e87570e0214142818501141241f448780bd020637646ba85cf18cb08d4005806918c935d62e682750d4615040258ded07de0c2c37589f9052235d2795c00b229531966f690aa820f087c28f869d1e56379c6328caf0646403c2bb85791eda041c9198d831b0a313c1fa83db07a217346bd86550bfe3cca632c21f1e56379c29b869d195e403c2bb857918ca48ce6bb922d8b9a0fd26bbc65505ce378a393cd770e4e2f1a795c21f245a3caa918ccdd1b6648be1568d72a45b15e46f3522ba1de286a914c8e721ca24326abcd571b41489e06481c3208948960d680c2a43f0eec3fb509ba3b605127a2c0471e893cae84d82491e5548660a89060a42b26042d089909e57426c29b831d05be087c281850105d20bbc11f921f017a3cac90c877f817a040c29b85030d5217348fb9013060607b43bf806b23713cae2ad85030a02250c4ee8a0b0c1e1ad479585cf07d648545034f2b81d2140c28f826b23ee0a1c8098747061e1dbc50685ff1b663cac5e885a10fed487e29b85030a0247bc8cf92198b9e0f7c3bf521791ce243490ac1f91e6948461428079127948260989170a3ff0c3c8714f55a3720db400a80e3236e4174181827a8ef73ca4113472d8a8e016c14281f7044e3d54367c72d0ef61b3a8fec2270e571cac14351ef901e467e2e683f0a1c728342d089fea137087c6f34ec387be01b41b84ded813a06b40654de79b4e17546d24de391ce35e6142893c9923271c14288fc98cb35dc5e383f50b9a0f7c6bc837b101f240414289ca8eff2f246c4837b1b290e161a9838508961eb43bf472786f635e21b1cf4106c51766380879b07ae072c0b645a58606029c82e421f8d3a1a9c29c85a50bb2087c3208a4d12a20b9c748421f8a720b7c18e82ef149a08dc121821f05d227ac40789510c1e1c9c3758827948e07e4412c6b71e691c9e05e853918561c9c08181391d4e350a407c95113d605444878de7101e1bac52390e501e232ea407ccc901e230aa375c6a30d3a31922ecc5a50bb214e429f851f0d3a1a9c4128641195e0c8c80781db03fe087c41386eb11ce0a14910893c8dd70b9c74f8e7d0c0617fc0648c910792203c3b58f9f0b5641c42c186ea904f175c48886551492254c4c78131104e0b8490289ec904f342c7a28c9101e241da375ce890dd6378a412c5d90b4a14e42828243043e0c741748825017a209c61581031d4e2efc7618dd98d520a7414d82ff024a07b2413c31d04860ba4177821f046e0b7c2eb882712a624fc3078953017a140c280921f0c6e173c40587cb07d6253c4a284e10b4212147d68954904f0c7412182e905de087c11b82df0bae209c05e85390a7e140c280921f0b9e037475383e907be37647e489dc9bb314e430781510c6e20043a791cd051e3762413c31d017a140c28089ed02a2209c90f85ce904f1a8c34e83eb21c629443418313061e1214413482585d20bbc18e821f04860b7c29c853f0c5237b46158c070a0a147c30185ff104a2e9c40783c90ed63e7c83885ab182a160c1ed811f17c520967a28825177e3b0e1568bf49bdb0b7c18e82ef05d218a410f85390a06147c2808ded1d86173c1e88cbb1e0e0f6c2ff8f331dcd3b0e29c853f04d63b0a7b4c08f07653b0e65d8f071d7603c4301880f050e1d143b54ded8a72379e2828f45104a37667838d39055a39a26eac1c10289338e04f827a8e5f070c222472781d214e4281851f0a021aa43978dd90206015c8be837706f61c9c77048ad8262449a415c13902d91fae274813920191da6187829e8b4b17642ea85a512a2175429c86a70d3a1904526909f0ed232bc1918a4703fe1adc4c6813120ed1da62ea89510d3a32bc191900f148e07bc0ff890f0d6e2634078813109d21f1c3e286ff1f1205b40e7819c8b4b17642ea853f0a06147c351869d05be08dc121821f063a0bbc1748a4d12a21da407480bd051a1d243f5882b1842180c2ff8a2f149e1694341830f0b02160c25b90131ed22f7a415c5d5051a1d243f587e30e8e1dbc281851f0d461a7441586030bfe28bc4068a4f0b4a1a0c18785810b0612dc8098f691bcd20ae2ea85030a3e37b41bf909b101a15ac1e2841d027215146ea91ef19c51da62ea895113d6054429f876910561754351869d21fe291c4568c658c0617fc5178bfd149d22b62ea8bab23fe302a415c9eb12a214147618f45104a2f0c5fc81310522263418689f88ed3175448789510a7e03c445687690c0617fc5178a4f23b60c4c1878a47131a27e4267920c8ed3140c28f850118ca328c3b48cb507b6047c41548ad921e254403c8a090a7214fc28185011d863d148cf826b115a173a8f9c3130191467e14487410e8e3c9c3b78b1719c6370c09c880ca31704c40d34ded9b86151402b919f04d609b458f8dec8bb317648fe509f85ce2542761c6a30d3a17fc90a8a4e8e4f) (ReplayFast.packedGroup 6 0xc8c0ed82db07c6173432a8c910c1e496c14288e705ca485a1f1ccaf07e90896113807b0aee14dc2ad820b0a0a147c8d08f1b0e3a1c847938f430e8a0fc41e885cd101e195411288c5068a0f6c1f183df0b9a175c2ad82e9047e49741038dd90bc6240c1e48eb10556393a2f1c28524221502112c5cd0caa203c1ed851f0b760d142eb82df05d2324418c860f0e5a20cc47382871206205c2ce8637044a201438c8cbf15ee178c3e9472d850a48444e68ba107762e8a2a0cbd9175a3032113c07b044e09241a2422780f615dc29b855b0a0a147c2dd91a11e361c7439187211e4e1dbc3a282270a8217341f183db101e195435a85db0fe620141a282df05d2497464882070c1e376431882ab0c0639546c98e628a83140c28085cf07ea09ac6578207050e08fc2a080f1181e2eb45ed4227975232841f885cd07be203c1bd8ca880f7140c28f807b1eda1cb42ea822722aa1c7479e8f4307e20f442e683db118a099c6fb91d504da373411e8345995e0fda113c5d51eda086c28285030a3e089c1e885cd07b6099c6588c6901320d140228cc9011a005c030824d05d20a741558c84868b16049318c9f0e3a0eec8bf42279eb2329c281851f0a021aa42e783f504d632bc103823d18c2169402d85470e26089c0468f2700520d12396c07b1eda140c28f8501174e331c01a8f1b0e3a3cf47938f430e5a3d6476f83d10b9a0f6c1338eef1bd6380402287cd011a09b40308dd69bd7024c7638deb077a457a76fcf591dbe140c28085cf07ea09ac657823d175a375a396c0711202250c40785cd00c60fd476f8caf040e0b7c11e82e905de18a46eb86b50e592e9e8f7856707ee32bc10382df05d20bbc314407b8436140c28f850104aa093c17482ef044649a42eb85d524521c743908f3d1e861d145d392570b9e08d4648865507a2014c46285d50bae147c1ed881700f6305292bc26b04ea0a1c8ea80f117c52e9e1118ba723de0fc42e69256a4d3086c127822304aa0bbc17492691852331c07888e711fa2444935c6b5102d49a610d825505de47bc8cf85670ca9499e78d871d1e4e0ddc76c92671d8e495486e52679ad23742931cf1b22aa00f464f518fa31e1c721abc01701190d561ab8355044d37ae7008deb06f237c2914cf1b22aa00bc5d34f69a3aa1f3412d8f691961489e017803517512f9e5f38bdd1fe317f43ff4f9b820e3fc47cd80710d3a03240ff832322cb498c4a84f9ba2ca15e410d851f0a02095412782df05d20bbc1118f9b046a09ac872c951121e27ac526828903ee43f40a887430eae1c7c3808f1b005e00e40b44ff1820e45942839227010a3fc48b2922700e2140c28092670b9e1aa41f383e3019207fc88281ed1aee19540a690e5050a48a2872c93d21ca274a933c69d007e032406381ff19c608f41915227a2ca15e410d850104aa093c1748f9b244e08d27cdc6a9001600540328069018607fc7cd52278b9a489c1f9526592a201e4931c2df05d20bbc6ba526197ca09d45ed525f852223fa92ec2df05d232443079217050a484492dc93d21fe274a92cc87b140224044ee8a0d0632183c0a88072a4af48446488655102e239a8b2c69d019207fc0e184ef07ed437601e91649fe300fc04e8ff121b946b601e91ac975b151c5d651e1a3c249544a251e19e0a49542eb8a1723c2284a92acf0519760f2475d417f82fe043a929c127083145967c982308dd300d43749164800300d400086e98dd23c6a928c17b214e433a6e4cc1f1b833af41bd8ed8978737045e18bda97f337c41be8e0097870dec6e447b984361ee45e182a917f148de91b8480a49f29c40d2c1a5038e069a538c5ff0d621c2c3878805103a3f5433b868b14e14936351869d090a1a0a925c1311b35492631c880b0e0205ce0b981c902dd3fde0bc813b1fed310662085d51885491e0e781a0a48b0aac6434e738ea647326cdc4a519863e2c0d34a718baa18c24b9cffb1f2e09ea071c37101c609ea4acc97305ce0b8c4ac497394e20b844b94be19f922f826b4c05b1ce533566cd8cd5055a35a2921c4b12089489604e9224a483028406345ada0260c342d6523f9b1e31641de8da098cb319405e523d832a0c2a7a9c60f1ea641f2671c0df19c53cfe2a28b171e7e15aa5e8c7b917a12ff6351869d17f948ee3019239827234f278ec5ff176213a2608c5ff21e51b3660e8f1d180916960f185a504f504d66088c2b06f2302a039c5ff0d5e034c26a81f70c66202c40087010f36075c89987d102da05c41ea8115012e193c098813500e6060e0c186cca46f06540c58314a29707e48a5523582a2418a8a5c60f02a21adc27487c71eab1bfc3a98805239a05b415686328e4f05ec7fb45418b9a3d5210fc1390c06350c2ea8d4482ff08141f74107843e041c0bf85410e4e293484f8d7c8e4f15e48a545418e4e01c434e86a7195e0c8c8078a4703b6254491a8a4d21fe27ac0ae82db011a09040228540a46b1a7435385770c8d48ce34e91d38d4e190a8a5c69d0d4e191a393c50104aa092c2bb85790a6e2934504909f1d861c9a0bfc10705be05fc03882e905de25446bac9eb149a35ce0a8869d0efe05c40b790f503e204e4523898d104f1f74517477f8c1e1bec380874f10160b0414889f9061e293c375c6af0bfe18ca0bfc2df020e087c2818501063a05fc2ad82e905de)))) (q (q (q (ReplayFast.packedGroup 6 0x5bc08481051eb20fac2e7826b050e1d043a18f270e3e3c6c01e8039006a1bc462090e70a8304743ee814082df1b5c174817f0dae0b7c03881070b7605bc4a78953127e1ae42b3860f0c6e202c40489450f961d8c3fa84e1070e0f142ed416f82de0e9e4f68a4906cb0544179c6b920c105be35a856705e627a430781510c6e202c40087010e9e05bc15482c085e707e427490770f8e0ad48c841899e3e324c64483bb191505fe0bf818922ca1b5a0c4c17f0a1201ec07481070a3e00bc78d87210e8a0a320bfc50900f61b5c0bf85e31bb505fe36b850900f605fc36b82ef0a1201ec6ed85030a02173c1ed83df0a1201ec1e881890dae03a4083851f05e62c7c29b823f0a820e9c5ea8c0118060d945ee43a7807a3c6c38e87230e423d0c3b787451f3e0a1c2fc8581077641c41d38a1b01322f9a2fccbd704da2f7a0c4c6d70a1201ec2fc817f8b9a036c0c4817e8de331745d68c968bf31424083851f00f603a410d85030a02173c1e883df07b61bc412785370aee17e458f8dda8bf317e42a046f18a1201ec08386d7047e0bcc6ed46d78a1201ec364c69d201d17e60178f1b0e421d142fc82871b7a09b46f445f9805e3c6c3908f9f0e8a1c8c3b7837b050e17e41368def1be60eec8388ff1143517e66e28db50b0202643644541978637045f28c17181e0d961368bad1e521f3212bc54706c906262f18503020e01ec8f1810b02060bcc11f85370416147c354826b0b9a47dc671901304ae17e40c4854117aa300c6058c01065216045d685470dae1c5c2f382fd17d9150601e8f1b0e3a3c9c2a046ef87761ffa2fcc07b04d603a4083851f005e3c6c3908745050d095e28182f3047e47dc809825719c61734135810b020614dc28f86a90bf24984604803d1e361c747938bad0312303a2fcc50323ee404c67185cd0216040c29b86a91b8206260c487748bc7041c03d82f3047e140c28085e30b9e0fac1a245e38a0601ec07481070a3e47dc80991ff183e469c6e842f38436140c280824f05e609ac2e78b1f07a20fac76191e3068a178c2ea85f918391b2601e83bb23063c6a2fccee71bf60ca428f802f1e361c747a1820b0b0602641d383bb077e3aec02583491dae01643638eff087610d469c81191de9178e60f8fd91e090d1616f8a0722220ba44a18a0b22962772179c21b049e03a4281850102163b0c8f182f3163e272c4e683450baa178c60a83bb077e301c611804b069230ac21d82b5177d178e28f85f885e7140c8f185011d86088c28f869d0b9a09d417985d50bc617e60178f1b0e3a3cf46fd87cd1dcd178e5f18c150f9a3cf438e8f1b005200f401c8c07177e0d241f7843b09dd0bce28191e30416147c2f1887b05e649846078c29182e161c2a187cd0e661cd479c84ff0ada17e461645e38a06478c1a2c51f183e00bc78d871d1e7a0d143e68bf8868b3bbc1be8ed085e700bc78d871d0e463cf4370807d00b237c43e68ed081e700bc8ee837d00b21b2203dc2f3020e3e6c03d890f01e60d122ebc6b7051305c4112cf510c6503ce4a880710d3a03cc2e689d501a208946578323148e07fc4c6828901662862144c1f701ee1bc437a8f890f92330c527924d2315089616f82e905de175a079c95103ee01c42bc821b0a06140434e86a70b9e289413585e31eb20e4c112824d0c8e08ac52689eb21fe03cc523422581a601c42bc83770a3e16ec11e8225051203dc8aa87210e3e3e7c79c91810ad613d42a285a7079236ea144c6ef0f260f5c8c087e30e920a222f1c57906ee147c7ac83930bc63c6c38f8f392381178e01e803519410d160838f9b00f60bcc2bc821b04aa0b7c1a282e905de25442ebc9eb149a0f9c8a58a46868b147c0838f9b00f6086c179857904aa093c11185030a02173c135822b05be0bbc87240ed81da3c6a179c1071f3601ec4878a0924ca0d1212cc24f04aa088c16f82e905de27ac52690fd02a24332113c16105b503ce11e8cae81db1c843a2828880f71a7410d85010d4e01ec2bc80ed0b9a03cc0388085044e0934657823504b217547ac83930c8e42fc6bb91e084b317341bb851f0d3a1a9c65e839307b6191c6bb8e7f1e3e4372113c5cd01e601c417482ef192219541f3925b050a239c87f890c81e70f442bc821b0a0a147c2808255049e0ba411a800b002e0da414e8399068203cc0a3877d1e2a1c9478d40f38682051c3dc8d051a8e3492076c07b0af2140c28085cf04d603b407985d5044a08f47cc422586ee147c11291550e3a3c9c7ac8393044e0f2486e42279b7e2eb475242258a3e31847ac8393194e498c8cb8bac81e703b428185010b9e01ec7cc826b0af2147c11e80f3006a3d641c9926681e7147c6638c631eb20e4c6548ca1235a35a2076c5030a02173c135807b0af2086c28f8255049e0b7c17482ef04ea03b42ea92290e3a1c8479e874524ae31a42c18f6881db140c28085cf04d609e411185050a3e1a8c354869d0b761a9c9138f1b0e3a1c8479e8745050e0fcc10386291bb203b407580f101e62b9c574926117ee3f4c3e682f3182e0ecc05482251ff903d687e89e081db09d4111826b0d461aa434e85bb0d4e2c045d48aff18d6321c07680f50f9a32cc1d9808f015209647fe82f3044b053484c81d7128e27843ab90fc80f71a74353807b0ab615dc11385d7044a01c41248241195e) (ReplayFast.packedGroup 6 0x19d638881a08867129c19b81390c0e19d421987ab103935d625386070ced31a62ff8c689ae70ab48584d719b8e36fa694c1511a5135a6031836d06e2002c03391b71bda043a694c6b320c134965d884e098631abc25081f921761a2c6184d0583f22ed42fe868b218512ee25d903c99b718cc345866c9953244c47e86af0bfe183c6544cd5a2de18ca659c2fd04c932c630784d10bd132a633b8ca796922062650c6b709d1311e8998c4685f31d3c17c4c979fe6138a17cc75b057a09b417c4c8b80e62642644d00d09c5208624f81f705ce1adc41080f120e9208609882e70d6e20848934c8783ee04c40598d9a817b04c466184a50f8e1f1437f8f8902d6073c5bc4039817a254464380bd007214ec6448313061e1a044a789451266250435c81f5094605e480b87c51f122de47dc812f088a2522644c5b5007126ce09881391365321e5fa803898d70aac61a4c418262480a05ec039017a16d24acc5ff241102f605e905b007109664f590ff1499041e52482e513d102f605e80390a6a0964083920f18d625646204c6b9922195460e8c6585c2452a3ecc7d923991f9635c832305be1f9462ec1f9229613a447e87c50ffa2f444bd830d0626276c4f785ff0ca219ba5e8c1f909d21f147c48131224e41dc0e780f1033917a618c8d288b0b04c406984d50c1e054418c82e70d6a05b45d080730df615743a787930da61f448e683d505ea05ec2f485848c833fd480b4259817a00e429a8259020e0ba45e8864114992f4632a864185ce000a12cc69d0d4e0bac32041078b9a0fcc05ec25907da1a74101900f05be096401c853b0a7a14d490782e90116093c05e810704f205bc2da83130d0211145e88c0f1492263c8428a3097a348ec5d44bcd9362452c4cb4ba993c6452c51647b99a0a2ea45e68db0874f1ee45e84259807214d41d38c5d04b232bc16f920f05d23192634c66f0d1618ca632ca09121e29344f580791ae5096662e83a7007214f429a859b0a0a483c34e86a71412291c4878a4d03f201e435b90ff04b2459427489eb06461f140ae81db03fe1ff404682d9131a003c3b48a4f094a318e2ff867698bb0e9c01c8bf518b91dfe52689eb131a05443bf81f118453186340844498bb14d4907869d201e0ba416f8c41948e29348a589ea9857159c8fd4c29a18e419a611c13102d92f3615682b51ae120262ff8a4a874f00e429a83a71012483c8cf865490130e9c40491ee90ef21dc92c48098072166c29a853d179a0e9c4048caf05d2467c2b38caf05be00e42cd85bb23f63242404c0711012308c50390ff13b9308e2dd8567180248b460e48098d3a16ec174824d064608ac0f78c1d1012203a60ec90d050a274a1d3c039074e2fd682d85b48d9f1b3c5d643a78d3a403c8888bf505d22f3416f8071074d0d961b289ec982f1c0440580b8982b0c4c2da4bf58d3a403c17482df0072166c1a285bb0ace30048fd89e8979b00e429e853504aa0b7c17482ef182a305c1038629182a47bc60b8207182a00e429e8535049e088c12a82e90a7614144198567049e324447e85cd04f208b403c91b91bb204d45e682ab17e9305e60a80390a7a14d4127822304aa0bbc174859b182e282c01c853d0a6a09541778c150b360b7c174824f0446305c4888a4913da01e41b24c178b76305c35a90fb0eb2277260bc83311fa27a40fb8808982b00e429e8535049e095408385cd0b6a1a0482283ee981f04c449d4c0d8d66127480b4c0983b211fa19cc35317be0ce43d881cb0f320f5a603c1fd21550ce60a98bdf067205c2601c4bd088930060fc805297f340b42da4be7828a48ea5f2cd151a420de469c4be386a242fa5efc15317b120860e7882097bb05448e64bdb8d6e1d625ecc3530c1a112a5ebc7fd10051d660fc875897ab1ae42744bc38d7213825d4cd0519b52e9e6928cd49747128c8134ba18d6a47e257fc39f07a92b9e301863290f7074c1eb46cd9f921b32419c56724d520262b380528e5b16940f646f1a21e032a315c0590c5646020b7c0471d4d041e28185010b9e080c174823d18c901ee30782e50c6d014e35c91f509d100e601c895102de142403d808b020e086c2bc825505de05bc284807b011600e45268107043615e412a82df00a60ba437840f594661284508408189d21f1c3e187530f260f5c07a8a26807314240b7807b0116041c2bc80390a3e03a41bb80810daf30742ea8c1e810300bc04040398a12041c10d807b02de022c2bc825505de00e20bfc3670b9d00e602980390a1201ec0b781070436022c2bc824f04aa014c17482df04460fb452489e90d6a43f430787570e9e1c044008173056a18ca01cc50900f605bc083821b011615e412a82df01d2140c28f85010d7241dc01c8f1b0e421d148ef828680a71424083821b00f605bc045857904aa093c1bb80e90a3e14040178f1b0e461c84370874500fa0a1c029826b05d208d20b7c50900f605fc038816f12a21b5c38bc2df22220ba46ba46f19ae627aa2a0c12903d905be284807b02de1b5c1a2869d0a1201ec10186d702fe08f4124808701d2041c281851f0a021aa408481051eb20fac2e7826b050e1d043a18f270e3e3c6c01e8039006a1bc46208541069117e62d090f08bc73d440b8416f8dae0bbc0bf85090dae08f4124807b010e03a408385030a3e1404354869d0406)) (q (ReplayFast.packedGroup 6 0xcbc22a435982c20b747b0816f84320ccc2fa851c820f0b8447e405580aa17348ba40558d3a1a9c02a82ef020e0bd4503410785de1a7435386b9020e0bd44a1410788ba041c17082ef222205bc1a2890082df441417781ff068a2f444bf410793ba02062bd920e80ab05bc2e6845d0b8e172c13580390b7601544a78a071446225444889e9146e292444981071dda1ad42f08081050e24343a0874301163cf438f86df23c608842d98a1708c6088c87e881706b21d5c2b1855d03961e6c57f871888c7080c06d845d0d521bc42d2800b001e43821acc6b521fa205c3ab855b0baa1c041278d5723ba05c2040c94f0b7607dc35a860f0632224444a807314960c4c4c5813122e205b430087010b0a202c2ea80b880ab05bc2e6845d0d3a09ac2dd84cf0d72015451d8953144e27b40a981f90632184c27487c70f861ebc3a987d10892112c1fc835b06b2020448891fd201e0b7c8894081899e1a8c2dd80d321921b4c1cd846902ea120c52140558d7205bc2e6845d0d3a171c2e5826b007216ec23180e9201e0a1c16f87410e8e3c9c3708055128e24fc7cd894b1bae17fc70089550f8e0c4c5ea81f5126501560fc8eed20c2449c016807d00aa016402b808088c71ae40b785cd08ba118c26786a30b76251c49f88e712960c640ab860f03f6034c27490c90f8e1f0c1cd87af0fa21b4c224846902ea0fe4241894c88c71ae40b785cd08ba1a740fc84e90f8e2014231832303b207fc41581f909d21f147c486a30b7627844f288fd12f62d4c86483f90736120c4f3846108ce04c40d0446388ba0b7c8a586b903f213a43e3880513ca183431b85d518b9117617490a904563d3a0b7c5cd0b9600e4353816f220a0bbc0ed834508b6018c1b8800b045a3c9412543458d3a1a9c17ac57b0c8d05be17a86a71eb21a7401c8f691416254c52489ed0d720d146ed840908b2076c0f3832305be18a404586df071205bc220434582a20b8451881f90fd50bd631386b500723da43538f590b9a16ec3938345129e281c51189e9020e054430782f5121a080c06d808b0dbe05bc22e8a2d1bb610241c4844088bb180c09c86330bb2202a17ac60f02a20c6426a86b50d4616ec06981f720ce1e5c3ca879d0f321d4c40287fd0e121a5c8e6817505ea27dc186830f1316292c404817b0c6228fc2ea841108fe121433b43458e4e1a9c7ac869d0b9a11744a18821068a403a22ec72700723da43538f590d3a171c2e6826b0b76117423180e9201e080c06d808b050e0b7c36f874707120e2c110816f0dc216cc12782230dae24fc4a2860f176210242204bb19a4a252236bc6b503f202046f386d7005e015403e4463899e1ad42dd86a71762102422c814d03c220844a3893f11ce0c6430781fb01a6419c8e3879d0f32121438486971e92118c4a64bb18d6a20844a3894911ce30a46fd48218d6a07e427487c70f8620143c98821176220ae17287e58eb243fc84b80b888bb1c9c35a80391ed21a9c7ac869d0b9a09ac2dd8ddb08ba251c49f89491bf61f0c3c99067050e239c3a0900f1e4e0b7c3f2445d8d3a1a9c01c8f691bb61c9c35a8f590b9a16ec22e900f0406036c04582df021e05bc41582230de203046208d20905707e427487c70dfe02043ac81d31056278a22ec6b503f213a43e187930f8e201439380391ed21a9c7ac85cd08ba088c41090ff00e22ec4172909501712ec641082df2295208647e906713c11c9e35a80391ed21a9c7ac844704d60d443678727129e27a40838ddb0c1e43f4516874f10022b9a393c44704d61b3c1a880391ed21a9c6ed83510d6a1a9c7ac84470d3a173413585bb08ba03a4807828705be1d047a08f270e4e251c49f89490fcb180c6eb47278eb207e465089e30f8e180c09c88050c6a44e483b445d8d6a1a9c7ac869d0b9a1f9419181ef03b607fc274845d0f8a10447c48727129224cc86f894c8e4f1d644f1897b13ce04cc39347e58d6a0b7c3f2893f1292183c6fd860317611f9635a875903f223f44f18ca10c0620843e3897b100a07fc31a85d50fc93da63538f59088e1a742e385cb0b9a09ac2dd8893112e1ae47cc8f9b1ed207e411186cf19421f0c3c9906707ae37ac067900f1d4e147400983450de347dc04586df013e1bc27cdc847109214727ccc8a3114e147244bc883110a1472449c893112e14727b4cf691f9e21bc3ac88469ed321243ac88709eb30ba49034f298b8e00e476b85d50b663b62700c61302ae1a8c35387af0ea6380278fc2ad1ad93bbe0fc8133201a3fb251ec15316a643cc2149126946b28845098987147a40d451a47ad8c1a1eb440086369dbf0d1c7e44ed18b9a0ddc1f84ea582723a92753c217042a47da752c6032491393e6208949027624ca700c44921620fe414785f69bf72f545e18fed03f212744998df7862625526f9c313028918e669d912b187d18d631c86850c6937c62fe8def8b423c226f5c835106214726edc40908a937662048f609b8b1acc6e24d258d6e180c24d8d249baf1adc3078633101620043e5879b0e9e13a40e581c907ae2eb416147ab8f8e180c3d54dcd8c1e02e41488f35100207243a791cc988f183c6234dc5894213826e0c603243536fe24d849d143936d63e387c5100a1ff4319868b1fa936c61e58c9a9513028c1334a859512180c5424b498c062aca3d5c60f1691) (ReplayFast.packedGroup 6 0x70468e4467949a1abc0c18a4e870b183c0a88055026e1804517435986b229321adcb171e690d6635b81f906b227ac112c15105ca025e30786008103015401c808112a2243c44d889f1f9e173451285cb0d3a1a9c04b8a4706b6293411291210c7e28e4176855b0af6054c4f58a090c2601e41c2435b812e291c48781f70b9a289406984d51136227c7e785c70d3a16ec09b835b1472054c30687dd131a16cc50c80c917fa02cc57a8a4f0d5e117425589eb1972380425887970e0a1f4c520846907a90d6e2e68a2509aa1a742dd86a70ac6102422c89eb08aa076c18c860f06a213bc8ed84b1149e29041eb86af0c9e41a204bc90f03ee226c44f8fcf0b9a28942e5869d0b761a9c04b82251472054c1ad817514110d6e06983530d0e0f5c22587930d0a420a112c69d0d4e16140bac57b0c7d025e48781f71136227c7e78a4d19421f1c04b8a3908ba27ac1728e00812f1734512890f01a616ec0fb8a4d19421f0c3c983d706a2226c44f8fcf0d4e376a040c055121e28bc040821f00aa254402a8a4d02ea025c51c417580aa04dc0fb85cd144a034c01c889b113e3f3c2e5826b0b761a9c223856313d608942b189eb02a20c640fb8a2501a613541bb817520fa119c52786fb082240b43698a4102f62632112c1510c1e0d6c2ec8a4f205a2634099816d0df61d3c3c982248bb31abc2fe863286b7202c400879b0e9e08961eb86cf0585025e04b8a4f08ba060e09b83130efd025e01c80551136227c04b8fce826f0b7c65740978bfa1abc306815303ee173451280d309aa227444c85bb08ba27ac18c82e51c0245c43cb87050fa60454099813707ae0f5404b864f0ca20d6c0c141758d5e17f47ac89eb05ca183c112907c8103015401c81750b9a02041fa45a5893e04cc2718259a01605aa0baca47145e226c44f8fcf12a21734512890f01a616ec52681fb0d6e13a43e1879307ae1f1c40286a702ea28e484f8a3c82eb293435b890f04d6111c2b189eb04b21d6403c86ce80ab015410f81748867004c01080ca86ab34ec2ea8d38843f081c88242098baa3af20bac055195e0b7c22e869d0b8e172c2e68039043e289c7cc89ed12a6054410485b314362ff452881750fba263a0bac1f1026205b481184ab206a0684521817509623d22104c209043e254c02a83ed141600e4518834714360d54186831313f62944915865108650d565188a1b066e254c09c81451a29087e02a8caf05be117410483ed0b8e00e42dd821f0b660d544a2893f128630ac2d08bfd12a90d5602a821f0d3a1f7401c85c700aa082410f85b3083a1ad4074826b050e1d047938caf05be11742e583ed0afa081475385cd0d3a1a9c6b484ef1e5212f42588bad0dae20cc43e83550bb23f3a1aac97f140a07c409891710bfe2ff4506421f8d6a015465782df041211742e5803907da15f42e6821f128e24fc4a1894909aa183c30185670c6620042d28933028a04ec6a1421f841203a413582870e823c9c02a8caf05be11742e5803907da15f42e383550b66087c378cdd520890e060a8860f03e218021aac6b50b9a09ac2dd8a0313c6287c2b3883301720d54615880b0ec61e6c1c083d30776284234bc38d04a919de2dd830d096a25042f4894c8c531eb45ef42099da208222d2c5bb061a0c4c4a0913312a9082602a85cd0b7608245008a0b1202117465784d51286277416f815110ee0c4c187897f241a27c2104c055007208242d245f99d2639e41e48c8c8b4b171c2e585cd0d3a11746578207128e3e6c4a988e7127e0b7c35a80d30bf2252c2d289490fba476c8228933128a25542589035129916960ab860f0b9a251c35185bb0c0618cc40588010f661e6c3a7844907aa444c1fc83fb0736088c4a685a5090517e62e682070b8e1a9c8228bf5128a484c3148ddb23b612c41c485f912a918a64a48dd50c0637c469e895502760c4c4994209841201542e6845d195e081c16f86290d6a32bc16f8eed040e1a742dd86970fba476c8228485096228d436b83190cee24144c18a2903ee256233bc6b50cee240c48985a1195119de06981f70c1a134c33b813110ae214c64546d793c225ec4ef89ef206a279a34bc6b5195e0b7c77685bb0d2e0c6430786d70dc31b840fb86008dc3183c30081390c0607c431988f110060c343a582b911fd1b5e4838a1f110e222426a807314660c4c18789851882270c4fa46979dda23f44f289e303ee1834300467782da45c437d85ff0da626440bd8a448c0304e43018cd48ac708ac0b090071ec1082602a85c70b96173401c869d0b761a9c22e8caf040e411416f8bf50c52484c10486010cee1f746ed840923b612c41c5838908b20c541d781e705e2178435a80390d461a9c2fb844105fa41bc13d8de70446082c40b85d50ac61574774917b1bf919de8228dd50cee48ec50f4677a08a375435a8caf05be135430781510632411491d8907110e22240398a331f520c3c51585e913e918064ef86011bb6476c258838913de17e61d785f88c03278c6ea923a8413118c44b8deb0a3a085c10a8209004621bc417827b06320544307807303ce22ac22c91db0966106216ec15103f20b844564063845618040b0806305ba05bc87b460181b608ac12782211e4a043c00681db20ba0a5416e435984560d622ecca030b0b1024233c45908aa057c1b844638666))) (q (q (ReplayFast.packedGroup 6 0x7d41c242f982f23ee20c1c1832222018a0c1c05500c61a7480782df0ac6275c11289ed02a2060c189830d14a227ec50d922b0d62194414882f9102619cc6ba84a114621f7452441838ac61a740318055044a27b40c1850d0a26173c4c783eb0bc229222b1c06300aa060c28685130b9e0fac03180550b8a1a7418683130d6a403c16f8563044a18a44e98a4b101227dc88089e90ca20a440a8866f05f2204a2b1c69d00c6080c1868313201e0b7c02a81830a1a144c2e785bb044a158c14c8125030a42aa2e2c06300aa060c28685130b9e0fac2e2456183f22ed21a2cc1702d9060e1a28039030615844f6865506260c3c4c789fb14360a2c0f88bfd02f228c47d684a91f7212cc30946558ac21a740318183040629443588655143648ac3ee8a51131e07c409884ab0d0a290c0bd8675219d1a1625884ee8cab018c2b0803914a2171c1a289ed030628c4303813907a63c840a2830d13f648ac1488e748ac3060c34e8063201e0b7c1a2856106260c343ee86b51b8219540a8860f0c661ad440088030e9e1ff48e6829113fa27d44f985a11ae9195601c85c700c6278c4f789df0272129c2d083d303823c3a2b0c1830d3a018c1018561102a00e403181830ac20a2c18786b5068a16ec62081451f5a0f4c259860313c627d46588a2a8ac3060c34e8063201e0b7c1a2806307da00e42e386b50b7615840a8865503e204c4342816d0bfe1c04506880b0d0f159c05c4655a42a1952342c60f02a21ad466a8131242a3c2232acc2b12fd158601c85c713de277c2ff8dee87a735142ea8d4307da0a520c1c69d00c6403c16f834500aa1a8c2dd818307a60c4c186829b0ac2275c52489ed14a227ec35c81f902a2194414890b705f228ec3e191c52232290a2b0c69d00c60c34189900f05be01542dd86b50ac218a635a869d00c60c34189900f05be1a8c2e5c1f909d2452c3e389ef0b9620142ff91c5168627922e5c9ef13b6279c2ff8651091642ea1e9c1830d3a018c80782df068a00e42e28a49131e27b409885cb061e27ec1e98179090a12dc5bc861394861c1c3ad90c48bc31ae416e45cb931e04c452486b914a21726252839e8b8b1a740318203201e0b7c1a280550b8a274c4c589e903e2054409885c9061e27dc0bc8291239a1d5c387870120a206740b48a23015e01c490545c9868a1a74031900f0b8a262c09889e90c1e05440f886b505be202466a45c78b1216c22e2c69d00c6403c16f85c50d3a018c35a900f05be04c41cf84a313be1ad416e45c5a29625ea0c1c69d00c6403c16f834500aa16ec0c18313061a0a6c2b1c5630acb29245188a5113f6181c32890c28ac71ad4234856193a627dc4f48a4b10120c6c148865102a2183c5ae87d888d307e42348a33012e27ba234c4cf0bfe34144f18c4713e9060e34e8063201e0b7c2348a491462263c35c818288d31ad434e8063201e0b7c1a2838103f211a44c2809712f511a634e80630d6a403c16f818317510e06516898b070227a204bc151012d119e10a821905ad0fd67f7863487a70a2c7d6439f83e2405c3e387c50dfe3e24923816c870b12942ff835b9b6a405a1acc7b70fad0d1603183398d3a089214ac5490af90a2e2c485b2844b0ba4807418383f204c4777849f1fda073c7f940638d3a018c040c2ef23a5018e02a8de30caa089460e808100aa1a746f180630caa089460e86b505d2060a031c0550caa089460e8de300c602066328c9080c7015432a822501023764031422580c6015434e8caf05be081c6f187dd051613bc0f88131090a12f4258922314e206840bd89d1050a242a040c0550caa1ad434e8de3183a319464882e90102060e19181ff051635dc0fc8bd1026224240a991268103015434e80390d461aa435382e902ba089c0b082151fc6060c2e2858901020dc422d408185d242fc6bb8080834f0a144e440819d2617541c58e9080c701546f186a700c6020488282ef043e07bc0ed81ff183a1ae4145849f02663fb43e387c50dfe3e245bc81a702f208940e78eef02d603c447f82e119220a5416c428b92f20a14478422580aa378c0318081043e3074177910503fe07bc01c8345101e0894648815105160fd42e485c51bd50a2e14280790b4a25e2112c0550102441434e821f05de0d140ed80390d461aa435382d905b608647f181830b8a0fd20c1cdeb0a3a0596142886c810301540318de30caa1ad40408caf05be0ba464881510c1e1b82040c0550caa018c34e8de3183a020464882e9064607fc5f340819bc607e435a822480c7273c142890680ab00e41358055010203a414587410e863c9c03191111136227c7e785e10b9a28942e385cb0b761a9c5268165148e0fb450485b314322ff452786af0b0a28e44a88353113a226409b8bdf0c521ec42b285610f321c6c1cf83d282cb2544526889b113e3f3c0fc8165147211744f582e51c021f1c650416583f2293435b889b113e3f3c1358dd913d60544172860f20c20d6c3ac40638102444402a80810072018c4a88a4d145e28e42e68a250b9616ec0b28a47026e0fb4504857d06da3b7c19c416582a618340fc86b708ba27ac172860080c701544a88055149a28bc04080391136227c7e785c70b9617343538359148e0fb4504857d00c627ac233838503e226346578717030605945278a19068e180c19b84a71d8a) (ReplayFast.packedGroup 6 0x350e8c9833a84b307e412c4d31803e3f3a692c5350b6534866af8d179c760ad46784cef8a7644fa676c1e108fd33763de876a9583125c2518ac099ab335467c842b19d53356217842d1c4132a63d982da9943036c0874c9d8d72406c2ee47d7a3d61ecc3eb46d383ea04cc36945cf8aa20f7c2e74c8983f2322264ac42b067d32461bf837b1dc1322e29d828a964f09b45934c5d8a5614946d74c478a4e14b42998ec6988338ec2188cf09853011c21b90088abf33b46798ceb0abe33ba60bc00f23312f7e7128e1b06f62fa25e8ccd902ce35f2374cebd1e12109477b45318a621ba25dac52b1f492ec62468a948b8b0b942e24ba997aa159c6964ba38ace177a5cccd31084a345a5bcc53321b92d767088b559c6e18b471d4251842a084c1284b438d72407a58bc32f065a0e6257fc12d08812bd686d84c882ff15440bf4a5797fe03c464a4a3d8d6e3c7251ac6b724022d0a502c37b193528062c883db075d230e46191cc93fb47340e782fa93cb12dc341481183f62792095cc9d025620441e583c71d5d27960598ba280e70b9c306815300e5025e0fc809693c320a487b49db80b608a204bc0972495178e0a985e321e5270e098815105ca0a440bc89c317ba1a3c461c8c30ea127462d0912e92b312d481e494784aa0b2c127470182a2205c05c822310161c04127493b850a295a484c1fb19411aa635487eb200608d2482c367217d22b62ff863491531684750489d89661a0a334c7d10cd218ba380c7012101095e02d8256913300fc046489783f6209203fd15700fd2226091843c910f004400f80c490f7160c00448778646076c16d482f86f246022a0c6a9024a1502415c1f10dc1175e0fc85d690430ef468d4815a45e33723d6c7ad1275204e74985d51d21203e2a191629013016436547eb80d21d02031c2e700c51f966e8826d1bf91f6675f82ab1ca11f5e85583ee8fa714dc14a47b383b622a23ccc5010f311ec63a0824e8f5b303c09d896e852f057414b47ab9f9615441cc47998a06173a3cbc4ab09322a8a3bfc52b1f391d0635186a90d3a1d023b1c59107651cb604e809b03d909de02580c284eb1aa413a82770e590bfe09482ff0531019e03383708eb318341a9887b08951d3605381ec8e833f8c11a472783ea366a38cc1a901951c5e09181408e2305bc220470586fe2e92370c1310341195617286548daf1abc25090168da7127c6444685826207c435785ff0b890686327849902f606821adc5ff0d6e0d6a33bc32303b60b6233ac1530c1a19ce17386008cab1abc0f881330c5317f42e246138ace3c122f4c4bd2089172e0fa90170f8e1f143a98f890586073c5aa418385ca060a2e3c1510c1e3d522b2c217042a086486b42bf8522250201cc03901031a7404041378aa23b0a02ac2150426092a01cc2bf00aa00e4526405580aa1a742b287dd00aa04dc02a856500721a742e345c98a1a144c2e745c7945e32bc189830d149e37044fc86af0ca204e42e38a19094e3f5440c874d057208944f545c7921e0ba40fb85c513d50d6626a81810ca60d622b2c0550d3a081c2b288150aca015410380390d3a263452781f1026213bc24284b1148205ec32781a183421c447ea45c582a2183c66a456580722f9c51740558072254401c8055149911a635981310b91015601c8055148d0e7e739870480ab015401c869d201e0b7c1cf898d0626293c2ff8409986228621cfc69d201e0b7c35b8131073e0e162518a18830707e46508fef0709015601c8a4d00aa00e4523405580aa060a1c2c6b70fc9060e01c818312a10e06204845883071a7419181ff00720b9c35b890f17a2263202ac05503060c3418982df0d6e133c35185bb070225544a082e90ca224fc85b860f129617a48e2894c87030c3418982df0d6e1a8c17485ca8307060c15fc03912a1060e16f803905d21dfa02ac05506260c340c1856512a5060e34e805503fe0c8c1868313007216ec523818311ce25244aa894103f6127432886032175060e35b82df05d211a202ac03900aa293204bc0f10179015602a803912a2051462082e71a11015601c8a4d05d20b7c02a8097121a274c4a7898b13d207dc068831b02620e040a886890d5e05b452586fb0da605e418789f6812f0b7c35b8183126626144bd81f9012d060e35b82df0306252449f87ab1fd9060e16f86b7007228bc4f581511ddd018e35783848073060c031869d0b76403c10182df222200e415f83ed044a24fc4a989451286183c2b383d3102a25521e9c6b50bfe16847418630857f00e403181830d3a403c88882df0d4616ec15f8313061a08944a7893f12a625544a084cf0d72183c32885e9216e25348e2894a857f015403181830d3a4444112894f127e24f449989530d7207d41e98955061e25040bc82bf09d1158e0f0814a857f0a443e387c30ea61d6c15f43d38bfe12948838944857f0afc13682f68073018c0c1869d222200e42b183d30626171c112893f129225544a989450c1e180c35884a70b423c3c5cc867687a7158c0318183222200e414589491266254c0a2860302760f4a2b1c06303061a74807911105be16ec2b18313061a08944a7893f129225544a98941099e1ae418c860f0c0619448dd456380c6060c34e900f2222158c187894f129224cc4a98ff71281158e16f894f126625544a986b9070b)) (q (ReplayFast.packedGroup 6 0x159c6e6479f8f3e44e243dc02b200d11de2c984770769112e1ec8ee088530d0c7fc83b0880b02941ee83b087a31434282857c816311dc4614007879239441e580070162340c6ed843b1ccd02c61e18e5f000e340c1e58e670722406421d85030a0a14fc7f28e6907260e441e883270786150c7328e6b1ada2fc405885e501563cd44648dde87a3001c1e183cb212e0f440048cff0232396a1e8ce611a02046621d8dda8013468c1ec834b001600348ad8370800f001c84b83c300120034003834b1cbe468c72c40078012001c01983c3212a10d473584291ada3d24841811907260f445f741198a8614a4193808f0232179472f839301562fc46ef8059041e21ea004c007079642140048e6487a3401c7034009880a0f442bf803307860cac08c8d6b00b2112c7a490831cbe14842a185971cd6377c2f2820f012200226b5ce5907a20f0c72e82b51ad53976281850b1cba0e241a5800b06e20f6472f4d6b8a06142c1c48f49069635ac005845f87b20dc2202c3d10a0610121e8c3d1000e425421a8e6487a342041e884059aa62fc21e8d08906ee001c08c841d0786426402c8e6b1cbe420c1da83b30a86117c1e8836122b2101284cd089212f0e2472c50899e92112a842c4351ccd420629f844b9ada10a615a8e6a800f001c007834f0a6e140c1a4801d21023f9c1e180b1889639a2003c429210a001c8408fe707220e2473480331ada39940588e58800f42040388fe7025e166c0578fdd068e0d240038e64a10b42141e183cb211142561e58e66885342141e183cb211239942148e6a8163082c8ee832b02320164079871d01621b1a844ce5f20ee399a842d0811fce144c282834f068e00341e1908308970e2472c8d6d1cbe0ecc22583d11a8d420e1c88e68a103439c5f8507788e2106283ac22b050141c60a8917717b941a624c925093c327847bb505b9dfe175478050558a8a428a828c197029116be29a85ae86eb128482142f989520be20e5c53d04a905f6229837481ff01040be40f981f2072c07f4dcd8d723732826c31902a21c223d2c3bb0f49274635889d0a097039c2f892528e9b098c051874c9da303442e0827120aa03f2696c2eb0c36191a5a4c2850b821ae46968e00909b3b443038b489097213442580268ae715cc2bb851c9caf086c67e8e570552347281ec52b0a4a14bc78850279cf23a342138d08a04743bc52645178a2e14242d7501f8a020dca80dc50b0a0615f2141c217050513de29684f71b350b161628722a01b160c2d5500b933e2a6c2528a969e9301447a4500781e237623fbd09d0fed400e08c8429080b179420249fd8a764502400c80109e613c43bdc77b04b5200678d88010e3a13d479e825a9003463c78d46eb85c60a44307865113fa200437541c985c60a440e449fd8e9e1d6c4fe4ffd80f205aa7fbc1db06453fd630c84549fe704e40fc816c9e9b00fc7a64ff1a14e19c2342c2e70d093fb626691249fb315348a34fd3809e0d3a7e5cfa9170d3f265b1842508562df42388b869f8f00348d54f5385ca3d4a7e0c65b090506560ca904a8cc31974330851c9e9f14bc7a74fb98022008c0a144af8a96187428e419b874a066c3c587bf095d3ec67ac8b369f5310bc5904f85856a2cda3d3c7a70801161e01b83a51f020cea1d5cf2f16e5026626a84d10132161c1d54f698a1616ca3ddc3a30f7612b27acc2b516410e9626a84d107493d562158b86895b134426784ac9e9f109419e8fc70803134426985e508013d3605080268fff134426984250bca3d343ff44ad8cd612b27a6cfc708013d2629f834a87471354268858107450d7626a84d306b90e9604983a48f773d0c3dd417d8246009a04acf3d012a09740be86c69e6f00ac03e4f358e3a4772225c77d0e4a47721cfc0511e6d04565ea90890895044e08a8113022e0e7a794c61b0d553c7630586a70586088c140434381560d0a770c06d1dc13c66008801f018d3bde78c82349acf145428385b699fb359c15a82ab19f91c360fb813101660694385870d0dfe1bd40b481d301ed3bbe64d8ca506f232ea641cc570556320a770c55906e10c161828fc09acf334c1568d66950b17bc14d4a83950a181c2ff8a829dbf3b7c46c860311c53b7e30385ff11ad17c62f885ed0d553b4654d85ff15313b0e21a904096bf2d7c0f646178c2e185428e4eaf9d1a3a542128e789d071b0c8074e7383ee4352700c6b92229313661782ad189937ee7c28e449be3113c03583728827104c2414deb87923ec26f3cbe91c6e0dfc70d4de38aaa1aaa679d1cf0af90d3629f834c850708541414ba38d6a2e8a3acc5bf0d6a159c2ef87f30ff21ebc3ac4bd797ae19ba3acc79b0eb13106125854f0af921f66208e1a90f321e443e802680cf14340334cd599aa387471f843119e5376e02783489187164c1d745b18b1616c20e4c1c9038e230a5d4c6b51751376602c85d50a42150c1be918488df0e742df86b10b42125432785db0ff21e0c3cd846f1baf07441ea4dc18a7616ba6d7c2851e9931762998c5c985306fc6144bb58b362ed21c0c61d07012f761728bdc8b87170c8264d9b8a5a455225dc65b0975089e31182269aef16448f14b1789aa42623d0c5350f411eae58b87aa9aeb0f7c8dc4d319c2a383c1e48c6e8ec717341988d310ec535a675c8cb9077a3b926abc3bd1cf1) (ReplayFast.packedGroup 6 0x326a062cd6906663aac1e08c9a804b3dfc722401b87760be2009c32f065a004c36680c5237a006c10f83f680370314197832d00261b3488891bc80270314012801b0042004c43c433387720f1c65642f9879232b217ac5810776169a0a1c1431c110596295921e82870aac71d40c5865e0cb41cc889f02860bd417c80c502ca0cbc1968399113e050c2bd855b0666118c1f383ed195e210c230883b05be16fc5d044638a32141c28a850f11250cce0628377065e0cb41cc889f02860bd417c80210a2a167c1998ea3180a01643658d89047609141338dbd195e37a413688b286670cbc19883330776304c7718ecf00b245f42128eea875314cc78d42f98a0e145423285b31c710bd61bb88c707da20dc19680c5116232bc142824503df386c5bc8d5e8287220444f86b9065e0cb41cc857b0ab6050c0f78bc30f921fd417a85db05f2168447142f9865e0cb41cc857b0286227c2ad81ef17861f243fa86b90f8a3e2419883330752118c46e8195096e1b6c46088d710d207d417c446383de2f0c3e18793018a22d45a480d510860fa446942f58b8216fc17a43a9865a0cc47728eb90bd60eec46e85db073a170417ac8d3203222d20f7c4850942122447185eb11b9050e44f83310286202c3e58dc517aa2f0c6a781f50912211442884bb109d050e0a1860b0c1a118c4454143913e1ae4197832d0732156c199863705be050c6e28bd5178607bc242849b064610f435f88d882870cbc19683990ab6227c35c862f09be0ccc3e182f5083a126c8038d2f0b7a050c26383130989050e20e832f065a0e64012851500260ccc1d486e90b5e1b6c0a143a9875211922dec32d06620ccc75584251dc51196196833106c3386c1dd8e2885eb1f243fa87c3113e1ae4197832d0732156c317883508ca0bd41dd83a91c350bd644f832f065a0e642ad83770bb616fc2de82f51ace307c76c8ebd00b200c429783611eea0cf217ac2f50bd612dc0f188ce8753227c35c84cf065a0084009833106660eec1e185d116c2326c3e8864b0752032a232c32f065a0e642ad889f0d7218bc41a87c90fea1f0c26783330c020eec5b08eb31c3617443e88465111d1806197832d0732156c44f86b90bb617043004835913e0cbc19683990ab60ddc1988c131d563b3c02c852f22fa2d24300c0c510d916de2ff8e3a88c3182c3068463107d10ce35086990c85109e2a389da860734bc75f8d3d084e3be217ac33106663f0213ac1c10881031606282f50b6e117413a902f062a036c23083030865118606d827508c20a02219c0250406006c191869b0d3e18040f64275840610cc13a86a7004a006c22e860188c6058a219c43301b609ec34e900f047a1b7a2dbc2f5018a0c3c01080db20ba1afc8078461847a10cc36f42f5818a07f40108515065a0ccc18982f51fca0c348828269205e16dc01c84431dbe118217ac0db00421454887830d04d240bc34e900f047a070c36f40c591aa031442482f503fe0c4c88288af114e1bac186887485eb20d44338025065a004c19982f505be0bbc43488450282183c35a81f702a21804220886085eb20d44338485195e219435c90150f8e1d4c657886505ea44144348c6510890bd6657886503ba21140a882e118ca418c78e886910b21b0c17a484988ba21c2370c1ff2209031606286e08e2b054418c871521a11b8641a81f32032146428385150a1e221445784d501a6117443886e11126330c3e78e33209a2122719c331066605ec0bc888f032a21d2370c8af032e146428385150a1e0cc4199821f062a3e6c7cc81950dc2223a062c8d5018a38cc16f85190a0e1454287889308ba0bbc4388f9922963e6a719c0c50d7e146428385150a1e0cc4199832303b219ec241889f111e224c7cd86b902f604c432040c5832e20d480c8021002603142598331110a223c82488809c5f05e486848d591aa42022dbc5070a2a0cb419881bd0b6d2356189907888c30cb4198833319aa38bc71f8e3308c2235283cc5070042145419680130662031c2dbc5b720f142060108013018a4202662cdad1ade0a9c6bf4c83990633122f5c331066617aa840c5070a2a16cc196833120f304ac440503ba07641e43e05049873a02cc65650198b9a0cbc19880e707c9401e19683331de73bcc75c84251e053f960c590b4919f0cbc19885bb0b7e0f944674f4781ce3d1a7b9c2eb0c360b640ed8f729cdf417c6ed81c49a7f34fc73782ad1e1d32762d08c9c9f2747c491f4af595ea133279ac5f1083139964fb86eb13d119060fa848d0c8126be24484a3093626ba730d0490991326664c8c53006e361a64cc035007a326267ec33707052fbe67e8bee8b1316242c586aa9cbf054417290f4814709f418780a29cbb14cc72e4d8f9a7a340e66c82ab1a0524e64d9813b127117de34c85f69b1b186c8914cff860a0c7c3554c5d82b633fa623cc4718ba363c2908d8c9cbb00f47c9833c9cb3479c7824d2d8d8634b272bd0b3023d394669d84311e1132de65b8425197d381e23884c8816f09b405b40a38b1e028a6efc58d1d09373606e80d7076513ce6db826d1bc1096e8e480ca81472c3c13280a3050102de01b8091016e1b943768f3d0ee2096c279833a9b231b046b5c6190c8d340606d828080eb0d2403a834699ff186422c4bf18b1e404a5f7ce571b211cde39b8fcc9193))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe8683785390b45045e08b84d7142e12440cb83a1025e045c34f81df09b220542468aa512c21ae481088308923211c26e4487890e2a8c5578491152d211e26b884707420c4c2da9101037a45745814847908e045c26b84d906262aaa423c6b9108d121e43c849d090e2aa243cca9b09162a52423c3a10d3e077c19182df09b2045c1898d49025e21e4418c153225113761d0812f022e269c49b811709ae269435c89a102a61a9489443a1822e12140ef81e50742071426e89808d4b1a7c0ef902089bb136408b84dd091a211c59144dd964612140f281df0742071408b84d7134a04c44b143a196460e8424284d709ba35443528831220221fa418c48507421a9426c8117106121fe5ad82ad173521e64b3848b12c121be24684a515511a96352869f0d05216e5ac885585522ce226ec85509b213745a6485596fe045c26c8fbc908f04c44b04831942a122c50e43a18b6a0c4c108848509b6136460b841b087e045c26c883106530ca424f8bb08653268c243899e8423144c28285b2822f045c4238b74822f135c26e83ef07722d941c8884716ea0ee45b2811709ae13741f7838916dd045e26b84dd022e0fbc1c98ae0822f2e3408b8b1309ba135c1f980e901e62ce208bcb8d06fa016442a884716ea0f04242802d025e0ca481c84d709ba2be45ca83f32002148c074843f1aa22d6403e82110bce045c36e86450e360e843634855908e2dd41df8b90908f30e4423484b8a7616ca423c4d909ba3e545c883cb15f120c626b84d9106226c44d2848f138120c626b84d91f6e154c54b48159376268230ec5cd09ba412a08dc815056a046a260c53f20dd056e30e815b08ad11b61e58e1e82af0ad467d401f82f611b200cc83110f2006400f88bb05d232bc5e2855b0981007e00c801f10de211c17382e91105007e43f81568033055c43f887905760fec42a80230022050400c801f10b6212a42ac2bb10f23c6444280b310aa0fee189830d07f5221610c821310d3312c63682ab18f5216e434885a9107086410988819c2e356c1558e0290ff0a1444d487985de21e42bd8bc490f3006400882ef011a015243ac2e3119121ce0fd80fa90e31ae42ef433189460cc2436c40708ad21ae3e58e0090d30864109813119f2339c1558ccc87f722ac1fd886e90cf01ac8bc48658d7240c2431c0b31ee121862508fb2907f20fc0e242678156165c133485f8852006a42ec0e5004d158e20390db096e158a42cc1fb1f750b16078802f058a366a30ec455217e187414e4719808e027604e8718832b3de40ca4463892a16fc23148518d621684867484f93c23b841134849886e3f82422c4b109de076c86d47fb894232722b8c1f700f21fec5d1456f809e048c21c81468aa315c4278856e81ff15446f14013802603fa2b9c0130ae5210e0098f4c8cc3004c33044af802612ba420c0131f1d20fe009907e8c2f004c30b483d8026413a0c3c013030d20ee00991949073004c88e47e780261f9a41bc0131f9d20d60098fd0900f004c403480b80263eba400c0131f0505660098158881f004c20745b9802616e2041c0130105009e00980268a3b004c28e466d892a16fc2d086b10c9e118c40e866c8f0712d48224587989a316a286c5050a1916161de85868a37196c4f242978a360a5a209c61d0b090ea601e83a882fb15540be418f831e104a3b1c09f060900261c48008869b01441a6470185ca1c02388c2e717991ba63578c688db71abc6da450d8a1a1c422d2c1f10b49171e17185c6817b07d405e46d785ce3a9214bc61f052d161628685848d5312848834565841e45ea2a9c4a91581145e2a986a88a230b9483e45099ff225ca260c15711be21045a488e088db126486843fb91461bac439415790d6085410b91f702ad0cce13d869d05070774191415790d60a0c0ab83f28507039c2e6828282af21fc10b821510d609ec89881dd019e1a742dd90b31d4e146c2848763098213bc0ab84bd0665055e4358ea7042a42cc10b91310d3a09ec0ee851b0a121d8c26084ef019e16ec0ab84b30667226c42a883100723d7c45541578a36008c20c888d09a20044284834f10d63a9c10a90b3042e44c434e86a304f6078c0ee851b0ec6086418584c109de121444386a70aca079c06785bb0a2211647cb851706660fec36b839d116e20e445e885d0632055c0f981791eba11b236bc213042a085c64c8cab1bea36746e58ecd0122194e02d88008667221c42f883d1172233405981f302ae0cca28bc8bf10c6236c4688653073a40ea260c69d0a1200443ee834f203a1a8c4ac84c10a2e070c441888d00720e742f542d785ae0b5434d8ff68c9708148ed4637840212fc0e2462f9cae47da05cc6b7017118060df80a1208d17ae6398e19079238b22ecc16717d11746297833c8b7b35c46e3837d1b7516be2bd82528b3f183c17185d886b3183c1ac45619c7a1e947154519a3d232d475883c3194514560fb85c486b30b942b04317862e1ad41ac450f8d6a159c7a943598b7e0d62283c6bf201d12ee0fc86d68937036c83a44658b822ea2231c79b0f060e746eb903688c30fbc1fb80dd81ba0f921a9c3530b850cce0bd839d15e62c5a198c0b31e450cbe30d8642865b079435542f9996e326a010c5331a99004e009802123ca22042838515065a0cc40629189003743c400d8eab0786) (ReplayFast.packedGroup 6 0x63e32e818e993b3a9c00c4c9988e210d428183b5003a141420c471583e21c523fbc0310fed18a6172862898c70c648384095841e0252089c31902251b6e2ff86da93571abc63144ab935612ac4d84c739d723afc2178d14964f0ad471d4ac18882111425c841a8c4338846ae82b519d5119e16c846702b10b56310821505a9108e2118ac11d6d29ee0fc8a7a91272134424cdff18423c1c75f8dd3164e38ea241c4831092224a41ec467107931a66be8e5d1cf12bb61dd8e86832300740c88aec958b015c2a291b2895712a42558ac48c631abc2ff863098b7454c1274c4d8b721162555ceff1b463b540798c1a88eb11d47308444936f3bec5558eb510b526ae26f89b71355312e09387e69357402c24e849f1355310e12082271fb130ee0c189dc8a83150414c4c399286282c4ee8c65140d30de37589409827128c2714bd186020a6a054c0a907612f3618a8bc5817e03040134b539436285c4a28b5314252efe5df84da978703d45164bbf86021e825ddc65b09b52ed6776816c81eb36fc07a48cd803a02a446649af882e0c0a23ac445088206c423a84c8919b1714466449386522a8c54b849313490ca64d7832884eb132413a84c497630c2c18a4baf9aba38841558e048b2b04740938440859f0b3c0b142658b2a09925d6c45108812e862a58624973714fc7ab45b18cf216c247ac1f711e92e66187912c8c43188416c4b9583ce08fc1404b9185fa0a6c2899012971b092c8e5822096c32d841254b8984061f5a5bfc6df048234025bac52f0a662ed46d94b6f88820c0c4a44b6981420f925b2c53920dd2d862a786e296bf17c42204a05974a281465248c18a6a23025adc3b91dd1198e29c82208cbf197c3318572908302fc4204b59824a227a5abc66524792be657c86aa96a31c4c0654b4d85de0952470c01511c12cfe7ff8234967b03fc1db4b3984c6099400685031e492cc628086e2965b0ba412a4b2383fa071258bc6790cfa37b42d14b138cf6196c461812a8b47168c3714b05908e04aa4d1c67b13452a260ee8a889607042c08181ec95132a2428586e295f31a8418082d895e736146b282ad19a10b2e18e82ca8b9712942e54aeb983e3af41bf8f0495c31aec355415b8e62056a560c42d10b52aae42d84311df529ee53d9042950b183c1718a3c9117363c4458f1f1b512796289826893b710c465f40c78092031a364c6c9205d235646a8c1e93773f145d249b58272181c69e49b3824e3f7a4d1c67f09b520864108d2a934330dc62183bb187525ce09381c3087d259e218842f1d710dc607f837092c7258c68c8bbf06f6348a4b1c96306fe0de45dd496397720df468746218c42187c28e42a184d2144c15049618b26136a12cc25915ad25662508d3e9273394475e458f8b1e1472471c453201d238600e816291bf3d9c22248dd9b1233642168da291b726cc49c894891b319e433e84da88a719f42da406b80d6114a46bc3d91f211c1665d8705193505f60be839891ab059c69d48d38bde0b4c2c4851c91a33fec1cc48cf83da056437141af837206bc0f64815982a032204ec10b013918ae1be862a813b011c40a809d00c923360b181ec91970f941f948c98096031a463c525175d23067b4857c917f168c11a48bd8e26031a45dc121004d22e60bd864f1fe120064008682916f0abc1598d6288f7198423d48b5855e0acc6d448b3824a058a458ce350cd638e2457cdd10fca2eb2455c09f004d229e193832b1c45227e2f7829c91271984240488f9abe223667882a91c11222e6c78887856a22161548e6a831b06440c6802688a7114c8484883844a0ba412591cb0d360884654487f85fa20a22fac6bd20a50196034806503d904b609685f5235121e6297900490cf010427e485b90b6219c69a842b1a25219e20f84211a39216e5cc8d408fc31adc03d8f511cbd0b2e16682cb0fc2029c0f64855a1c62822423c3b30762164c23f4815821618f2403c535100e16c2406cbd11791045e08b886681ff045c07f480b822e2a122c4c1170b111f9e08b8f348fc3045c67f474d822e1d323d0c11722191cb608b8cf28e27045c39645f1822e17c2371c1171ded1aae08b8f288d4b045c8b04641822e1e822f7c1170bdd18f608b87e6824f045c09345c5822e1c4a2d1c1171fc515ae08b863c8a3f045c40544fd822e3d2a08ec1170239136e08b86aa83db045c0f644d98266171226bc6170c850ede08b886706e10e8638f8f39230107ae0bd864082cb2c7c2818220822f232c08b8165046e2cf20b2cb51022e07ac1cf88cb022e135c591802d02ca136c26c8b9516b22d942978cd7076e09145c641eb9196045c1218ae083d3254463289ea83cb10ec6ea411782ca2d640f28b230242045c5c481c109fa442a0f2cb95056a2ce20efc3c916f1052609081c10291059635281eb03d2077c0f28b5f07420a3c42d824302ca0e821dbd03906fe1b8c596880c82cb168c5c682ad051e2bac11b8b3f16ae05941108b05076e0e7c5b443b781e2015c292837f164e3e741de83b682cb40e428f853d0a7e21fc5b485d506fe15ac79f87e104da1dbc0b283b68b47091442a43a196461a9440a85a307422cc22d1c5a3102a091459c4831801642ba2d1c5a3102b0aac5ca45a38b462ce234fc0412159052621d814889bb01040a044d7848a168a248c7111369)) (q (ReplayFast.packedGroup 6 0x1a0418785e905d210741bb8019007223644058d83088a20c47e38b0f087a17c46dd8407089a0e642bc823f095e16340628a171302285424680b69b772e842ec4d83988a111215fc2bf127d359685e8a4c9a7f399452440b79b0602da636cc3318f60ab46364847908e251207ac0f5094e292a423ca1b13be2f6c50b447d908e11f20a0c1ab028132064f18a3114661bac4fa4359928a285c50e89df14360d645084c278bfe28721efc21107bd11ce6b2844508e611025f9ce5d1d7d2f2e5e58c2705562fca589ccbf19020aac62a4aab90de2aaa55cc4cf09a6135455c49c583ba476a4e0c24d072e092a334ce35092b19a487c89a5138a12544e048bb9936386a437ce35183603c465c4473899211cc69f47978af613e220dcf2b083519a6437879684e7078c1394219843222ea2c7c2170b1d19863578668890719842414ac58baa2b1245cc6791625126624c88b8919f0854467417d82be05f2469c21911a5231e01888c69b6b25245188a2d1b3b31944f148d191a2094a6ccc5750a3904fe09f895489cb23942724d8f850a291a6c5c9d912260a14527413f94a227bc6328a4a827b04fc09e80269b0f25e4142898c9b0b125c4c54d618166241a1efc39907e60f7c1b38d3e91cb07e44724d4b929228b44f18bdb146133fe72b8266996f08ac1134bab87160f925cfc1250531264e32e8391049d1e5e3cb8992973b2e7c5ce82b51755232e46583f6990717cc17f85a298ff0aac70548cb8712232a607c41d065906ce0d98cfe86af003c1ab4bed99e610f2388c1310e22303a144c60f02a20a22569cd4911152abe65b8cf090870e341fb441b80324634421406780ce454a071c43d0cda106a033cff900ce3b8428080e28d97397463f44f198160aac5f6436380b21b2c79b84f106c61b724c9caaf092e2b4a05bc993190639746aa8c431ac202dc6a54d839326320c5bc80f11795222608190e88cdb222422245418bfe19b213cd167101609e42a04d718536222a38ac4d501a61c5268ac2e90dc6093a62dd1eb0dc52b061748c5a8b2b165456047b185d21ec24dbc6b50bb918ce35b863290bb26dc7f448359a6e0ad47814553888a10f40918fc28953336472e8d14892742cc68083f0891f3fe41a18f46865b386c72e8d5e86530ca4247849284f7358c5bc8e2080cf3fe4770883500ce09ea163c22b049d0a7e16382c9053e0cb40f643178c1e0c5a070c0e110b90c262c485cf09b50a7e0f68309053d1086779841f883e10ac210441f883e3afa249c3290aa6124a247c493091e12a44e044ab8956402a07cc0b301f135a634c84ee8fdf0a6c2e4880a8c9f193c3f7442188423aca2c9c5931ef1169e0d884cc875b0eb42d3482d933e2a6c54a882d152d0b8e17182e105ce27b2648ca1b05ce251209ac13519223aa41be8ec89abb005c89b4c3f822e07b41db80e1004d1e8609087a096d33df464648c786fe231a04dc09b16d10b8e49f82e312a52ef65de84311841276e4ed8c3e993730140788c9a9927239c488890d030623f21d6cfa1067502b61d680ac991f323c1e383c91d31323e64983c5191d2bb66b48d5d078a2bb26b4ce7f1d320ee474548ed83e623b2472c1fb03ea23926b3c04924813596220844f15e9357673d83bf1ced35667a48e7886c30d8471c4d519cf22de46be4d4d8a761e1a4d9c3b91c59114622889b285b73b8416d4d49824a0a722ecc7ab1a7e0e621b7c54d07c90dae1c588ca80df0dac037419183220c521b6ce110bb233c216dc22706da0dbc2aa82da9a830eec7724af5888211142268af49a7f136c07f86249a6b047478b4d2b8562357a686cea11b060ad41558d0d1e42392a151c2a3056239aa691c2a71ab10a7e092829e98bb0a743988c5c9a3b05445354ca38fb2362263fcc7f0556328a689cecb0556395262ccccb248a31624c9c9931b15154e2a989b093273b141558e52926f17042df8992837704ec09c8936836306ec0d881ec9a2306f47dc49b78e62223a42dc1b7035a07b2217ce5d19d5108e4db885b085e108a685c18b09722c8a4d0cd0b1b020aa47244821934220841e183c91a21343e2c883ae99ff06ac2e24ce9823a051a5cbc29d111506168e8851320ed04a60ac8b9703da06142644125825204940f64cb7856a357a63cc829087931de6748e17055a380a638c3c919ed22de45b8e1088db31dc638846d1c3931de63b83c5078e31e263bce3d079231da5e8cbd11bb917ae65b85ea92bb2574098899c97770b9c70849618d7e2eea2c8c59112c133ee29d8f2e82e704c40b94033806600ec01b8c3299f323646cc48b7916e33341588cf899e7048c26e4aff82422bfa43bc6c30c3621da615c5c1185532de65b907318f132de1dd8cb699a33f7c1814cb7878631c265ace1b18ea0f2471c4cad9ff23f5c7a34cab9d7634e42188f068baf183c0a885d6883f107c77c4c579c2e33a42188e0e98a738ec70d842b1c6900ce638803319d5179e2808f688acb179c2b24c519c7638241568cf0935f10744d74c439886314c6c583c118a1314e1dc83bd18ad310e6298d87078e367a544cc551b120f246d3487785d621da26cc1f109b118a635786288e5f06f4397438f871e310a139c273151121be251886e90a312544284bd1806e37aa286c5130a1920d664e88348be717cc5e84ca9871e3f6232ec39319dd) (ReplayFast.packedGroup 6 0x91444542ad80d60914174911107a2080c0818ad2851b1fbc44541958d222092096c3bf1d55029e80f834a810b1f8c3a4828c80db1b7c042406b85d201b42f380a723d601ac127812d04061b8a053c12d00da01ac08585b5049e0ba4053800b162d04b636f806b00da0b1c06d85b5021608446a4830f17e240bc01c888e814f1d0411a855719f1021662d824e80db0214035824f00da156419482031582328406d82e9220a088c10a82ad05fe222c5c8812d173e35242848ff9205e11045b78303061a0c3c28980a7032a35dc1ff848c85ff0e24184408585d2080c035824f01d20bfc78a86df010a0dc618f8c82810b021444742ff85d2080c035824f01d20c7c17f845319060dc2229c04b1bda2c0c28b8b5911150bfe174806b049e08b42298103040603a41b882ff024a2c0c070816288a701ac127822d05d2012c6f68b031116102e07088b28613012c081905f07de0c244558ff886e30e9c4478bef00620212053c10b020600e481780a71606113c18184411a950ca61f691ae861325cc60b42ad8d461d8c817426391da157a079c9dd1416281c5ed8942810b0e9c3dc8ba701e63764918406b810a44f4035417f8946159209ac445035e16e42ca406b826a02148eb844500d505f650689dd0dd627c2035c0850216040c09a806b0442141428191d7046e44141748d49208a05f443e8e1b1c6a12ac05f910f08162c7c1e284c682fb088428191d701d200e409f8d01163e21243038db4826b01ac04282210a0a14048eb8049046e0b7c0e183150406441417482f1090a02bc0818d4916a2032c047809f16ae132c26483ed088237c409a8de710aa102a09ac0e902fa37245f0813512c6160c12e87330e860a1c13682ad0b7a2f4a0beca0d128625fc5058a090262493a035c08523ae01ac222808500d63eb47f591d70206042c7d182e9063e41144b08c4b0c4901ae04281c30cfe19ec03584bd010a0124065823719c637b4110850323ae042c581910505d223845d684db0b9e1e6436683e9187101ae042804903860884282850323ae08dc081810b16a2032c67182e911c205f4035887d1bce280a035c039134601ac22886cd0606280a0bec3e9073205fc0be89a2810b098c042839f11bd021613180851a1647648f58b23080a130c2428637061a1b84174839f027e02b428c85ff1492254c8118a7a810b0e7c042430784da016c3bd408584c61ecc8f58203220a0ba418f810f2156035c2228085180612c41d882658036286c4ef8981143a1a144a24085840644143eb8203021e03643d983ed073209940428af50f550996101810f08820e642aa859107da111436f830f0a36268c01c85eb08f1098e13181fd19423f9c11b80e906260c3437082e9167232048f6884884c744441318f6704ca114c81242659fce098c29e82e9063e2e247b386df073216d42d880c50612108c6da42639fce08dc132820507da0fac0878ca101b2411418f8263062a132c33283710d9a2a0c42a8f0884c74114102810f01b2035c1f583ed01d217d4187867b080a098c1b88a7c84cb2e247f391eb046e0fa41cc820305d21b7c18f810f01ae121c1328315060e16440959033109a0ca478145918b223732263c0e911250c1e3508555084611fc582830684cb1b7c074830f1fd63eb4341826512c20ca46e78c1b1dfe3c0471a8ac51bf1121e26384cd061e1fbc312855512c200e443e8487129118961818db48aab11342aa85ed0c49121e2438a9914be319454b448798da1c446388cea86e7121c07ac0f5178503fe07f837294fb1b34424801b14fe180c53e4b3187223f9c7e98b31049d18d62b3863485532d8412a411b823639d46d982a91a8920b65ba8fa4860f213441642a1948e159c52440a7814e049418382a08b9304942e44a3fa07a28fc76485291d8d28fe29085231d9508261048eba8b5714a42d58fa11ec9283e1e28b5a8b9335242e4889e88f3285c4e68a191436277c4f98a150b821ae465840a988f202a2184c44d061127fe4ff8c9f198e0f1466049ff93fe3b1c1e38f0a93ff0f2c1e48ec091db149c29185211b6523765fb8bcf055630b22afc55f0be120d678882ab1ce11d667788da10556398a2b2ca3f1b0a285a2afcbcb0abe150c0798d6f1aaa36b42b28d9e8cf33c1c1558e688be336ac78682ab1cd9157e72d8d9705563b722a9ce671e060aac6d1449187960f0477444739426286c4ff8a190eb2283a205ce431c1a0ab467b414183e223b2044c8fd1222183c04488e6816f1acc2744089921a3e1c488408596be11ca009c2ef010a02dc009824301120e347b380e117ea05044458311a26a10820adca47149a254475689ea828325245188a2d05d23672071c01d08163132070d0bf02b502b650d8a17128a31944ef4085816e16d434083130109004e1778bf5016e004c12185b506ee1a0417483130192051424840138b6a17a4009408597da3182009c0b70b6a0e340448085003231843408f45087a19b4679801302820c441f98cad01c2084483580ad01c512be11590b287bf359448840b785de2fd405b85b51be616d405b868106ee0ba418980c907be12466da88dd18e6276c5bc83c710690f7e2da82e90cf219f412283de891b1244098855e816f10742da868106ee0c4c05b8553065903162f382110516189446c40b78b6a19e418980c90d7e))) (q (q (ReplayFast.packedGroup 6 0x263c2dd805712fe2e8c3fc86f700f207dc2b88f3b01a2114a03bc0390102263c2dd805712fe2e8c3f988050ace1ad4499807b067225ea02bc98d00ee261404a8057132217f42da8def1301015e02b88f10176260202bc93307da015a05dc93300ae0f9c4c1898d012a00e42dd81f701a6044c3fc89b70b3602ec81487950f3a1edc37c80fb0796053c4c48181061e25f20a7c05709663eb205dc2070175044e49980570b760f9c4c1820701a61e6c1ea80bb873a17d44c440779266015c03b85e9132101de499805707ce260c4c08095131a1ad401c85bb0b4217743fc846300ed02564c7857b241e263a049c14519e101de921898880af262c02b898d078e01dc478409182aa40aa02bc98b131a00e41e388f11c021f2402b86f50126421a02bc93303ee260c2e6897901a2263401c85bb10ae214c2678d4f16862d243e187c90aba1cec37a826f04e221cc07e84470122160c015805701761cdc3728f270d8e0254114829318c5024e01c81fb08be3cec01580d30d6e133c2dd885710a6242486487c301261cec3c983d700b224cc22380bb0dca3c9c363814f084e0b940899128884f00e42dd897b084e1174138897888bf1bd43e48d4f12650f1e1e39111131d0f1e34e83c7201d01de0fc86b9007216ec42b88531c022d0c3e187c90f9e1cec3c986f50fea177c290815512f217344c190572192419c84380770786024c8d886e70175055629081f9099e0c6c068827104de21cc07e80570a8a160c015809100f215b43ed8f270d8e025486c81550e11114e4bc85cd1305111e22383c7030625ec22e8d4f05ce361c47885071322128436d4447878e2eec49943c785d224cc632897a872b1adc3598a50871f40b484d437187161dd217fc04104c5037614c829b003a2792017d111005d016e70780211ab500be045901b1a4a0e54084802f196a00bc12080ab01160fbc859901b1a4a0924283805b1922385202dc8552202286c4a28a19139a07e4232402f848202ac04583ef216609242ad8071005e286c4a28a19139a285c28387e11a9e0c6c2e084cf143a277c3e387c31802089c4028a130c1a1982017c08b01560fbc086901b1a4a0e541e88247049201c428383230d3600bc09f82e31a1a16840ad402f8492022c01c82412166406c04380e905ae0e3c41e8cb301ba00bc6de8de91d46151c02d82fe81570924657407d80fa3c4a047c2df1d0501f603e8db11d7901f61e383c5197900be19a80a1015600540478371060e00bc01b83c91db2111c6e48c1f01e2016403e86dd0c8a3c9c38f8f6b1b4e08ec4574447848e09046d38dd10fca194a183c54d0716117a017c0ab01420dc465e8335011e32941838241140a0dc400e808f001a32f45d28ca50a560164183823b047e315472e802f083a051c7e24307860e151c62f43719bfa0f2463343078792160c1838c5e86c712c4203884509de1a8460442c98bfa0fd4606407f89b60b24405402f805e01fa1acc0c917f20fda1a2c50f13dd067e0f980b3033d0c263d9810f01b61d32163c04b04b5099e1338b5684cb2c4c2a983c71945098e888806a842701f47ed91b081eb1a6c2fb40c58d6e0b1a036c50320dd01ae03580e9061201b4122914f01ea14d42d98f310b6a084480d837707da0e2c1748313018a3c847b38145088e10740568c430d963974726836309e103d6035806d0612453c3d991eb04060ba485581ed01ae0364109831304c602b41fd813d01ea375478942638626453c1f6901b03820c341d9812b13be286c50e86eb13e5084e184806d23d61ecc10181ed01ae42ac174806b229e051410980ad04061f5c1c591eb0f6607b406b90ab00360ec41d9886d0a262e8418f85908427453c2ad812f05be0fb480d83b30036277c4c08a19128a286c0a5c15103e21ad41a2406d861201ac0a585e7188a080c174806c82970c24035814b028a084c131804d09823c948ec85031b9a05146ea812b05d20c4c1ac426380d6052c0a281ab1baa084c18481fd19424764127822304c60ba468a850b1b9a04ac423426380d6052c0a281fd03560c2410987d719420ba4598421380d61bc40a5c30900d647ac3d9814b0426098c035814b009a3c9428184c106121ecc8f5820305d207b46e682650c96006c056426585d21304132414b86121ecc8f5806b049e08540a582638d4a121c8ec414b849e0c240a582e904e61b520a5c06b0612098c325883102960ba412782230f6647ac4238203063e1b7c3d890ab11720b320a5c30900d61ecc12782630c96088c8f5856f009e10ec0a590ad1f5a40bc10182e9158242ac423915108f22aaa131c24f06121ecc8f5806b01d20c5410182e9063e1b7c560837105e207b485585a304e6199446184530992125413185f088a7114c132448d98f60f24710448781ae04f223cc49116250b3626d82cd117d114e1f6811920890ca6517856714610c2658d806a858f1ae452642ad8b0216aa146c98b129e292434289e880d701ac122828d07220e2c1f6857b05d2222c39880e1135e11046da428d80d60ab43d991eb048a0b1c10182e9063e1b7c18790ab05190bfe68f826d0e550b1e03582ad0f6647ac122864104064444174831f0dbe043c85582c7061a0a32163d01b1b9a099429b872d0be6222a156c06b047e0ab4174831f07d2080c08182c7172247dc2e442c780d6) (ReplayFast.packedGroup 6 0x287415c89df0dd627cc1fc830d00ad0fe617b8a1d0b6206ea17bc2ef06710ae61748338856f0a440bc87570ea21c3c3a5875d033a0ae415b853105ed0ce619c845d195e0fe437080ac87f332bc19c845d143225144ef8a170bc2015a19cc33906b711ac2d58057128a0c4c3708a1d1436324418689f30dd6277c1748225195e1a6450b81f906b612142458a15237e47141fc8b528b57444423585ab143a16c64a28a1b00c620ac50b9243142916ae4a291111436080c35f822513be31948ed8a1688d711ac4a28a191422444450d86b50b561afc11289df09b3180c26c45aba22206ea235c057062644444a28a1d1422286c648846b195e341450b446ba22221344a28a11027234f4131810508d506ee0cb81450376213469e41bb832e04c40dd895e8b472f8c2e1459d8ace0f1a2cacfbf0cdd16468a98f611ff516062158d3c8ae30dec404456f85ce3042089c11300ad149637a87c91c010cee0e184cc846308c419d85251b0115a631691b08acb012488141b980b2151c68f4135837202842389149098e101428981348abf054c68e455d98e6259c2168f0284270df402c82128aaf00b431544ff86021aaa235c20305fe33a21e7c37f079d109e10e80091dad061664c8435069e00340078184843b3b9c1e18cbb1dce0eec2138eba813f027c10e442789fe012c213846b1a71109e21382b51e0d13fe77383bf1dfd109e2138ee707763aea244c10907260172235c43b037e466a213cee7078632ec8eb8da487ab04241c98426865710ec0a242f58a560bd2071c00f01c5083635e83d4828307d40a040d5970a1f0c39d826f09123c8c3e487f50d7240ac36c8fcd0e6a16742e082850bbe1484138820d0a8a1ccc39480d110b2312418d84cf0f961f54308879301aa1e343da846b065613fa094c00f0251155656082548a8307f4420409d82060272176c2ed1b190f5632d889c81a7034c0bd839d033e1c1c3c987b507aa1a343e0453f809e10e4804453d8af2366228bc02f0499142605d840289ef00a40618f1489eb107466844f1856a3b22263d14908e2144c20284192386049a1acc10906b100161bf852500090eb61e483ac800b3e7400287f689870eec1d644c1807a149c3b2906d105d06be29f8d5282ff00fc920405f9da630641be8ef480bb22648a6805d00be06ba066c0570aca05fc066436f9eee234c1134295852a0dbc2be4155804e045c2dc91b702a912ae1e289b282fb05f45054491837a2bf220bc93b15850eb601883ac80c3018412640e181c2105a243ccf1085a38d20b3ce8f1a6e059c60d447997fe0aac5f540918bde0242197c6c305d60cba237c1c109991196218887888bf0f243bf445388e20c0a1d0c52723ba0df41d04107820e239a228c3911e910eb61bf85d50a42231c27a83ac8893366c27b871f09ea15a2223c24304c5109e7b68b2a87eb0f641cc43d79a823c021e3c3f51a9d0d4e4b688eb12ae3c8c4b54339939a28641428902853f134c2688a9c84531a0c11486590cae15ca149ccdd067d0a0670a8c6f17a2383a114cab10d05044e6b08a10817714ec08980bb00262fd41fb40bb995e02ec08983f682ab116c22b869b0d4212043f340bb995e02ec08985b507e614d429e815507b20c3c656418188a207b20aac3f31e8e210c12a414f883a053a05dc5b50a6a14ec60a81550a7a14040a2824d116e2cfc01c80bb11b1055629d85350d021114336853d182a137412a414f9fbe1082089c8e30a0a14f460a820305d2098c082886715a502ee169888a81230a7c6a44081837e34d202bc93300ae02ec4c7808105da186c8508090810325ec040897f0176263c2bd8077131626340fc80570d860bbc6b5898717aa1f1c3a98091220a0774140822305c2444a048c077131607e44c6811311e22f543e487f50dea1f0c39d87cf017601ec4c886b310ae214c4bc8d870b8202445a4411380ee262c888811281f7186c8504081810201dc4c5807b13221acc4c68ad70f8e2014888898f0ace0b9c456408186ee020203dc07b0176263a03dc07b01f502ee03b80bb131501ee35f80771316156c0a7898f0d6e353c3e3880500f625ec112845d11e225e45a4898c829f44442bd83f68227263c05dc447130102560a882e11fe502061fb807780ee261410f8be7131d01de04a89790102261c0a980bb12fe01dc47881f701a201e4089898f1b0e03f437986ff0f021ebc739816b05be04bc27c91210ab6182c1c38449066a423a089c07711e202544bc898d01a21704142857080ef02544bc8081130e054c888898f00ee2f648b9835281770fb447881130af602ec4c741138176263c07dc2ef09f102ee04a8d87131a1ad404089870c1a02544bc85c10636134c82285e9096226444c089890b42193a04ac057040e1b144c6821f131e025447880db050209fc1918223059625ec41983ed12fd02564c6821f131e1ad4040898703ee11744bd86750b8e261440c90450bd212c44c0899110a22622040c081043e263a040c98d195e02044bf83ed11e20f9c4c181f713021ad4174897b02a2183c33989850bd2490c4c88541131102064c68567040e1b14191809506c602042f4898907d626444c0846f130502564c685670d6a081c36283230102261436b807104c502064c688f10a1e0ba44bd407787d6260a02bc98d126601dc47880390102)) (q (ReplayFast.packedGroup 6 0x12f455141018a520e945b94035839a2d8c1d5835f03362e4c7a481e104ae00d45838b25072e1efc3f4810105562c2c43f8b10806b2e4c01a8b6303363d240e681e104ae07545c383ab06be02645c984d3099e19ac1e583970f7e1fa415a8101165e0d0c2e8820d0a7d095e21c8dda83c310d41a641cd96c600d41d5835f03362e4c0e68b7108021e8c3de839716ee04647a481d58c062c620e6cb63006a0eac1af819b1726134c267800903aa0734201825703c22a7c1e58b8709a6133c25b85ee83c33d2422b84551f0a0784350847f02322c8212bc009053e095a201c4d31fba424c03a8b830b0a2b7214fd0eb0d360d8a12bc099041a066c1d5835f172613542698a211e92134c1f58257053e246c49585a112510a7e269829f15422a4c33584b117022cec3d38d9a853f02cc4df85a11379095e25a82011ad246fa0e6c4d509a2134c26781cd053e2b1c55b83eb1592249c2d080b315960c4c4dc41cd801207345be8f4908021ea4392845708aa076c34d84ef02323e146cd8b0683ab3d243bc86d10f7e10041cb840317020ad408c8b1c839b43dc7a484d1099e29bc7fa8ad112e22db40e6877d0ef21c943688d9b08022cd20e6c2e5039a075434484d304ae205c87e9139219917be56785a11599174654d8407154114fe29f8a96806b0eac5c9835f0786066c01a85f28a7f134426984cf153e101c5514035806a04647ac8f49166d00d61e184d5118a1e2c3df84ad0da210045c08035073e2cea01ac4d5118a1e3c37683c3006a0ad48a18b25032e14fa1d5c19b172610741d585d11eaa3f2c6ed8b668ba30d7c0cd8b930ba210742f7834d96c60d3408c8fb08bdf10742188b2102460f2401b83350a5213542f784eb0c0e3ccc5b9847114021f9a2f7c41d0a52135426884cf15463f245b988c50f1e1bb479991430cce45b22e8c5d116c600dc5be83c90ffd174620e807516f9170e15c8b4a84af135426982568b0b44e45b543ab9726066c215841d1f52376c5b1419b8132066c5c7435f81322e3a0cdc19b07120e441c9835e872f0f2c256435f96da0eac5c5419b96c6066c1c58b6d06ee00dc2e187671e82066c1cb85bd15bd066e5c5837716c600dc0cd835e88072ccc59d818516690eae56f887b169d0d7e5b685ef0b850d7626a84d109a62a3454784071515066e0cd8377172614bc2c2835d01322e4c26a84d11eaa2e3c5b9847107920f64547435d972614bc2c280370132135426885d10eda2e3c5b987bf079212b41ec8b8708e22a3a0cdc377172600dc7a78b7c81330b2c57b85f5172602645b1852f03360ddc2c28b72813314ec0cd83ab07220e241bb8b6d0a76354c26a84d301320d741af805915c9026629d87770f1202642018b408be70ae45a2419b83362d8c16585f315ee0ef415c8b4e8be717d45b9419b9a9a2c845c982cb0bea410420e8f4909a2133c2fb85f3056a2ccc59d83c1033517de2fa8f491d8614ec5c98b7d0bee180e15a8b328bef134480187a30f120ad404c8739165d17d62c680bb0b6517ce15a8aee874b0ef41d28f811b250de61bc85d10bdf3dd41ae42cb902a042416585b48bd710ac2188b248bc30eec15c45cf806e170e29591a48b7b1354269805906f60d7a1d1c3bb074513062ea84c0825b283c0968ebc87af0f5c75c45bb80f205a482c816a8b730e5c1fb45b186ee0e442fc8d508b57016422f44998532389c14d423383e612620b8c07903ee1f1c3e486ff0dea05c40e9816880df08cc03745818a824762095c12b057114c62fc82b883af273c10180db088e44440eb446b8d62207a223cce90082011c08741d79292075c223846b061a393a235c45d1901111e1898e4e83af075c04584470597098c28341d783ae0b7c283844683af28bc06d84470a0e0c4c235803903ae01ec518902f1a02052c16589e288d7141c21681d719e9111e90d8d3c885b00bc131433980c2432a0abcaf302ae221469e41578556055a194cd3d0c5a33d217dd0db080e33b217bc42d0b010b064a9856712a10ade1588d3c83af0ca450141c980f235e44a84195939624041428a0882d307dc83240cf906e40ba049c94505ee080c187831301d20bbc17482df0572024c0b480cf032a075c0f88999052207245ee868d0eaa1fd41f68ba31335075e16f82e905de03a410180cf0d6a183c0a8831303ae19cc8ed899e83af0b7c17482ef01d2080c06786b50c1e0544187867308d6476c53a40cf82a20c641878313057226a453c81f1026205e414882b705821a4c34585e905f605143b08ce703ae033c5cf416982a20c6410180e905de0b7c2238339135229e4556813102f20a4426782b705821a2c17d875f0ec21bfc38781d702d20674067807120210ce622380e905de0b7c1fc83390329111e0fc81f113490ce619c8999134a21d44cd43398d6a054416f813102da1bec03584470e9e00bc380833917b906564d38a77026207c40ca43f985de0fe2235c131032b0a4415b8bdc81270c4c17782e905be0ae45328a63132a07c40498a61032a29741fcc08b00d506565d485670329024e189899502620ae42f4809285ef0bbc17482f686730a442b38a7285ef28644ef89451436240c0a8860f0d6a07dc3398a110bd202b215cc3390572277c50c894505ee054417783131436015c30786b503e231943398a170bd2284217bc2f71436) (ReplayFast.packedGroup 6 0xd2c0d8854b085a003c89f8787041a08a415c8d8b032a046c1d385a10392243a114c3910a6e1e1c1a5800f05de15f42a4854b041a3d24447420d863e2efa0d8c3910a6e0d2c008800b036215346ba9137045215f20d8c1b10a6e0e441a3834b001a0404176857d085a08341b8850b076a0fc44e2829486e30e441fb420d841a0fda176c6bb0ad60bb428d8659076906c608083910a6e0d1c1bc8bfd07ed04061c88101088e1902080c1b1072214dc1a58011042220ec1a38101086a448c30b858d05db17a4230410182020e4429b8787036234f41a58011042220ec0078f491b8227f480d84612242186c14e8d0283630e4429b83470f0e04041a58011042220ec005913f1e5a153489b837107c215f428e86190b12147c36083f70f66160486d84590362125469b4101872214dc1a58011042220ec1a3800b1e9244fc3c38f2d05da033c6e0864113fa406c22a913706e20f8430c912107ee1ecc2c090db08b206c424a84250201115600784612242186c5cb4447872223041c8853706960044108883b0c76236221acf490a6e44fc62042ed872214dc3c380cf0c820ad41578e94819f0e4429b834b0022084441d800b1e9244fc67d884b118214242f3858b05da1aec28f856b01fe092c45f80cf1e8e0fc2218c125053a141489f4425856636b20acc0bf02b2216a149c1fd107d03961cf8c8b19f62fd4149842507e6232c64585b51096162c1c48cfb1e8e03944c9867d05991096149865d04c50a4e32e8292839714d40e54403976e092a0afc45908aa057c1b842d58baa0872030c04500c20232080cd7f189e35ec0808d5a82df05bc16a4401828a34f21f1cc3105710f5e0d481d6827704e409d893487ab403c1f143c18a46208a05bc0b70d6616521dfc1f105ce308a1dbc271044621da1d5c65f15610d061a08800874b387c3d28e18874714248174397828a07f42234379805e1f4c34e86a704c6190a07fc6a10c3203fa0d8c407089e06c4264436382da23f21afc2e918710c9e2ff83c6864b0c941938ea2856f244447e816d12190abe15782b686bb0ae4678434f857238421a6c5711d010d0e0c482b8867f0f2401042fb8906341a17bc1ef05ee31545e48d891b4e365407885aa85ef2de46028ebd19363a8c2968808853f14bc64a42938722095212bc3b5003508a630c851e806300c482642198062445a0f0c0310fa107561c8839304a9073610c8466837f1aec11441af9d3635fc1558e46835331cc2ae82f71a6d066e059805682db239c0fc815105ca066c3e381a912260c4c02b813102da1bec3a7830f24be2f720d4ccc300ae0c3437588fe83371adc0fc85c68317189c26f8c9282ab128415c413585d20b7c0aa81f1026604d4369849f039e325a09ac9e9148e04d41778a4882ab253c49f849f05be254435c88650f8e201417789530c1e2b9a09ac6b509b104b609683d6825f0e247ab409986c61a6c04c410187820ae204cc69905f5020625a818b0402071201fc3cb057100d605884eb09b500c601a8af700622e4c040803f083a026201fc08100622e4c01f80999fce3ec201fc081006202645c98101086a04bc5908b8f170e00fc5b9813515be06bc7c24135806200245b6854301322e3c26a8d4706fa3d043ed9163169d04060188f2d02022e2c0408031172613442698b2116fa17943cf8b6d07120ad45cd8b368203020421f803109122b7a040c03107aa020420e810115bd02067a2810b02060474018804b069234441a7919d01020fa41f68503017e06a455c83b302a904060978f45006202645c984d509a2134c5c78b4f0baa04d45be85e502021e7c5b641358872095c1f48ab4825f00c47968b8a820300c404c8b930712002408c8ddb083a2dcc5c38b8f007f0efc3dd403196c600c45c98f55007e00c45c3403f81322e4c01f803b026900fe01f81010132066c59b8491165204bc586419b81322e4c01e813583362e3a01fc03f006200d409a8af1162a042c081811d09f504d609a835e833714bc0cd4135970e2d3c097c3c5057100fe01f803116c604bc1af83c5170d04be0168b93025e17ac04c8b8f172614bc19f876d0f7e12b45c3403f825e00c404c8b93007e17ac01d81bf02122b6409a82b8837f2e4c297803501322c0457d819b878a0a4c256413595c60f14574403f806a2bc40848ada80632d8c0808b93007e2b7c018819b164204d40df8f4f08ca2df43b384711e823e542de83d916d906fe1bb837b06fe2db402e8b8a83372b7c0188099171e2e4c0e6837706f60dfc5b68b8b0a9a30a45be842503362dcc30083d9021606fa0e6cb931e9e30a45be41bf81520eda02ec3d9060e02a41f784ed022d00fe0808109007e0ddc02e413581322e4c5c78b2116e600ec218819a807f04045c9803f084a10c45be8c29164100fe04c8b8f0202042400c803f172606fc590803b1e9e066c5be813516e506fe01f81bf161104d609a841a83370e8c7c086ee82032bdc01acb9306be00d401b83c90ffe170c5c9835f075600d401b852907920cfc3b687bf072e2e1c5c9835f075600d408080370a520f2419f876d0f7e0e5c1d2819b05722d1a0cdc4d1099e11c41ae8aa307b213b4552819b06f22db20cdc2b90d2a1a3c26886890bbe1fc488287fd1faa2a9a080c0370a520f2419f876d0f7e0e5c26884cf02022e1c2388a951552)))) (q (q (q (ReplayFast.packedGroup 6 0x9ac07482870e861c7c3a3876f01060e8c02b8565058e096c0148135047e0b8c099413584aa311c09a8f1b067a04c466941339a1200e402b82c70aca04cc634415ba0460ae2041d1110072340464e815b030e08e4017808b047a020c4a182c100723404116902f01b6126c64e8203029a049417189a0830f052c88889530c1e25444aa86b100723404111849b0dbe02bc17186eb12820c3402b81730b96253a0b9c06b195d056e888895312aa052c01c902f04be30da0a6c11d0c7a020c087414b8072126c0a5911113d9052e01c849b00d2098c31382e3127e141c65789ef13d217fc1f1413b8d5e329c33841378b421ac42ff813b07a6176c3458136827717fc348868d17ae18c209bcfb50cdd04be2ff8634822302bc03887d680d74444035407b862601ea065c0cb06ca2932065c5d70b3a27aa043ca4913da031456b815105ba1f1c02b8753057a0a44065406b810e01aa086d1ed243504262968448820b14e42a6857c819f04ec4ae408185ce010a034d111010e0204034802f0116033c4a78a071492291c2b382e71d3a141c7d340cf811600bc04380690a0e033c4a88953128a250c8768612819f141c062807103f213a43e287fd008632441738a51149a02f425089d100ae032e18689fa8173080c0458187061a42ac42740878102022c1f7823d21660204177808705be01c417480ad02b602e402b831307f6061c603813f029a168406582f313d2292461589d2819724f449f8c2b12a502e60ad80b9054227a44a78a490262052a05cc4a303ea138c3e386ff100a05cc49f8953058202e2043c2ef0102022c1af40818196020404381450116424c65780690126042472786388197022c0439093010201a4822821f0212132c0a280571c9e06ec69e882108a6486a043c081195e090c102808701160ba406580cf07d6104c0828ad2819f0fac10f808b019e0ae423940cf8102192c18a80870d8a032c65782e9047a090c102806901160fac0848105019e006c218888a819f047c31788cd0b922d5c1d84081821232bc102808b020a434c1cb909301020c4c10f86c5061a0ba4640830310fa049c01c87e68197081408284fc80d316d41898105021a219c034808b19de3182034c2110b6a0c4c0a2908b0a0e0c3c1748d7080cf0b7c1518cc480b3118c40e88508087000c0028bfb1aa600f60028bfb008608e46be8e7904823a4401e8e931c22204c26083a91d021c841c6844b1f3e0bd4742403d808600145fd8003048239e411c8d7d007a0ea4391876f00b20ddc7b382311d1e0ee41064059800a2fec7088359191a39e400185b3057216340884043800a2fec0218517049a32bc2dc4043800a2fec001804280a300145fd80031aa617e2002c12f1cf201a47498e1100ce0014748823b00a233fc2f08e8480a3384401c8067000a3a4402c823b00a201240978e7909e609f44e5837b1d02033c74280a124820c1c065810b11ae045a067c0691d26384409785e11cf101a6033913d00a1016603380510452384415c805100ce01240978e79077601649208e8480cf0d3c0388051025e019c0348e791d260eec74280cf1d02112c12540cf9afa04bc73c80671d2614cc2b880e9019d019e0028e910a1204bc73c807103720ddc1bd824b1d02153c403813700ce461c57085b483733a54028812f1cf235f41d487230ede3974232842b1d5e34246148e8e825f01440028f2d1d21033e02883bb078a3a1474786011eb63422034ce791d260ddc6348d51083a0eec1e2805900d23a12028c0511afa32340028e9100e238445b4824b019e3a4c29682c50b6204047428e7908960d32067ce11000a3a4415c8c8d1e6216d474280cf1aad01460028e9108a239e40028e9100a23a4c6468e111e62044415c4051800a3a442288e110b3614c2002c051000a156c0388255025e0dfc6ac412f9c22204c504405183723a142ad812f000a3a4c0388e1104aa01440048e79075a359c64641b9800a3a4c2ad80711c2209540288389098639e2028c0051d26156c0388e81073221ec8eb8c8c800b014473c81b91c22001489e8c8c800b000c0788005077a08366ef85b280a306e400180511e4906e62ad807104a901a674784c70c02409a02cc12f01162fec1bb80e90716238c1c88e811d2639e402c806908be3232034c12f072239e44718e930a56022c5fd838b1d02016419283e906ee03a470882b9078a0eec7478e8501523de408f8f95160615fc6f0847100d2083c7468db709e606e42a386cf22fa1ca41fe871a825f022c1bb80e91d22094447183e9041a3a4c08581031c22095412982b9009204bc1cc8e7911a23ffc2ac83c5077616047478e850aca35dc05080a904fe233a097c5d5000604bc7408085101d08a689e8e92841b3234748808b17f6238c749820d045239e2106c20d1d2108a61d68e10841b022c5fd802b01d2238c1c48e931d023764708403587ce00d2034c069041a0b44205838b041a076c168806903ce0494205829905fa019a106c23f047637ea0e3c1c714ae03c463e82ab189d071e23c8bc6813312c404c419983f21adc27487c70f5e42e437f860d207e0df441240f7838e073c0e8807901ee06640b541b192a2239c49e8b49129d04060808caf0361072635d851a83630e441fb911102020e4421a410187220bbc0808f490a6e15f42a4823f0926) (ReplayFast.packedGroup 6 0x8ac12a855b195e013c80783df03620b9c01e40738d863dcc35583010f4100a6020804d01960954125854f00720044006800b046a00a42bb86c3220a15ec0ee827f060a136c26b80ff0b2e0f941ea402982221afc2da804700820134065800b049609542a782350052044435686bf00e60044006831521820b8c09e85b1020d01ce125822304aa156c657830d05c616c4079813f00e601ec14641118016010402680cb049609542a78235005232bc01c8047001a0c8c7b781dd04fe044418a82fd056e0b8c0e3411184aa0444187826905c616c480d411183962e6458740cb809e011c00680cb00a604447b38dd50962217c15c41118196411402940df9226255406f8a0c820f0514086830d1cd605f415f80051226037e527834514a1032e17782ff0196081c362904507be00e40268041009e011c006800b1ece37548ed84b11b160ae42ff8519076a11dc1d8850b0a060b341f3857d049d032e17482ef05fe025e1ef8095183a0d8c142893d18ca271a033c067035d021e189805681071acc0fc80050106007c04380c108ba025a060c06b0085021e041846900ae07fc35984df06ee03040358ad70f8e20148888095025e27b46948071010e1f5c1118b8c8183020c00286b3003e0d8c4888083017b0bbc021408381060b8c888810700f202f43708056817f4444526408385ce11740fc80050106444452689d70b821fec6484083810611740fc8005012f23ec48785c10ff6240a041c6b3000a01e488a80bd0f861f2402b875b0dea05a40e881d301a20964152830d223611744e4401f82e24452002c097003e17fc1738005010602e41b18079019502e617380b785d2010a00fc005012e0b9c2ff86af003e24340fb80790512178c4f48a370c46058405b8d8f13a502de0299204800b025c17385ff0d5e020c00f80b700ae018c09882a1249201ac00240b7812e0b9c0418377003e02dc523889b03f2066404a8a3d1472182c0b0806b061a057405c89e1109e0f842c040b7812e0b9c2ff86af003e199c09788030ffa167418689f70ca23e9c33740978106007c5268a490d6202dc4f6845d05d2275c6b285c11222080c112869b02ba02fc04b8056817f0ddc0988727022202f204bca491146055404b40b794920ddc15d815105c20b74039808720c2015c0fe806b044601c45c687d6813b393c200401f8106199c65786c5208a0ba400f85ff013a1f74258805710561a144f3409d9baa34f491d8e4f061a320200fccaf00d60ba416f90450d8a020c33389ed122241f437e8f89003e04345188dd52471007e3ee84b100ae007c521409783f22f543e2879103fa0ddc04b807105721f5c2d080af079e300204bc1fd0cce01a415c85b50fae168461280bf178a040c09440838dc200e417786c3220a076c333831515f2020c02b821f012e02264f482e10085020e888821f00ae00e4333890d08d2041c7b986c309fe0c52029c2df00520bbc17480531872025403986b50ace01ec48689e90a1e253a03dc363112e183c49f8327223e27bc098807a80e7244452489ed12a6031491a405385d20bbc16f80290106014c039813f012a022404e89111492254c05b809700ad02de17782e913da00e418689fb05220c7c4058e6a8147327400691c9107d027604a813f013a24fc4f481f9078e28f42ea868b016d027609f8029013a34fc186828c813b183c0b689091fde18ca04aca4703d22932044c13f005217fc4888a4913da254c0fd80950f8e1bfc3a98089013a28ec6b98bb4813b292401489110b6a0ae481184a1190e3c2c02b83f309720d9c24740898bf618140a88029122207ec45288a10d620ddc2ea85d301121a2c1ba82b8812b292443082b881130c643e387c30ea60784161864d20a901ce04182ef05d200a46da810d05be04fc0448073148e243452489e9129e1ac430781f702a219ca039c395093a13843e387c50dfe20143fe849d00e602542cf895280e727ac4f685d519b5014e2bd808300e600a42ad823f21660b7c174813f013a254c5268a2703f216fc0ad8052813b156c19388e7127e07ec54240738052020c2ad857b047e42cc044803904fa2e5464e8a4b148e224444a890d144629242df82e913d234fc4a7831904c201cc29e8381146d022608680891496291c4868a2d14921ac417489e9129e04e428a4089821a0b7c0448a31078e2522044c39505be0ba409f849d09c202243e381fb0dfe0b244a9809513d9020e1898377005200e417782e90d7e020c187880b013a08fc11e8237056e03040648a3f04d6037c78a87b9074e028c08d40df86263f1c0a2841d0a3610a415c819b0d963e4a060c2ef05d2027401c8083047e00a418982b7046e08f411786bf061e202c64e812504fe037c13b80c106560d040a240c1805209ac27b80c0824b00e401482731fae232a060c7b9074e046c47680a381e217540768586813b00a404e40838072028c01480130a7608bc060858f01050306009853b0a2616ca04ed0b307e5020e7fc83f2805300e46808029047a098a014c507029600e46808223093644440418173005201ac80786ad06ee0b8c043818321f500a60b98203222200e4680822d044640bc06d849b193a03cc04586df013a472401480c1178a0c34092826905c6140c792826302ad00a601c849b1a02088c888817301e6022c36f902f013a)) (q (ReplayFast.packedGroup 6 0x1d4c35c894905de04d44cb82e1243248d4889807102762672099c21f0dc2252407f890701d604940a28131026504ee11185ae826b117443b89cf0446170414282708267007c1778949026a273c22e855f1c021f1c3e286ff1f1205ac67880f10e4e06740bc8133061e28ca09acd090d722524313831b0b820a14068886b0e7e1fe4138826f065e1774438855f0b0614842a281351f1a16ec0bb817904ba15b479c8732826b0b845354125828a252400f89b102620bbc68482e114da11744e784170b820edc0a289b1129204c41778d0905c229b439e86ff024a15ec6964125957e054c7fe8a8081d71b840a28907043e252407f801f024a26c409882ef1a120b8453680eb044e11745408223139e105c03c8ed0824b241c4a486e1024a0c3c519808301d6280a092c05713ea007c35c8179024904ce52d813105c20bbc68441259022284207dc2ef01f5004e5fa806b07ee0394009410d888a0f5a07fc14111ca23d207ec1bb00ad03ee02982e9012d0276086809c81f3310412a40f79952100a055c0f70ac100be055802e81ef12ac1d240c583fa078c06b80d9027a071205fc08b0439004e0378012817b0d5c86581b309b9026620e814709e9025665f83c91d7d023e1238f091e0e38ec045c5d5006101be1fc88e2803f254400f808f00de022c487801f05be25440f88a1900620254504807901f21bd43e48caf1826291a04ac01f05be1e5a045c01f12a2022c047c2e71499022e047801f803e01bc0cb8173121e0494064803118e9007e523806f1432128c00f8a3912a2054c0988c8880df015c0378a4d0d86022c16f8f6e811701bc05e8a4c80df015c0378a47205a293c50c86c5213e022c25388268117015c0378a47205a293c00f8a390c1a0c344fc85ff0ca204ea037c1570d6e254400f8a39143212ec3e388050add018e0fc90171f1638ba00fc951013203dc09980430132291c07b8a4d1a9e1f0c3c9801f05ca27ac65b89d50b462414512401f80c6243c04c8a4701ee031452681f90062282403c801f222a43fc16f87c913d61bd465b80fd01a22752031c099148e018c05f80f70132025404580f7149a02645238063113605846a787c30f2603ec1f48a250b46275406d806f0a8103ee04586df13aa168c1f48a2481ef018c04c80eb148e02fe504808302ad026636280bf0c3218fc05f857b013102fe03180990f0629043628a1907ce28941ce83ed121e1f74517902d149e29342fe80bf13d6188c6878eea817f07dc09c8628813328240318783208a05cc48783f1017e03444ea809900f6123a05fc173121e01e40fb80630d8a1f745178a19066e00c409a80fd0ab61bcc37f878107060d4485f89eb20fa144416f8d91149902660b9890f00f2018c50c87830d8a1f7451782010c3a3d1c7b0835113d633f43c2870305c241f2031c0bf149e015c03180f701320bac52685ff10562904921809c813303dc4f5809905de293204cc063017e293c02b8655105628bc04c8a4081ef32bc031ca4700ae02fc52780630106293450480eb8c321b0c0ba40bf80ae02fc0a28131006233c205fc0bf00ae291c09880eb148207ac062861905de448a075c0ff080e3d8404a40bf8bd2051402b813102e600c448780c9024a30ca018c03105d202fa018c031148e03ac8168057017e27ac10f830f12a229344fc89c300d6243a075c0eb0062411452340eb949e27ac0188a4701d6087c526830d0dd627e2075c951149e015c4f58031148e087c5268655105628bc2588a40817f00c46578a468063254401880570626293c3708a4d0bfe0b9c20440318062243c0358031121e254405f850700c6293a018c951070a00c40a889eb065e00c40e780e9032e29340b684e4806303a40cb8031149a13943e386ff077d00c60fa803905de1e5c504807909c61f1c3e287c90f9e1bfc7c486f501ee05ac0d180eb043200c418d89eb01f627520abc313149d04960cd8a188233055c08c82b1024906068118a1a82e328bc51985a1142101ce0f980b300e505b63e28f8921a105a62d281d310b1056e28c8821056606220aac3f3120a0fda0a5ce59008504d603c816920f60e1a099c2e9012900961518024805f00bc2dc40e38a4615a2011c02301c5034e24b80d2825f17b40c04129913e0b4c5df4125854e0acc66741199a7a39ac1528156820f066c48840ff8c32158a065c101020e032c15c80ff024a04645ae81290a0e2acc4588e3a8253049407f8f4906720952092c0ff1e920ae445b40ff8726041c15c8b5d01fe0ae45ae839304aa3f9c20e8389019610e421d80431c6238d471b8be91c7638e471285210ad2179466f86088223026c1f94107820213e2065c0e5019503fe1b68964819714ec3c38f49019503ce07f863e81970ae469040b1873e357a03dc3d907de02a405884ed09d62cf2039c5a108d5011e10d888a807b22041518d231ac500a62998570802300f40088df30b6900460658041009a095401c8029007a092c2a781cb009e00442da86bf0d022364191836f087a187c79881d905f500f6020804d019609546578047007a1afc03983770b620e2c0268041009e011c17b807d0382133420e8a8905622fca039c041019632bc01e8321008e1f5c0658caf005201040268255049600f435f822b0ab6362c0ca8005036100f601c802900e6010402680cb0496) (ReplayFast.packedGroup 6 0x44f4024800300ca01ac04785ad026601de6c585ff07bd01ae11c82210a0a140c331804900062ac437088770b5a06440614065800612441cf921319aa44f40249241015611145084051800603240018049092244f4331839f0442140402880650386335403580a101561cbc508406b8006031a032cb8d244a02bc03581b70386019403b86e1195e0c347b7869b0d320b8c233822b10520f7c8df844308460b9c1b9835280ef00e401880a301421c4c6c5823505720b4465780bf12b23072035c039006202bc0618f2b00ae32bc8e48c1d1b1608d42528d2d07be0b9c0b540558d7e04ec33b4051800647ca026c399005500b614e8c5d1ab900ae015806b0a0e3a0c657801f128628345058037140d00ae0158943009a00b4187830d1416277402b8685141900b6026802b128600b44f8805100ee240450589c313b90146189817c805b00b4503404d805a087c503402b805a11741748caf005500de6a787c50ffa1f1c40282e70bfe1ba42ea83c6805b00b426f81951286282c029845d187500b63708195003e250c02b845d0d720b744ee402b950e24641428a52804f2ef46024017806e350a001c203002e2c6c0818003005601a4035900f0a0e094c12a8699009237b40f68065004e09ac364809f0219009e11085010092085411a816502b20b445d84017840601a408780d70f6647ac855835b0dbe000c065802b002e006c1d8806b04a601f42388590802f080c0b980690fae000c0158398800744440348263002e15e429c8027000605cc2838203005601a43eb8b1b005a0cec0d4402d80d22524157880c804f01a413180170a7215e4807869d0d32141c101802b02e6009c3eb8b1b088a2c6c0348263005605cc0e18e0708ea03dc444402780d2098c00b8579040600ac0b9802d0fad005e01581730a0e005c013804d04ea10f2026c0e3201e1a6c01380170406032c0158069009a1ecc8f5810f0dbe064c06c844116ca16c415481cd1922004465a404d805600b658d8440804f005c807869d0d3201a402a80e306ee032c013840d0a7a00b423884370b3221fc074900f0d3601a428380cb0f660b6402682b905c60142026c0cb00d20532016c203019600ac03484451636043c207804d002211b40f7402780d201542838203005605cc01384451636048c0878839018a00440924027883a403c34d85070406032c015817300d213240cb830d03860c2441487b3021e0b6420282e302a5005e04c85130a0e01a402a80e30aea0fa4065802b02e600b4007801d002e0ecc14b818f004e131406d8b8d025a048c14980fc805b02642898507201e1a6434d806900aa038c1c5857507d2080c0b980c1005a220c0ae80e1082a05bc3d98bc51ef2133491b40e18a261a64065802b02e603d416880db03260ecc1ff847a81b709d41d78421025a2842016c5130a0e403c015817300d2036c07a8299061a3fb40a284cd005a2dba06dc0690406038420a80db01b245ac08780e98442046206dd00f0d3201a42838203019600ac0b9816303260ecc06d91eb0036120415c84cd0382053206dc1730206169c91b40c1805605cc0af90bf08b610440f384c5072e06a46da40998182403c34d806901c60e2c1bb802b01b642fc441815d04760264007801d039a119c4d788b509510266283802b02e63f7c04c80e901fe11bc0a740e9819601a44a481711c72004446a40999fbe032c0158069028e02640748b6e81b701a402a80e30a7a141c807869d071615d401580f90476009c085800b01b5042e11a86c916fe09845e640db853a051c08c40278406003c00e8017046a09ac06d80270d9103e6807869b040601a44e08b8d0f66043c22d80f9001e3c9207cc06900aa141c065802b10723f7c0268b6f060603a60b888d481c7080c0b9806900d603e411087d68197004c471408582722512037c35519e100b624a8166805705dc080802b005a0fe4021402d80d20b7c12a402b82ee0fe40218fe707120fa4037810100d203a406580e30056052c016843b0872021410e8eff079632ec7ca80a10e3211f2042c06f0116052a016c10b0baa14843168c211a7a155c76d402b80d204040bb83f9008603a403783891fce038c015802d00860214085cd3905663c1a042c37701d217540428550805b34ec7828c1f1e123b6446a802d078100ae0bb838900de040403480e902163c1460f8f091db2148c109802b163632f2085cfe7087210ec0748069020205dc037838907f2038c06583e901163bfc10e83cb1976040c0858f950b2604748df8fc281c7010c20e8e391c7638dc5f48e2516ba14a407182130fbe00b43f68cf1087610e471a8e310bca18220c1c9450262015a0a6ce3906da05320bcce971c26175474c417780d63d24080806904a905d62d08e38804f009c0eb414982464142027c04f029105b600f8d8b195e122c60e416b927a3c8c473413f85de0ba409f41618b623102068c0d1050a21620abcc7705660a9c6734095808649540a5862d012905368768944824f0ae443e4027842e009c0a681270605054e1a18280829f0e44181414186d60fda09ec01f183a0f7c0c58285127a060c4e3413b8626141c8c68768826b35b41538da882670ccc13e40e781ce2eaa092c4c90cd103fe0a78421024606a2075c907043e252437080ff003e03ac0928133135a38043e1873b0f8e))) (q (q (ReplayFast.packedGroup 6 0xf636290450fba12c402b83e7007a012e07f8955148a28a409880d2807b1b143ee80590bfe066c665403b8d8a007c0c08a5112a603e435881f7208a1f742588057011e41a452140178066000c6578023002e287407f9045097e02ea00bc033013638e40018caf05de16dc0c040038066026c00182df01f638e4880801f05de060409f85a10bfe02640fd8a351426055405640038066026c0018e3900921e5c0c0801702022d7200bc0030076005c58d8033013638e40c0803d05ce2514695848c807b026c70b8d31184d00ee0018049002e00cc04d8e3916ca1e5c5ae8180802f00cc04d8e39083a22dc71d839f0076005c0ab84f90182060406182f1062a065c02a82b30651000e01e804b000604342224003806601243cb80650572015c001806b88ba019e1718042800700c40ac80030d5204e2032c04b057200c4019809b088a12e40328189013e0f642478003115204e2032c03105c6117418680ab02a6056409c82e70ca2253449e80d501f9012e15c80310066026c58d803d00921e5c025906f16ca140c03280670382323c4ff82e3011611740ac800302721284787406781362c6c01e809f062a01ac7e38067025644941da4067802242b415c809b0992010c00d8267095e0b8a032c09b007a013e104803080972c6c01e82b90096070403e404b802242b4051403d873e07540244033862600cc2f480c5007a004407d80cd215a012c1cf843b00cd012e1898011215a3f1c07d82b9010a0324051806d04ad00f62f48049007a0bbc3cb403d8bd200f40328049018a013c1cf906f04862d9421e8505009619fc33d809f06d20d9c17485d8809f17a418980c5006601241bb841d019a38d421d832c807b17a40248377010a38e40628313019200cc06c8c75011e2d545b2803d1a56036c066804f1c7d036e246827a81b3012404280c918de023c5ae802f16ca15e40b040c581b20e7c06283130bd203ec15c80d90192027c024830f0f2e0e7c04284411052036c16b90b30279036e11c823b07ea056a06cc5e91a4200e407d8119009207544e0844515fe19fc09440c58bd21104032c033062601940668e3480cb00cc21b8c5119ae0554398403381361afc28d4017848e01941478245007603040528033005a38ec02182b319d62ecc619801719c9030e7d582b319d630cc7bd8ce4802f173c3b58f9f0ee21bb43b38f3d079214a48da80171f9a44ec80680ef214901960618e3a805b38ec032802d111e030e1228156805b3484032837701860914060809b10fa0db45ef8105086648cc016850d129100b6087802d0b320f6416d40c3848e092445b40659c762abc1bb80651bcd029604d8e38803b005400e80a5059e07b2060c2fd01ba117459c40a78c1a04540e980a68177066c63a405d87160172057c5cd01cd016e698805a8157069c07a40a78a4a21ca051c043004a04d204dcbf50109023e0838a1a810b16d4009867d050602ec2d9858d0516027c04280490026050434b83e4810b0e7c2da86811b060214018808f020603ac14289cf08ba36d2047c04901ca02147b3808f002206a2047c311035102160248f6701ca314c60a82cb022631d2035c0110e2d0136366804c80b31b143ee904509620f9c02c80e10146036c41580d880b3016405580c1011e20ac0854059810a01640358944810b03140579035010901ae02c8057105601aa02cc0590185012e1cc80488047008c06481c305de0ba4822804a812f1ee4045811a8097014c04b40238192008c39780130192070c01181bd19aa0c4c0b88e38804704048eb804b0726008a025c0c90386411406481b7009604944a3811d049e008c1c480c9036e0494088814d0fd5008e02480c9036e06b402581c31cde06f421f8f570a02008c80e80a10d3a026c08e4023822e029c226844f0046048a03bc42f1999000e001807682bb000c15b40618006018209ec003027903ee00180fa8283000c0a040eb800603aa05ec00301790446001811082ab000c0aa4159800630720a9c00307bd025e0018096820f000c08340df8006037a00cc0190755053e00c81be8227000c089414d800648820a3c019031904ee001817e8273000c6c5413380060d5a096c0030835049600188bc8247006461f411d80062322087c0190ae5043600192128193000c064410b800623ba046c0030119040e001890681ff000c48940fd8006239a07cc003122103de00188fc81eb000c47f40e9800623ea071c00312290386001892281b7000c49040d9800623a206bc003122d032e0018900818f000c49240c58006247a061c0031215030600188f6815f000c47c40ab800624c2051c00311e5028600183f0813f000c1f940998006240a047c00312590216001892e80d7000c48e401980060062034c085142101961218caf00d20fda02acc5705010146059899c8093000c1fb403b844214142818501073e198c89e8003092201240288d0900ca00c4909924102f22bb404c808f013e39fc745803b053e1d9c79e8f43014237943e6806b04d609b41898feb1b723cac02a82348143012490e409f811639f41568e8881333a840458e9e811f199c0018663227a0144032803124260e7c024924115da05e42488d090442140c3358e7f1d1600ec14f87671e7a3d0c03585ad1bc901ae3e6914504d605b2028c00323e6014411c82210a06) (ReplayFast.packedGroup 6 0x32aa018c0311cb900f6038821b002620b401e804306ee0114023823f0081011e01788bb234d011610d80710026013c3104043843601c401e862100560ba4398844106062dbc03c81028083370c15a8ce0807b00bc5dc82b5181500ee63f8e40806f001c15c402f805e0e4c017804500060d22017c03d06ee00dc020802f1cba10746ea8310805f00bc3ec4037808e00be01d803d01360ddc0178e5d0116008c018c9db03be24e2017c037013600bc0218030806f00f41bb821b006e0104607908c806f00f41bb8e1b1cba00dc5bc404380d2175468d82b51e1100f602182e905de00f405e888d005603ec00480df000a006a021ccaf009100f605e813300e2086c18f82e9113e00e4593802d10ba01da01dc0410d3e42340e0830d18f100de04d8361196a019424340159c021f2c005400d939a005401d800913b200dc00689cf136a0c340a2400d80761b143ee9045090a12c401e82e7139a007c074800d00ad00f601d821f13ad00ee01b830f13b224f401d86c305de274c01e857b0c8e186c02182e1138d00f604189ca8077274c01d803d14b100de49e803713b2014400489d280a3007c01e82ef09be021401b89c90d7227640a78087090a018a01bc05100a6274c0ff9105006d014e02b89c900a2007c27380e300e62952028c01f043e275c02885a11399014635889c90d8a01444e7809b208a1f74242912f10361fd4074805307ce017c6c389370bb9017e03989cc80a7272c2b380791e0a00bc60f40518bfa026c784403d93ae00ee01e893c806f275c01b801f007600f61738c65016e271a01dc4df010a442471c4037806200dc49e40359e122f0415a8bce803b25bc03c80c68037251400ac01f002a006c4a7821f12a5006e00d80150b42253c0048954803700544a79045003a002435a80fd0036066c258805712aa25340f99068803b00244aa8949001216d407e801b033603242fe8cca803700544a780090b6a25542d08e390012255407e82850dc224f422e830d12a630dc49f401589be005400e801b00a61b84035401b89be021400d817512a9007607e801503f624f42e082850ff637da00dc313002b137c07e819b0192006c00e85a112aa015c4a683310946219449e87c51f121e4401a8953002a0e6c1e68335007612dc65c403b810a252403e847105f100d602b84df010a072472781a4803b03f4064819b09be021465e401b80ae03f45c287c51f12066c5bd401589be03f40cd8049013e07ec7a380af06a20d9c16a80a71295003e0cb800f043e002404e400fa08a003c2588485002a0b7c00d801f001b1abc2ff80b30466003453881a50262253200dc1f3032e060c0d08a14802b087c004803a801f12c410f8009001e25dc5598ad500f204c450680d307ce2af2007c4b10012291424282e9001205ec007894514ce01e450683e70e2a2a42007c009001e04c44aa400f82f6121417481f300120b7c0cf80d30e1620140078a0d00f225d44ad86b50d0d003e00483e714d22aec4b486b50b8d003643185a1103a26aa005c2850b821cfc3fc82710bbe088c2ad824d00da094a004d04509da0e3c046800d001641140048101013612cc27685e90d7a0c0c00786a71896008c20288210125003e822800902020034005809b001e049a006c00b208a0024080809b0bd21af48168a11001a003c1878d3d0d421a9c03f8023048a044c6358c2e801f008c4d1803d104100368228009005e17a48168949021a044c4dd400b8bd240b47274009a08a12cc2f486bd205a00240068061019e0054873834700ea0d24282800b001e106402f80cf11b6026c1a880f30f5a159c2138efc802b17a4004902d001a033c8228061195e008c05084b309da1af400d803d07ba312c82285e9205a01ec18181131ddd0036822809b001232bc01180a1096613b42f486bd205a0d74006882100f600f41ee8d3d17ca312c697802b00a231d2006d045096617a41a380750692140c282800d001e0ed420c8d27187a0f0c6994009811a17a40048015024e284200ac00905de0f9c82284b309da12142f486bd0cf6008c00d803d006a02a408f83b1080a04bc0068015003a0244181806f0c46023a004c09b0bd23f9c04982e9061e126404b80088037026c00d408f803e278c50f8a3113ea0c5c515408d8d7a1dca028c05101ad022e0368071008622d466c4071855e010a037c147061501b604d806d0486091c5ae839f0572052c04a813b017d01b60018243195e022c0368243048e13e404d8071003e03e4524895300ae1eb424f816900de375482d408b80da090c12384f900e208e4189801f01f22944524849d01a2275c859809e80db090c12384f9146101a62788d1880cb070c0964061897a01a2025c313195e1b144aa801f01fe07dc17782e914a227bc35a81510c1e1f743398a32807b0f6c50084b3013d0026052803d00c2012c1e18e291c76061400488a71c6238942f2806d00ca02c2036cbe9016a0e4c6a980490a0613b432485c50119019610585430a4247741d091690e39012e080804b18e901860808e36807b0404025803d18e9012e01180610726012a030c04b0162086c030404b8162086c12a403d879638d200bc1450007000c019809b003e005c15c8caf0d8a0bbc174802305be00ec02a90450fba00f425880570b420f9c0254055803e00ac06f8567026d)) (q (ReplayFast.packedGroup 5 0x4006800905d200540099045090a0ae400d800500560f9c00780570f061f7418681c1136a023a007c001001600448228485001e1c3200ac0010016001c008804b12aa015c822800f143a121438640138016026c00f8009000238e417486b10b42411450d89df0036054430786eb03ee19cc4f98a11061a12c402b882b1429004616f800a801b1b14000400b995e0002004c21f0001001e00480008007168404c4001800203f400380f901720572000c01b0016000400180fb05d204fc189800c8017007c00182e9000e00044a78a4b149227a40fb86b502a2183c33980331b69000e00f800700061ae400a800a801b007c02b81310d7233c416e8145006627ba003c2ef0021000600f8085000203ec17782e91c72168405640018002001c005c00d00cd001e00f800100061ac400a40038026253a000c01f0d62199c37086c3220a015c18a81dd0032005c66187cb0016000401c800309b6001c30a810f09f10006000806d003a006a00bc94f002e00340444017803e1b8400b401d86da2d9427c401780ae36bc50b401381022922008c7970091003622e800c800f098400640018002357a001c27f001900060008003004900060118013002e086c0038003005e0074016801118b2237407880210052000415c83bd0eb2017476c40018026005c008821b000600bc46e8265000100860018d128023005c00e821b00060ae400883c91625004610d8003194500060138013002e0074008821b105a000c3ec8b130aa60084078841f083a052400040278046345c00980030436221c08d8d3d055600dc61a40178046004c0038101002e000c41a4017802e079400381010436000c2f88101004e00c4155803f199100c60138003006e3212016c0030cf1009e001803a802f001c080821b00061ee2003c013000e008c293855b000600bc10d91a1002e1d9402687210aaa1d1413580ed050e175462c80f111b9001e00381e5208a03ec00ec0030285005e001802f043638e44348baf1bce077a003c013004600bc10d8f150eca1c847cf8003110e046c4478d3d0baa0aac61a8007021217fc2d44003802e040410d802f04aa2cb45a6824f063e0c7413c830f061a000c04e4017803a009c860830d002e0072013c2e9003a009c0e081bd03560c4c0178121195e0c344148f63087a10841b9886f0205009e174801d028a107400e821b013606d4856801100b60ac471d401d803a008c038401d80e2004c01e8031008200f4038801305be0ddc016802705d20bbc39883d108820c0c14d801d00420c3c02a4027805e086c0138035067e2e72020c03d00e2004c018802f15d61c1419f802706fe) (ReplayFast.packedGroup 1 0x2c00080070012003407f80f901fa000c00282e9019603dc02c86eb013a0c3407a4003800e026c00f800d01fe000c71c400d8016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29835 : (runProg 6 (evenMask 217) (s29835,get4 s29835 0) p29835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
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
  intro h22 h26 h44 h76 h84 h86 h88 h90 h94 h96 h102 h104 h108 h120 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s29835 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),(R (R Z5374 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2104,Z6839,Z2104,Z2104⟩,⟨(R u26 Z2980 26),Z7486,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R Z167 u20 20),(R (R (R Z4280 u22 22) u86 86) u102 102),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5770,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2345,(R (R Z6966 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u94 Z3223 94),(R (R Z7655 u44 44) u108 108),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z380,(R (R Z4789 u22 22) u86 86),Z380,Z380⟩,⟨(R u94 Z1480 94),Z6095,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2525 113),Z7099,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,(R (R Z7844 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1839 u40 40) u44 44),Z6659,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u49 Z2706 49),Z7235,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5391 u22 22) u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2142,(R (R (R Z6877 u44 44) u108 108) u122 122),Z2142,Z2142⟩,⟨(R u127 Z3062 127),(R (R Z7530 u88 88) u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4305 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,(R Z5806 u102 102),Z1287,Z1287⟩,⟨Z2362,Z6999,Z2362,Z2362⟩,⟨(R u127 Z3253 127),(R Z7687 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u94 Z1648 94) 96),(R (R Z6151 u44 44) u108 108),(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨(R u49 Z2542 49),(R (R Z7140 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3491⟩,⟨⟨(R Z694 u30 30),(R Z5159 u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1881,Z6721,Z1881,Z1881⟩,⟨Z2767,Z7270,Z2767,Z2767⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4042,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1006 84),(R (R (R Z5409 u22 22) u86 86) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6898,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R Z3119 u122 122),(R (R Z7565 u88 88) u122 122),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z284,Z4508,Z284,Z284⟩,⟨Z1364,Z5843,Z1364,Z1364⟩,⟨Z2390,Z7031,Z2390,Z2390⟩,⟨(R u127 Z3296 127),Z7763,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z4940 u22 22) u76 76) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1752,(R (R Z6331 u44 44) u108 108),Z1752,Z1752⟩,⟨(R Z2593 u122 122),(R Z7169 u122 122),(R Z2593 u122 122),(R Z2593 u122 122)⟩,Z3545⟩,⟨⟨(R u94 Z716 94),Z5183,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1933,Z6746,Z1933,Z1933⟩,⟨(R u63 Z2815 63),Z7360,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4164,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1064,(R Z5621 u102 102),Z1064,Z1064⟩,⟨Z2300,Z6929,Z2300,Z2300⟩,⟨(R u127 Z3164 127),Z7608,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4722 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1397 26),(R (R Z6012 u44 44) u108 108),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R Z2475 u40 40) u44 44),Z7058,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3357,(R Z7795 u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5024 u76 76) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1788,(R (R Z6549 u44 44) u108 108),Z1788,Z1788⟩,⟨Z2655,(R Z7211 u88 88),Z2655,Z2655⟩,Z3595⟩,⟨⟨(R u79 Z747 79),(R (R Z5344 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2010 104),(R (R Z6788 u44 44) u108 108),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2912,(R (R Z7429 u44 44) u108 108),Z2912,Z2912⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R (R Z5379 u22 22) u86 86) u120 120),Z811,Z811⟩,⟨Z2112,Z6846,Z2112,Z2112⟩,⟨Z2986,(R (R (R Z7496 u44 44) u88 88) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4287 u22 22) u86 86),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R Z1204 u20 20) u22 22) u32 32),Z5788,(R (R (R Z1204 u20 20) u22 22) u32 32),(R (R (R Z1204 u20 20) u22 22) u32 32)⟩,⟨Z2350,Z6972,Z2350,Z2350⟩,⟨(R u63 Z3235 63),Z7664,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4793 u22 22) u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1492,Z6108,Z1492,Z1492⟩,⟨(R u113 Z2529 113),(R (R Z7113 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,(R (R (R Z7848 u44 44) u108 108) u122 122),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5083 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 Z1845 104),(R (R Z6676 u44 44) u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2727 113),(R (R Z7252 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3665⟩⟩,⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨(R Z941 u20 20),(R (R Z5396 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2146,Z6881,Z2146,Z2146⟩,⟨Z3073,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4309 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1296 26),(R Z5810 u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2366,Z7007,Z2366,Z2366⟩,⟨(R u127 Z3260 127),(R Z7740 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4891 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6163,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),(R (R Z7147 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3500⟩,⟨⟨Z702,(R Z5163 u102 102),Z702,Z702⟩,⟨Z1896,Z6729,Z1896,Z1896⟩,⟨(R Z2777 u22 22),(R (R (R Z7286 u44 44) u108 108) u122 122),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1016 84),(R (R Z5413 u22 22) u86 86),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2212 u44 44),Z6902,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7575,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4617 u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1371,(R Z5854 u120 120),Z1371,Z1371⟩,⟨(R Z2398 u102 102),(R Z7035 u122 122),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3318,(R Z7767 u122 122),Z3318,Z3318⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4945 u22 22) u76 76) u86 86),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1760 u102 102),(R Z6372 u88 88),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2621 113),Z7179,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3551⟩,⟨⟨(R u15 Z727 15),(R (R Z5315 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1943,(R (R Z6759 u44 44) u108 108),Z1943,Z1943⟩,⟨(R u127 Z2849 127),Z7368,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4184,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1074 u86 86),Z5631,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2315,Z6943,Z2315,Z2315⟩,⟨Z3182,(R (R Z7624 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z353,(R Z4743 u76 76),Z353,Z353⟩,⟨(R u96 (R u84 Z1425 84) 96),Z6023,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7083 u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3375,(R (R Z7810 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z586,(R Z5035 u76 76),Z586,Z586⟩,⟨Z1798,(R Z6568 u122 122),Z1798,Z1798⟩,⟨(R Z2669 u20 20),Z7218,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3633⟩,⟨⟨(R u79 Z753 79),(R (R Z5348 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2063 104),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2930 49),(R (R Z7448 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3869,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5383 u22 22) u86 86) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2121,(R Z6855 u122 122),Z2121,Z2121⟩,⟨(R u63 Z3031 63),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4297 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1236 26),(R Z5795 u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2354,Z6979,Z2354,Z2354⟩,⟨(R u63 Z3241 63),(R (R Z7679 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z406,(R (R Z4797 u22 22) u86 86),Z406,Z406⟩,⟨(R u94 Z1536 94),Z6119,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2533 113),Z7129,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,(R Z7852 u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5087 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 Z1856 104),(R (R Z6684 u44 44) u108 108),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2738 113),(R Z7256 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3986 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z951 84),(R (R Z5401 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2156,Z6886,Z2156,Z2156⟩,⟨Z3093,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z251,(R Z4336 u102 102),Z251,Z251⟩,⟨(R u26 Z1303 26),(R (R Z5815 u102 102) u120 120),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2375,Z7013,Z2375,Z2375⟩,⟨(R u63 Z3266 63),(R Z7747 u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4901 u120 120),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6188,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),Z7159,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3517⟩,⟨⟨(R u94 Z707 94),Z5174,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1919 u102 102),Z6733,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z7291 u122 122),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4120 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1020 84),(R (R Z5417 u22 22) u86 86),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2231,Z6907,Z2231,Z2231⟩,⟨(R u63 Z3128 63),(R (R Z7592 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4626,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1381,Z5864,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7041,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,Z7774,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R (R Z4949 u22 22) u76 76) u86 86) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1765,(R (R (R Z6384 u44 44) u88 88) u108 108),Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z7190,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3574⟩,⟨⟨(R u15 Z732 15),(R (R Z5322 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1977,(R Z6763 u122 122),Z1977,Z1977⟩,⟨Z2863,(R (R Z7390 u44 44) u108 108),Z2863,Z2863⟩,Z3765⟩⟩,⟨⟨⟨Z141,(R (R Z4264 u22 22) u86 86),Z141,Z141⟩,⟨Z1154,(R Z5650 u120 120),Z1154,Z1154⟩,⟨Z2326,(R Z6949 u88 88),Z2326,Z2326⟩,⟨(R Z3200 u30 30),Z7630,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z365,(R (R Z4752 u22 22) u86 86),Z365,Z365⟩,⟨Z1447,Z6063,Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3393,(R Z7817 u122 122),Z3393,Z3393⟩⟩,⟨⟨(R Z590 u44 44),(R Z5047 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1814,Z6607,Z1814,Z1814⟩,⟨(R Z2673 u20 20),Z7224,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3641⟩,⟨⟨(R u15 Z759 15),(R (R Z5353 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R Z6813 u44 44) u108 108),(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨(R u113 Z2955 113),Z7459,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2134,(R (R Z6869 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u127 Z3050 127),(R Z7523 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4301 u22 22) u86 86) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1282 u90 90),(R Z5800 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2358,Z6993,Z2358,Z2358⟩,⟨(R u127 Z3248 127),Z7683,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4864,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6139,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z7134,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3465⟩,⟨⟨Z676,(R Z5129 u102 102),Z676,Z676⟩,⟨(R Z1868 u108 108),(R Z6711 u122 122),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2750,Z7263,Z2750,Z2750⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4018,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z999 84),(R (R (R Z5405 u22 22) u86 86) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2171,Z6892,Z2171,Z2171⟩,⟨(R Z3097 u44 44),(R (R (R Z7559 u44 44) u88 88) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z271 u22 22),Z4442,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R u26 Z1311 26) u30 30),Z5824,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2381,(R (R Z7027 u44 44) u108 108),Z2381,Z2381⟩,⟨(R u63 Z3272 63),(R (R Z7759 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4918 u76 76) u120 120),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1733,(R (R Z6216 u44 44) u108 108),Z1733,Z1733⟩,⟨(R u113 Z2571 113),(R (R Z7164 u44 44) u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3525⟩,⟨⟨Z712,Z5178,Z712,Z712⟩,⟨Z1929,Z6738,Z1929,Z1929⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7341,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4152,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1044 u22 22),Z5504,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2238 u108 108),Z6915,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),(R (R Z7600 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4672,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1390 u95 95),(R Z5975 u88 88),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7048 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3335,(R (R Z7789 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4988 u76 76) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1782,(R (R Z6432 u44 44) u108 108),Z1782,Z1782⟩,⟨(R u113 Z2636 113),(R Z7202 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3579⟩,⟨⟨(R u79 Z742 79),(R (R Z5326 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2004 104),(R (R Z6774 u44 44) u108 108),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2877,(R Z7396 u122 122),Z2877,Z2877⟩,Z3774⟩⟩,⟨⟨⟨Z159,(R (R Z4274 u22 22) u86 86),Z159,Z159⟩,⟨Z1174,(R Z5678 u102 102),Z1174,Z1174⟩,⟨Z2330,(R Z6957 u88 88),Z2330,Z2330⟩,⟨(R u94 Z3212 94),(R (R Z7647 u44 44) u108 108),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z376 u40 40),Z4766,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R Z1469 u30 30),(R (R Z6084 u44 44) u108 108),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2518 49),(R (R Z7094 u88 88) u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,(R (R (R Z7836 u44 44) u108 108) u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5073 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1821,Z6624,Z1821,Z1821⟩,⟨(R u84 Z2689 84),Z7229,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3647⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5360 u22 22) u86 86) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2083,(R Z6817 u122 122),Z2083,Z2083⟩,⟨(R u26 Z2969 26),(R (R Z7479 u44 44) u108 108),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z5375 u22 22) u86 86),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2107,Z6840,Z2107,Z2107⟩,⟨(R u26 Z2981 26),(R Z7489 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z4282 u22 22) u86 86),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1181 u95 95),Z5772,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2347,Z6967,Z2347,Z2347⟩,⟨(R Z3224 u122 122),Z7658,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u104 Z383 104),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u94 Z1481 94),Z6096,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2526 113),(R (R Z7102 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3439,(R (R (R Z7845 u44 44) u108 108) u122 122),Z3439,Z3439⟩⟩,⟨⟨Z643,(R (R Z5080 u22 22) u86 86),Z643,Z643⟩,⟨(R (R Z1840 u40 40) u44 44),Z6663,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2707 49),Z7236,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R Z5393 u22 22) u86 86),Z917,Z917⟩,⟨Z2143,Z6878,Z2143,Z2143⟩,⟨(R u127 Z3063 127),(R Z7533 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4306 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1290 26),(R Z5807 u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2363,(R Z7000 u122 122),Z2363,Z2363⟩,⟨(R u127 Z3254 127),(R (R Z7736 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4881,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R Z6152 u44 44) u108 108),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2543 49),Z7142,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3495⟩,⟨⟨(R Z695 u30 30),(R Z5160 u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1892,Z6723,Z1892,Z1892⟩,⟨Z2774,(R (R Z7283 u44 44) u108 108),Z2774,Z2774⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4044,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1010 84),(R (R Z5410 u22 22) u86 86),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2187 u122 122),Z6899,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7566 u88 88) u122 122),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R Z294 u86 86),Z4561,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1366,(R Z5847 u120 120),Z1366,Z1366⟩,⟨Z2393,Z7032,Z2393,Z2393⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7764,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4942 u22 22) u76 76) u86 86),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1754,(R Z6348 u122 122),Z1754,Z1754⟩,⟨(R u49 Z2597 49),(R Z7171 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3546⟩,⟨⟨(R u94 Z717 94),Z5188,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1934,(R Z6747 u122 122),Z1934,Z1934⟩,⟨(R u63 Z2826 63),(R Z7361 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4166,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1070 u86 86),(R (R Z5622 u102 102) u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2305,Z6930,Z2305,Z2305⟩,⟨(R u127 Z3165 127),Z7610,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4732,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1398 26),Z6015,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7067 u122 122),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3359,(R (R Z7803 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5025 u76 76) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1789,(R (R Z6551 u44 44) u108 108),Z1789,Z1789⟩,⟨Z2658,(R (R Z7214 u88 88) u122 122),Z2658,Z2658⟩,Z3613⟩,⟨⟨(R u79 Z748 79),(R (R Z5345 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2013 104),Z6790,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2917 49),Z7431,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5380 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2113,(R Z6847 u122 122),Z2113,Z2113⟩,⟨Z3018,(R Z7498 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4292 u22 22) u86 86),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5789 u102 102),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2351,Z6974,Z2351,Z2351⟩,⟨(R u63 Z3237 63),Z7665,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4794 u22 22) u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1499 u95 95),Z6111,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2530 113),Z7115,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3454,Z7849,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5084 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 Z1850 104),(R (R Z6679 u44 44) u108 108),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2731 113),Z7253,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z948 84),(R (R Z5398 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2153,(R Z6882 u122 122),Z2153,Z2153⟩,⟨Z3082,(R Z7542 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4310 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1297 26),(R (R Z5811 u102 102) u120 120),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2368,Z7010,Z2368,Z2368⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7743 u44 44) u108 108),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4893,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6164,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),Z7150,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3501⟩,⟨⟨(R u94 Z703 94),(R Z5164 u102 102),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1897,(R Z6730 u122 122),Z1897,Z1897⟩,⟨(R Z2778 u22 22),Z7287,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4086 u76 76) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z5414 u22 22) u86 86),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R Z2214 u44 44),(R Z6903 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3124,Z7576,Z3124,Z3124⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4620 u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1375,Z5856,Z1375,Z1375⟩,⟨(R Z2399 u102 102),(R Z7036 u122 122),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3320,(R Z7768 u122 122),Z3320,Z3320⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4946 u22 22) u76 76) u86 86),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1761 u102 102),(R Z6379 u88 88),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2622 113),Z7184,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3564⟩,⟨⟨(R u15 Z728 15),(R (R Z5317 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1944,Z6760,Z1944,Z1944⟩,⟨(R u127 Z2850 127),Z7371,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4254 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1129,Z5632,Z1129,Z1129⟩,⟨Z2316,Z6944,Z2316,Z2316⟩,⟨Z3194,(R (R (R Z7626 u44 44) u108 108) u122 122),Z3194,Z3194⟩⟩,⟨⟨Z356,(R Z4744 u76 76),Z356,Z356⟩,⟨(R u96 Z1427 96),(R Z6028 u122 122),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u104 Z2494 104),(R Z7085 u88 88),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3378,(R (R (R Z7811 u44 44) u108 108) u122 122),Z3378,Z3378⟩⟩,⟨⟨(R Z587 u44 44),(R Z5038 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1800,Z6579,Z1800,Z1800⟩,⟨(R Z2670 u20 20),Z7219,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3635⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5349 u22 22) u86 86) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2065 104),Z6806,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2932 49),Z7451,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2128,(R (R Z6858 u44 44) u108 108),Z2128,Z2128⟩,⟨(R u63 Z3037 63),(R Z7508 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4298 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1247,(R Z5796 u102 102),Z1247,Z1247⟩,⟨Z2355,Z6980,Z2355,Z2355⟩,⟨(R u63 Z3242 63),(R (R Z7680 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4798 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z6120,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2534 113),Z7131,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3460⟩,⟨⟨(R u79 Z659 79),Z5094,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z1857 104),(R (R (R Z6687 u44 44) u108 108) u122 122),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2743 113),Z7257,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3987 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z960,(R (R Z5402 u22 22) u86 86),Z960,Z960⟩,⟨(R Z2162 u44 44),(R Z6887 u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3094 u44 44),(R (R Z7556 u88 88) u122 122),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z262,Z4356,Z262,Z262⟩,⟨(R u26 Z1304 26),(R Z5816 u102 102),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2377,Z7014,Z2377,Z2377⟩,⟨(R u63 Z3267 63),(R (R Z7754 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z472,(R (R (R Z4905 u22 22) u76 76) u86 86),Z472,Z472⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6203,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2551 49),Z7161,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3519⟩,⟨⟨(R u94 Z709 94),(R Z5175 u120 120),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1920 u102 102),(R Z6734 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z7292 u122 122),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,Z3722⟩⟩,⟨⟨⟨Z88,(R (R Z4125 u22 22) u86 86),Z88,Z88⟩,⟨(R (R u84 Z1021 84) u88 88),Z5469,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2235,Z6909,Z2235,Z2235⟩,⟨(R u63 Z3140 63),Z7593,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4644,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1382,Z5865,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7043,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,(R (R Z7782 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1770,(R Z6388 u88 88),Z1770,Z1770⟩,⟨(R u113 Z2633 113),Z7193,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3575⟩,⟨⟨(R u15 Z735 15),(R (R Z5323 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1998 u40 40),Z6766,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2866,(R (R (R Z7391 u44 44) u108 108) u122 122),Z2866,Z2866⟩,Z3767⟩⟩,⟨⟨⟨Z146,(R (R Z4266 u22 22) u86 86),Z146,Z146⟩,⟨Z1167,(R Z5663 u102 102),Z1167,Z1167⟩,⟨Z2327,(R Z6951 u88 88),Z2327,Z2327⟩,⟨(R Z3201 u30 30),(R Z7631 u122 122),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z367,Z4760,Z367,Z367⟩,⟨Z1464,Z6069,Z1464,Z1464⟩,⟨(R u49 Z2510 49),(R Z7091 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3394,(R (R Z7833 u44 44) u108 108),Z3394,Z3394⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5054 u76 76) u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1815,(R (R Z6611 u44 44) u108 108),Z1815,Z1815⟩,⟨(R u84 Z2682 84),Z7225,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3642⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z6814,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R u113 Z2956 113),(R Z7460 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,(R (R (R Z5388 u22 22) u86 86) u102 102),Z864,Z864⟩,⟨Z2135,(R (R Z6874 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u127 Z3051 127),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4302 u22 22) u86 86) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1283 u90 90),(R Z5801 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2359,(R (R Z6996 u44 44) u108 108),Z2359,Z2359⟩,⟨(R u127 Z3249 127),(R Z7684 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4870 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6140,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),Z7135,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3467⟩,⟨⟨Z689,(R Z5148 u102 102),Z689,Z689⟩,⟨Z1871,(R Z6712 u122 122),Z1871,Z1871⟩,⟨Z2753,(R Z7264 u122 122),Z2753,Z2753⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1000 84),(R (R Z5406 u22 22) u86 86),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2180,Z6893,Z2180,Z2180⟩,⟨Z3106,(R (R (R (R Z7560 u44 44) u88 88) u108 108) u122 122),Z3106,Z3106⟩⟩,⟨⟨(R Z272 u22 22),Z4462,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1341,(R Z5836 u120 120),Z1341,Z1341⟩,⟨Z2384,(R (R Z7028 u44 44) u108 108),Z2384,Z2384⟩,⟨(R u127 Z3291 127),(R (R Z7760 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4919 u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1735,Z6219,Z1735,Z1735⟩,⟨(R u113 Z2573 113),(R (R Z7165 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3536⟩,⟨⟨(R u94 Z713 94),Z5179,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1930,Z6739,Z1930,Z1930⟩,⟨Z2806,Z7353,Z2806,Z2806⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4154 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1046 u22 22),Z5591,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2240 u108 108),(R Z6916 u122 122),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),Z7601,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4682 u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1392 u95 95),Z5991,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7050,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3341,(R (R (R Z7790 u44 44) u108 108) u122 122),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z551 79),(R Z4990 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1783,Z6444,Z1783,Z1783⟩,⟨Z2647,(R Z7203 u88 88),Z2647,Z2647⟩,Z3589⟩,⟨⟨(R u79 Z743 79),(R (R Z5340 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2006 104),Z6777,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2880 u40 40),(R Z7397 u122 122),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3793⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4275 u22 22) u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5700,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2342,(R (R Z6958 u88 88) u122 122),Z2342,Z2342⟩,⟨(R u94 Z3213 94),Z7648,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4784 u22 22) u86 86),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z1470 u30 30),Z6087,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2521 49),Z7095,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3432,(R Z7839 u122 122),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5075 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1822,(R Z6628 u122 122),Z1822,Z1822⟩,⟨(R u84 Z2693 84),Z7230,(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3649⟩,⟨⟨(R u15 Z767 15),(R (R Z5361 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2084,(R (R Z6824 u44 44) u108 108),Z2084,Z2084⟩,⟨(R u26 Z2972 26),(R (R Z7480 u44 44) u108 108),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z793 79),(R (R Z5376 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2108,(R (R Z6843 u44 44) u108 108),Z2108,Z2108⟩,⟨(R u26 Z2983 26),(R Z7491 u88 88),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4284 u22 22) u86 86),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1192,Z5773,Z1192,Z1192⟩,⟨Z2348,Z6968,Z2348,Z2348⟩,⟨(R u63 Z3233 63),(R (R Z7662 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4791 u22 22) u86 86),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u94 Z1482 94),(R Z6100 u122 122),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2527 113),Z7104,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3445,(R (R Z7846 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5081 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6668,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2717 49),(R Z7237 u122 122),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R (R (R Z5394 u22 22) u86 86) u120 120),Z935,Z935⟩,⟨Z2144,Z6879,Z2144,Z2144⟩,⟨Z3068,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4307 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1291 26),(R (R Z5808 u102 102) u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2364,(R (R Z7004 u44 44) u108 108),Z2364,Z2364⟩,⟨(R u127 Z3255 127),Z7738,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4887,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6155,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2544 49),(R Z7144 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3496⟩,⟨⟨(R Z696 u30 30),(R Z5161 u102 102),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1893,(R (R Z6726 u44 44) u108 108),Z1893,Z1893⟩,⟨(R Z2775 u22 22),(R (R Z7284 u44 44) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4052 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1011 84),(R (R Z5411 u22 22) u86 86),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6900 u122 122),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7573 u44 44) u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4593 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1369,Z5849,Z1369,Z1369⟩,⟨(R Z2395 u102 102),(R Z7033 u122 122),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7765 u122 122),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1758,(R Z6363 u88 88),Z1758,Z1758⟩,⟨(R u49 Z2598 49),(R Z7172 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3547⟩,⟨⟨Z719,Z5189,Z719,Z719⟩,⟨Z1941,Z6751,Z1941,Z1941⟩,⟨(R u127 Z2846 127),Z7362,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4176,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),(R Z5623 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2312,(R Z6931 u122 122),Z2312,Z2312⟩,⟨(R u127 Z3166 127),(R (R Z7618 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4733 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1404,Z6019,Z1404,Z1404⟩,⟨(R Z2477 u44 44),(R Z7068 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3372,(R (R Z7808 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z576,(R (R Z5027 u76 76) u102 102),Z576,Z576⟩,⟨Z1791,(R (R Z6552 u44 44) u108 108),Z1791,Z1791⟩,⟨Z2661,Z7215,Z2661,Z2661⟩,Z3620⟩,⟨⟨(R u79 Z750 79),(R (R Z5346 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2029,Z6791,Z2029,Z2029⟩,⟨(R u49 Z2920 49),Z7432,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5381 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2115,(R (R Z6851 u44 44) u108 108),Z2115,Z2115⟩,⟨(R u63 Z3024 63),(R Z7499 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4294 u22 22) u86 86),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R (R Z1208 u20 20) u22 22) u32 32),(R Z5790 u102 102),(R (R (R Z1208 u20 20) u22 22) u32 32),(R (R (R Z1208 u20 20) u22 22) u32 32)⟩,⟨Z2352,(R (R Z6977 u44 44) u108 108),Z2352,Z2352⟩,⟨(R u63 Z3238 63),(R (R Z7673 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4795 u22 22) u86 86),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z6115 u88 88),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2531 113),Z7116,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3455,(R Z7850 u122 122),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5085 u22 22) u86 86) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 Z1851 104),(R (R Z6680 u44 44) u108 108),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2732 113),Z7254,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z949 84),(R (R Z5399 u22 22) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2154,(R Z6883 u122 122),Z2154,Z2154⟩,⟨Z3086,(R Z7544 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z244,(R (R Z4311 u22 22) u86 86),Z244,Z244⟩,⟨(R u26 Z1298 26),(R Z5812 u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2369,(R (R Z7011 u44 44) u108 108),Z2369,Z2369⟩,⟨Z3264,Z7744,Z3264,Z3264⟩⟩,⟨⟨(R u65 Z452 65),(R Z4895 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6168 u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2548 49),(R Z7151 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3505⟩,⟨⟨(R u94 Z705 94),Z5172,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1912,Z6731,Z1912,Z1912⟩,⟨(R Z2779 u22 22),(R Z7289 u122 122),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4088 u76 76) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1018 84) u88 88),(R (R (R Z5415 u22 22) u86 86) u120 120),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z2229,Z6904,Z2229,Z2229⟩,⟨(R u63 Z3126 63),Z7588,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4622,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1376,(R Z5857 u120 120),Z1376,Z1376⟩,⟨(R Z2400 u102 102),(R Z7039 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3321,Z7770,Z3321,Z3321⟩⟩,⟨⟨Z512,(R (R (R Z4947 u22 22) u76 76) u86 86),Z512,Z512⟩,⟨Z1762,(R Z6380 u88 88),Z1762,Z1762⟩,⟨(R u113 Z2623 113),Z7186,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3566⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1946 u40 40),Z6761,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z2852 127),Z7374,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4256 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1130,Z5634,Z1130,Z1130⟩,⟨Z2318,(R Z6946 u88 88),Z2318,Z2318⟩,⟨Z3198,Z7627,Z3198,Z3198⟩⟩,⟨⟨Z359,(R Z4747 u76 76),Z359,Z359⟩,⟨(R u84 Z1429 84),Z6032,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u104 Z2495 104),(R Z7087 u88 88),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3380,Z7813,Z3380,Z3380⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5039 u76 76) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1812,(R (R Z6583 u44 44) u108 108),Z1812,Z1812⟩,⟨(R Z2671 u20 20),(R (R Z7222 u44 44) u108 108),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3637⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5350 u22 22) u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 Z2074 104),Z6808,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2952 113),(R Z7452 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2131,Z6860,Z2131,Z2131⟩,⟨(R u127 Z3045 127),(R Z7510 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4299 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1274,(R Z5797 u102 102),Z1274,Z1274⟩,⟨Z2356,(R Z6981 u122 122),Z2356,Z2356⟩,⟨(R u63 Z3244 63),(R (R (R Z7681 u44 44) u108 108) u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4809,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z6131,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2535 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3462⟩,⟨⟨(R u79 Z660 79),(R Z5118 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1860,(R (R (R Z6688 u44 44) u108 108) u122 122),Z1860,Z1860⟩,⟨(R u113 Z2744 113),(R (R Z7260 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3988 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R (R Z5403 u22 22) u86 86),Z969,Z969⟩,⟨Z2167,Z6888,Z2167,Z2167⟩,⟨(R Z3095 u44 44),(R (R (R Z7557 u44 44) u88 88) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z268 u22 22),Z4364,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u26 Z1308 26),(R Z5820 u120 120),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2378,(R Z7015 u122 122),Z2378,Z2378⟩,⟨(R u63 Z3269 63),Z7755,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4911 u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1712,Z6211,Z1712,Z1712⟩,⟨(R u113 Z2568 113),(R Z7162 u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3521⟩,⟨⟨Z710,Z5176,Z710,Z710⟩,⟨(R Z1922 u102 102),Z6735,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z7298,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4126 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u84 Z1022 84) u88 88),(R Z5477 u102 102),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R Z2236 u108 108),(R (R Z6912 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3149,Z7595,Z3149,Z3149⟩⟩,⟨⟨(R u15 Z320 15),Z4656,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1388 u95 95),Z5868,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7044,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3326,(R (R Z7787 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1771,(R Z6396 u88 88),Z1771,Z1771⟩,⟨(R u113 Z2634 113),Z7198,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3577⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5324 u22 22) u86 86) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2001 u40 40),Z6769,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2872,(R Z7394 u122 122),Z2872,Z2872⟩,Z3769⟩⟩,⟨⟨⟨Z148,(R (R Z4268 u22 22) u86 86),Z148,Z148⟩,⟨Z1168,(R Z5673 u102 102),Z1168,Z1168⟩,⟨Z2328,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2328,Z2328⟩,⟨(R Z3202 u30 30),(R Z7632 u122 122),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z370,Z4764,Z370,Z370⟩,⟨Z1466,(R (R Z6081 u44 44) u108 108),Z1466,Z1466⟩,⟨(R u49 Z2514 49),(R Z7092 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,(R (R Z7834 u44 44) u108 108),Z3395,Z3395⟩⟩,⟨⟨Z618,(R (R Z5055 u76 76) u120 120),Z618,Z618⟩,⟨Z1817,(R (R Z6612 u44 44) u108 108),Z1817,Z1817⟩,⟨(R u84 Z2683 84),(R Z7226 u122 122),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3644⟩,⟨⟨(R u15 Z762 15),(R (R Z5356 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u104 Z2081 104) u120 120),Z6815,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u113 Z2958 113),Z7462,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z5389 u22 22) u86 86) u102 102),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2136,(R (R Z6875 u44 44) u108 108),Z2136,Z2136⟩,⟨(R u127 Z3056 127),(R Z7527 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4303 u22 22) u86 86) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1285 u90 90),(R Z5802 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2360,Z6997,Z2360,Z2360⟩,⟨(R u127 Z3250 127),Z7685,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4871 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z6147,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u113 Z2540 113),(R Z7136 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3488⟩,⟨⟨(R Z692 u30 30),Z5150,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1873,Z6713,Z1873,Z1873⟩,⟨Z2756,Z7266,Z2756,Z2756⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4022,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1004 84),(R (R Z5407 u22 22) u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6895,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3115,(R Z7562 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R Z273 u22 22),Z4482,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1362,Z5837,Z1362,Z1362⟩,⟨Z2386,(R (R Z7029 u44 44) u108 108),Z2386,Z2386⟩,⟨(R u127 Z3293 127),(R (R Z7761 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z492,(R (R (R Z4937 u22 22) u76 76) u86 86),Z492,Z492⟩,⟨Z1736,(R (R Z6276 u44 44) u108 108),Z1736,Z1736⟩,⟨(R u113 Z2574 113),(R (R (R Z7166 u44 44) u108 108) u122 122),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3539⟩,⟨⟨(R u94 Z714 94),(R Z5180 u120 120),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1931,(R (R Z6743 u44 44) u108 108),Z1931,Z1931⟩,⟨(R u63 Z2811 63),(R (R Z7357 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4158,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1048 u22 22),(R Z5608 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2241,Z6922,Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R Z7604 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4704,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1393 u95 95),Z6007,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7051,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3351,(R Z7793 u122 122),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z555 79),(R Z5014 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1786,(R Z6447 u122 122),Z1786,Z1786⟩,⟨Z2652,(R Z7205 u88 88),Z2652,Z2652⟩,Z3591⟩,⟨⟨(R u79 Z744 79),(R (R Z5342 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2007 104),Z6783,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2883 u40 40),(R Z7399 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3794⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4276 u22 22) u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5754 u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2343,Z6959,Z2343,Z2343⟩,⟨(R u94 Z3218 94),Z7649,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4786 u22 22) u86 86),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u94 Z1478 94),Z6088,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2522 49),Z7097,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3433,Z7840,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5076 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1828,(R (R Z6655 u44 44) u108 108),Z1828,Z1828⟩,⟨(R Z2694 u120 120),(R (R Z7233 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3651⟩,⟨⟨(R u79 Z786 79),(R (R Z5362 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2086,Z6827,Z2086,Z2086⟩,⟨Z2977,(R (R Z7481 u44 44) u108 108),Z2977,Z2977⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z5378 u22 22) u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2110,Z6845,Z2110,Z2110⟩,⟨(R u26 Z2984 26),(R Z7495 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4285 u22 22) u86 86),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R (R Z1203 u20 20) u22 22) u32 32),(R Z5783 u120 120),(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R (R Z1203 u20 20) u22 22) u32 32)⟩,⟨Z2349,Z6969,Z2349,Z2349⟩,⟨(R u63 Z3234 63),Z7663,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z390,(R (R Z4792 u22 22) u86 86),Z390,Z390⟩,⟨Z1490,Z6103,Z1490,Z1490⟩,⟨(R u113 Z2528 113),Z7105,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3451,(R (R (R Z7847 u44 44) u108 108) u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5082 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z6675 u44 44) u108 108),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2719 49),Z7249,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R (R Z5395 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2145,(R Z6880 u122 122),Z2145,Z2145⟩,⟨Z3071,(R (R Z7538 u88 88) u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4308 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1292 26),(R Z5809 u102 102),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2365,Z7006,Z2365,Z2365⟩,⟨(R u127 Z3257 127),Z7739,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4889,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6156,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2545 49),Z7146,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3498⟩,⟨⟨(R Z697 u30 30),(R (R Z5162 u102 102) u120 120),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1894,Z6728,Z1894,Z1894⟩,⟨(R Z2776 u22 22),(R (R Z7285 u44 44) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1012 84),(R (R (R Z5412 u22 22) u86 86) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2189,Z6901,Z2189,Z2189⟩,⟨(R Z3122 u108 108),Z7574,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4608 u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1370,Z5853,Z1370,Z1370⟩,⟨(R Z2396 u102 102),Z7034,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3317,Z7766,Z3317,Z3317⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z4944 u22 22) u76 76) u86 86),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1759 u102 102),(R Z6371 u88 88),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2610 49),Z7173,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3550⟩,⟨⟨(R u15 Z726 15),(R (R Z5314 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1942,Z6752,Z1942,Z1942⟩,⟨(R u127 Z2847 127),Z7367,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4180 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1072 u86 86),(R Z5624 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2313,(R (R Z6941 u44 44) u108 108),Z2313,Z2313⟩,⟨Z3177,(R (R Z7623 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1410 26),Z6021,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2478 u40 40),(R Z7082 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3373,(R (R Z7809 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z579,(R (R Z5028 u76 76) u102 102),Z579,Z579⟩,⟨Z1796,Z6555,Z1796,Z1796⟩,⟨Z2664,Z7217,Z2664,Z2664⟩,Z3632⟩,⟨⟨(R u79 Z751 79),(R (R Z5347 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2061 104),(R Z6792 u122 122),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2921 49),Z7445,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2116,Z6854,Z2116,Z2116⟩,⟨(R u63 Z3025 63),(R Z7502 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z194,(R (R Z4296 u22 22) u86 86),Z194,Z194⟩,⟨Z1235,(R Z5791 u102 102),Z1235,Z1235⟩,⟨Z2353,Z6978,Z2353,Z2353⟩,⟨(R u63 Z3239 63),(R (R Z7678 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4796 u22 22) u86 86) u120 120),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z6116 u88 88),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2532 113),Z7128,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,(R Z7851 u122 122),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5086 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1854,(R (R Z6683 u44 44) u108 108),Z1854,Z1854⟩,⟨(R u113 Z2733 113),Z7255,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3911 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z950 84),(R (R (R Z5400 u22 22) u86 86) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2155,Z6884,Z2155,Z2155⟩,⟨(R Z3092 u44 44),(R (R Z7545 u88 88) u122 122),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z247,(R (R Z4312 u22 22) u86 86),Z247,Z247⟩,⟨(R u26 Z1302 26),(R Z5813 u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2370,Z7012,Z2370,Z2370⟩,⟨(R u63 Z3265 63),Z7746,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z459,Z4896,Z459,Z459⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6175,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),(R (R Z7158 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3506⟩,⟨⟨Z706,Z5173,Z706,Z706⟩,⟨(R Z1918 u102 102),Z6732,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7290,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4104 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1019 84) u88 88),(R (R (R Z5416 u22 22) u86 86) u120 120),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z2230,Z6905,Z2230,Z2230⟩,⟨(R u63 Z3127 63),Z7589,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z300,Z4624,Z300,Z300⟩,⟨Z1377,Z5859,Z1377,Z1377⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7040,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3322,(R (R Z7771 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1763 u102 102),(R (R (R Z6383 u44 44) u88 88) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2624 113),Z7189,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3572⟩,⟨⟨(R u15 Z731 15),(R (R Z5320 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1950 u40 40),Z6762,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2855 u120 120),(R (R Z7388 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3764⟩⟩,⟨⟨⟨Z139,(R (R Z4262 u22 22) u86 86),Z139,Z139⟩,⟨Z1153,Z5643,Z1153,Z1153⟩,⟨Z2319,(R Z6947 u88 88),Z2319,Z2319⟩,⟨(R Z3199 u30 30),Z7628,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z364,(R (R Z4748 u76 76) u120 120),Z364,Z364⟩,⟨(R u96 (R u84 Z1438 84) 96),Z6035,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R Z2503 u108 108),(R Z7089 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3392,Z7815,Z3392,Z3392⟩⟩,⟨⟨(R Z589 u44 44),(R Z5040 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1813,(R (R Z6584 u44 44) u108 108),Z1813,Z1813⟩,⟨(R Z2672 u20 20),Z7223,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3639⟩,⟨⟨Z758,(R (R Z5351 u22 22) u86 86),Z758,Z758⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),Z6812,(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u113 Z2953 113),Z7453,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2133,Z6861,Z2133,Z2133⟩,⟨(R u127 Z3049 127),(R (R Z7511 u88 88) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4300 u22 22) u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1277,(R Z5798 u102 102),Z1277,Z1277⟩,⟨Z2357,Z6992,Z2357,Z2357⟩,⟨(R u63 Z3247 63),Z7682,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4861,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6136,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),Z7133,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3463⟩,⟨⟨Z671,Z5120,Z671,Z671⟩,⟨(R u104 Z1863 104),Z6696,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2745 113),Z7261,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4016 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z998 84),(R (R Z5404 u22 22) u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2169,Z6891,Z2169,Z2169⟩,⟨(R Z3096 u44 44),(R (R (R Z7558 u44 44) u88 88) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z270 u22 22),Z4438,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u26 Z1309 26) u30 30),Z5823,(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨Z2380,(R (R Z7022 u44 44) u108 108),Z2380,Z2380⟩,⟨(R u63 Z3270 63),(R Z7758 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z474,(R (R Z4912 u76 76) u102 102),Z474,Z474⟩,⟨Z1723,(R (R Z6215 u44 44) u108 108),Z1723,Z1723⟩,⟨(R u113 Z2570 113),(R (R Z7163 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3524⟩,⟨⟨(R u94 Z711 94),Z5177,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1923,Z6736,Z1923,Z1923⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7338 u44 44) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4127 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,Z5490,Z1023,Z1023⟩,⟨(R Z2237 u108 108),Z6913,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3151 127),(R Z7596 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4668,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1389 u95 95),Z5963,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7045,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3328,(R (R Z7788 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z531 15),(R Z4959 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1772,(R (R Z6400 u88 88) u122 122),Z1772,Z1772⟩,⟨(R u113 Z2635 113),Z7200,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3578⟩,⟨⟨(R u15 Z741 15),(R (R Z5325 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2002 u40 40),Z6771,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2874,Z7395,Z2874,Z2874⟩,Z3773⟩⟩,⟨⟨⟨Z152,(R (R Z4273 u22 22) u86 86),Z152,Z152⟩,⟨Z1171,(R (R Z5677 u102 102) u120 120),Z1171,Z1171⟩,⟨Z2329,(R Z6955 u88 88),Z2329,Z2329⟩,⟨(R Z3203 u30 30),Z7644,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4765 u120 120),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1468 u30 30),(R (R Z6083 u44 44) u108 108),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2515 49),(R Z7093 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,(R (R Z7835 u44 44) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z620 15),(R Z5056 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1818,Z6615,Z1818,Z1818⟩,⟨(R u84 Z2688 84),Z7228,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3645⟩,⟨⟨(R u15 Z763 15),(R (R Z5359 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),Z6816,(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨(R Z2961 u122 122),Z7465,(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z906 84),(R (R Z5390 u22 22) u86 86),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2141,(R (R Z6876 u44 44) u108 108),Z2141,Z2141⟩,⟨(R u127 Z3057 127),(R Z7529 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4304 u22 22) u86 86) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1286 u90 90),(R Z5803 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2361,Z6998,Z2361,Z2361⟩,⟨(R u127 Z3251 127),(R Z7686 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4874 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 (R u94 Z1645 94) 96),Z6148,(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨Z2541,Z7137,Z2541,Z2541⟩,Z3489⟩,⟨⟨Z693,(R Z5158 u102 102),Z693,Z693⟩,⟨Z1874,Z6714,Z1874,Z1874⟩,⟨Z2765,Z7268,Z2765,Z2765⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4028,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1005 84),(R (R Z5408 u22 22) u86 86),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z6896 u44 44) u108 108),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7563 u88 88) u122 122),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z275,Z4490,Z275,Z275⟩,⟨Z1363,Z5839,Z1363,Z1363⟩,⟨Z2387,(R (R (R Z7030 u44 44) u108 108) u122 122),Z2387,Z2387⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R (R Z7762 u44 44) u108 108) u122 122),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z503,(R (R (R Z4939 u22 22) u76 76) u86 86),Z503,Z503⟩,⟨Z1737,(R Z6292 u122 122),Z1737,Z1737⟩,⟨(R u113 Z2577 113),Z7168,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3542⟩,⟨⟨Z715,Z5182,Z715,Z715⟩,⟨Z1932,Z6745,Z1932,Z1932⟩,⟨(R u63 Z2814 63),Z7359,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4162,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1063,(R Z5618 u102 102),Z1063,Z1063⟩,⟨Z2295,(R (R Z6927 u44 44) u108 108),Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R (R Z7607 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4714,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,(R (R Z6011 u44 44) u108 108),Z1394,Z1394⟩,⟨Z2454,(R Z7052 u122 122),Z2454,Z2454⟩,⟨Z3352,Z7794,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5022 u76 76) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1787,(R (R Z6476 u44 44) u108 108),Z1787,Z1787⟩,⟨Z2653,(R (R (R Z7210 u44 44) u88 88) u108 108),Z2653,Z2653⟩,Z3593⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2009 104),Z6785,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2884 u40 40),(R (R Z7418 u44 44) u108 108),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3797⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4278 u22 22) u86 86) u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5759 u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2344,Z6961,Z2344,Z2344⟩,⟨(R u94 Z3219 94),Z7650,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4787 u22 22) u86 86),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u94 Z1479 94),Z6093,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2524 49),Z7098,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,(R (R Z7843 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5078 u22 22) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1834,(R (R Z6656 u44 44) u108 108),Z1834,Z1834⟩,⟨Z2700,Z7234,Z2700,Z2700⟩,Z3652⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R (R Z5373 u22 22) u86 86) u102 102),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2102,(R Z6828 u122 122),Z2102,Z2102⟩,⟨(R u26 Z2978 26),(R (R (R Z7482 u44 44) u108 108) u122 122),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29835 ok29835)
