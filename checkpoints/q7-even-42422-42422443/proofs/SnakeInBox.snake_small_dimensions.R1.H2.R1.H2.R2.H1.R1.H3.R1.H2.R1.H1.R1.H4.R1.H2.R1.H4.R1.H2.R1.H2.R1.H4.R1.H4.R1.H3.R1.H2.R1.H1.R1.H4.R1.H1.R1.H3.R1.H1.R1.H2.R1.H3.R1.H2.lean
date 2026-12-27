import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s37406 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 891794095449096212) (lf 57349)) (node (lf 221207) (lf 6346364587667236257808) (lf 1044942872938086468) (lf 221207)) (node (lf 499741) (lf 1117005965339246638) (lf 499741) (lf 499741)) (node (lf 16443547845) (lf 1004418178778546244) (lf 16443547845) (lf 16443547845))) (node (node (lf 92918464454791) (lf 3408225) (lf 8117477209723059650596) (lf 92918464454791)) (node (lf 1035927981061849222) (lf 6198808653873847435288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315628107) (lf 860285394489851912) (lf 7315628107) (lf 7315628107)) (node (lf 7584211051) (lf 6789068426640514777096) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140957193) (lf 878294296514854936) (lf 882798992701292586) (lf 1140957193)) (node (lf 59927477723173) (lf 774704900902060060) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135043605) (lf 891817739512496148) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 9002956938666584981512) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 107214866432046) (lf 990893079265935416) (lf 31337759285257)) (node (lf 1499191) (lf 1080956277062533160) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 909832139498405930) (lf 68725718556701) (lf 68725718556701)) (node (lf 140754468896988) (lf 945832893065330700) (lf 140754468896988) (lf 140754468896988)))) (node (node (node (lf 1597587) (lf 3244337) (lf 8560235087493820203028) (lf 1597587)) (node (lf 1826959) (lf 756683905322778640) (lf 9002956974950468698186) (lf 1826959)) (node (lf 680003) (lf 1135043453861691438) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 122608834936902) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3244397) (lf 1098968476817391652) (lf 2885787659)) (node (lf 57728185999397) (lf 9150341748868272947224) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 990896930509520904) (lf 1695823) (lf 1695823)) (node (lf 7584161873) (lf 738665112927502344) (lf 7584161873) (lf 7584161873))) (node (node (lf 5570453523) (lf 774708756574732316) (lf 1098976173398392882) (lf 5570453523)) (node (lf 7583686701) (lf 8855256896282189807644) (lf 7583686701) (lf 7583686701)) (node (lf 1843415) (lf 860285396368900132) (lf 1843415) (lf 1843415)) (node (lf 136905775554793) (lf 738667308729532428) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101715094446217) (lf 981891933365026870) (lf 945863679390810172) (lf 101715094446217)) (node (lf 1515577) (lf 1080958476085477420) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 909832140035276850) (lf 1843423) (lf 1843423)) (node (lf 2023647) (lf 7748371182666264117268) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 765702103854563364) (lf 13221568645)) (node (lf 10805780625) (lf 9297933711458680799248) (lf 134148204101712) (lf 10805780625)) (node (lf 1630405) (lf 981897974504915022) (lf 1630405) (lf 1630405)) (node (lf 132506789404841) (lf 134153237332048) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155085) (lf 3187075) (lf 91266713354278) (lf 1155085)) (node (lf 828755251310133384) (lf 6863008534118911098904) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436465169) (lf 860288693293219852) (lf 5436465169) (lf 5436465169)) (node (lf 16443662515) (lf 801715505831755784) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190542357) (lf 878304193193394216) (lf 97863783284786) (lf 46731190542357)) (node (lf 102816619585683) (lf 9298167905236374257692) (lf 102816619585683) (lf 102816619585683)) (node (lf 104575551798932480008470554) (lf 990896932388569124) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615707) (lf 801717704855011340) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 1116999922454822970) (lf 127550328799292) (lf 12550627475)) (node (lf 8120639513) (lf 8855364991469339918380) (lf 8120639513) (lf 8120639513)) (node (lf 843843) (lf 909832140437930040) (lf 843843) (lf 843843)) (node (lf 1056865) (lf 6789203541226405904404) (lf 1056865) (lf 1056865)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 882795691481989156) (lf 13355786375)) (node (lf 774711505958748292) (lf 8043708236831480463376) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 58829174300683) (lf 1117024657037197396) (lf 58829174300683) (lf 58829174300683)) (node (lf 7315742795) (lf 1099005867393450088) (lf 7315742795) (lf 7315742795))) (node (node (lf 774704907479523466) (lf 734172510832263184) (lf 801734196187250730) (lf 774704907479523466)) (node (lf 1053944578863022218) (lf 8855401009271242670104) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605092909203) (lf 122604942622732) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028083) (lf 1098953083654209544) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838675991) (lf 94568939421740) (lf 1098979471933276216) (lf 5838675991)) (node (lf 3422855189) (lf 963862685005758504) (lf 3422855189) (lf 3422855189)) (node (lf 68725987057755) (lf 1004413778718703654) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 76973062193164) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86322065875085) (lf 981902379597906006) (lf 8117477227315245695044) (lf 86322065875085)) (node (lf 11585104750433446215706) (lf 9150666019036560490540) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1990819) (lf 122608834625596) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 882786895388966932) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 909808493958610964) (lf 1138821)) (node (lf 1319063) (lf 8264825971336519286800) (lf 1044943972181082182) (lf 1319063)) (node (lf 8389107741) (lf 131948912214062) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 107764958199876) (lf 1892455) (lf 1892455))) (node (node (lf 11342520455) (lf 3514795) (lf 945846087204864036) (lf 11342520455)) (node (lf 22542605918217) (lf 8043483061248158040088) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315529797) (lf 105012487749640) (lf 7315529797) (lf 7315529797)) (node (lf 7449731119) (lf 7748299118475156291592) (lf 7449731119) (lf 7449731119))) (node (node (lf 82209907356971112272592904) (lf 878301993096364056) (lf 1044928579286925354) (lf 82209907356971112272592904)) (node (lf 95119165653132) (lf 7895981168451274506268) (lf 95119165653132) (lf 95119165653132)) (node (lf 1761367) (lf 105013293219860) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1044909887589253128) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428896601853558792) (lf 13086916654) (lf 8560235107285029503032) (lf 10330428896601853558792)) (node (lf 11437512781245968597014) (lf 8855446054063609479208) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 139103053766813) (lf 105014769844266) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 1098955282677628940) (lf 974959) (lf 974959)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 1044916484659019796) (lf 1409359877)) (node (lf 2214830097) (lf 8264898028930557345808) (lf 1044946171472969802) (lf 2214830097)) (node (lf 1728707) (lf 8855401025763917086774) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 1004418179181199434) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033385995) (lf 3482023) (lf 801732000385220646) (lf 5033385995)) (node (lf 7046766601) (lf 6862963498122637312024) (lf 7046766601) (lf 7046766601)) (node (lf 100949364644900102929465358) (lf 122604674187272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175186152) (lf 747672308961034248) (lf 16175186152) (lf 16175186152))) (node (node (lf 14161191059) (lf 837759151358033948) (lf 9002893911361545863218) (lf 14161191059)) (node (lf 7583686673) (lf 8855274910680699322396) (lf 7583686673) (lf 7583686673)) (node (lf 1761433) (lf 105014366797860) (lf 1761433) (lf 1761433)) (node (lf 16712130745) (lf 738667311950757900) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416458905) (lf 1135014320695902262) (lf 1098986069003108412) (lf 12416458905)) (node (lf 8120639543) (lf 7896026213243641315372) (lf 8120639543) (lf 8120639543)) (node (lf 1843297) (lf 1004423675128807474) (lf 1843297) (lf 1843297)) (node (lf 1827007) (lf 9002749779680795328532) (lf 1827007) (lf 1827007)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 7453286336677250744356) (lf 11074183301)) (node (lf 319523) (lf 963849490866225168) (lf 9003056058540317540434) (lf 319523)) (node (lf 1630345) (lf 8855446074954330406990) (lf 1630345) (lf 1630345)) (node (lf 136905372803301) (lf 122609640243282) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3020136461) (lf 3416479) (lf 8560172046994641551398) (lf 3020136461)) (node (lf 1044936279962468488) (lf 9150404799263056248856) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7584096337) (lf 882810539720867852) (lf 7584096337) (lf 7584096337)) (node (lf 16846315699) (lf 828737102253850632) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980732527781374738436) (lf 963877533915988008) (lf 9003001997752602951730) (lf 83418980732527781374738436)) (node (lf 837769598262853778) (lf 6715389554328785485864) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733439131) (lf 122606553235492) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 828739301277106188) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 963883583041880142) (lf 1098993765584617532) (lf 14698373275)) (node (lf 136901614297241) (lf 1008900880974118956) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925349) (lf 945860937456959544) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 7748434233061047418900) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 1044925280483246116) (lf 13355901063)) (node (lf 1026915284114751620) (lf 1008885487811330064) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053962173398212802) (lf 9298167939321234718810) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943787) (lf 5460866824533992112136) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 107212047761424) (lf 7231952432688632627242) (lf 3154255887)) (node (lf 3020251149) (lf 8855446045267516456984) (lf 3020251149) (lf 3020251149)) (node (lf 1089988771729391762) (lf 1004392886789505044) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 138555110105330) (lf 8117450172732132589576) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 12282175639) (lf 981879287706239020) (lf 7748515317645549535288) (lf 12282175639)) (node (lf 4094107669) (lf 1134999473395974184) (lf 4094107669) (lf 4094107669)) (node (lf 51133398294557) (lf 1004423674323501094) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 8117450174931155845132) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506840682645) (lf 1135024766928781398) (lf 945863679390908484) (lf 121506840682645)) (node (lf 1126004372998078634) (lf 100061195714606) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852597349) (lf 120959097602108) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 990873288056471572) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 909808495837659156) (lf 1138823)) (node (lf 1269911) (lf 6346382602065745772560) (lf 1098987168515063878) (lf 1269911)) (node (lf 499769) (lf 1080983764853276718) (lf 499769) (lf 499769)) (node (lf 7047274535) (lf 909835989198389318) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001325701) (lf 3260771) (lf 1098968476817162276) (lf 92919001325701)) (node (lf 7046766631) (lf 9297861658262689251352) (lf 7046766631) (lf 7046766631)) (node (lf 7315529741) (lf 891817738707189768) (lf 7315529741) (lf 7315529741)) (node (lf 16040943823) (lf 6125057697579801018376) (lf 16040943823) (lf 16040943823))) (node (node (lf 720655664502898824) (lf 963859940656201752) (lf 828760193340211250) (lf 720655664502898824)) (node (lf 95119165653132) (lf 837755296490569756) (lf 95119165653132) (lf 95119165653132)) (node (lf 12617996332616565440534) (lf 1004423673115541524) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 70926621122665) (lf 666609714691473420) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 101715094462613) (lf 131952334995502) (lf 990893080339775544) (lf 101715094462613)) (node (lf 135802102669479) (lf 9298239969427482083368) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232520860) (lf 860288695843356722) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105583) (lf 1044912086612508684) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 747687702123823140) (lf 2483134469)) (node (lf 270361) (lf 774698303832293392) (lf 1044950569250865232) (lf 270361)) (node (lf 1630279) (lf 9298239977124063477814) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 111063493083210) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476770955) (lf 3252619) (lf 828753596270444582) (lf 11476770955)) (node (lf 128104447402149) (lf 8264916047727113371672) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405532717199) (lf 1004384090159480844) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 8117315064743311228936) (lf 1990771) (lf 1990771))) (node (node (lf 14161240211) (lf 963877533110681628) (lf 9002902918560800620594) (lf 14161240211)) (node (lf 7583670289) (lf 981870486714220572) (lf 7583670289) (lf 7583670289)) (node (lf 16711950489) (lf 891817740586237988) (lf 16711950489) (lf 16711950489)) (node (lf 16712114409) (lf 747674509326467084) (lf 16712114409) (lf 16712114409))) (node (node (lf 3959660571) (lf 107214866645050) (lf 108858899480636) (lf 3959660571)) (node (lf 66524279136281) (lf 9150404810258172526636) (lf 66524279136281) (lf 66524279136281)) (node (lf 106390194929471084095471648) (lf 1098983324385181746) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067569) (lf 7748380189865518874644) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 9002812838871671652388) (lf 1006706695)) (node (lf 1368227) (lf 1116971880478523408) (lf 1099005860212736104) (lf 1368227)) (node (lf 15637979273) (lf 1080981565829988436) (lf 15637979273) (lf 15637979273)) (node (lf 136904835899561) (lf 1044957723861254236) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 95118293049483) (lf 3359103) (lf 909818391442309158) (lf 95118293049483)) (node (lf 90068884478223274941366282) (lf 8043708241229526974488) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 909832137485139980) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 8560117987306438590472) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 702645114753925252) (lf 1135014319756378152) (lf 882806686598266936) (lf 702645114753925252)) (node (lf 8929061901273685835922) (lf 7895981175048344272936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 860285396503117862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 8560117989505461846028) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537050976269) (lf 1117005970372755534) (lf 1099005860212703292) (lf 33537050976269)) (node (lf 136351858475160) (lf 8265105209906579554348) (lf 136351858475160) (lf 136351858475160)) (node (lf 1925351) (lf 1044940129259290680) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 828743699323617300) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541666164743) (lf 3359067) (lf 882795692287361060) (lf 22541666164743)) (node (lf 88859811120682653817520134) (lf 8855401004873196158992) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058124478159274122) (lf 9298276037806919712880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1126030764498567338) (lf 630578718649188360) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5301985295) (lf 107212048072720) (lf 882798990016872490) (lf 5301985295)) (node (lf 59927477723179) (lf 6346436651858344083484) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045651) (lf 860285395295158292) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 909801896888844296) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 1080958479508570156) (lf 9002893914660080746552) (lf 12282159239)) (node (lf 7852204053) (lf 837761895305265192) (lf 7852204053) (lf 7852204053)) (node (lf 6510321749) (lf 1098983323579875366) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792886373586534460) (lf 891789697402585100) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117288054694580748428) (lf 1135026965952036954) (lf 1098986069003206724) (lf 8117288054694580748428)) (node (lf 499771) (lf 1135007169977434158) (lf 499771) (lf 499771)) (node (lf 7315693637) (lf 14966161468) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 7305793440084505690132) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204363) (lf 3309863) (lf 1044916484390387732) (lf 1204363)) (node (lf 1237135) (lf 8855139796094808195088) (lf 111057922818122) (lf 1237135)) (node (lf 1597507) (lf 1117015860944044078) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 1004418178912763974) (lf 16577798375) (lf 16577798375))) (node (node (lf 11342585993) (lf 3211625) (lf 990882085223497764) (lf 11342585993)) (node (lf 3825541157) (lf 7600815246673852039192) (lf 3825541157) (lf 3825541157)) (node (lf 7315628045) (lf 105012487913480) (lf 7315628045) (lf 7315628045)) (node (lf 70926084186217) (lf 7231862342004387381256) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 87970662154376) (lf 1080971123154092056) (lf 945853783786094642) (lf 87970662154376)) (node (lf 3154436111) (lf 1008892084880785436) (lf 3154436111) (lf 3154436111)) (node (lf 14430134423) (lf 1098983322371915796) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259515448) (lf 8117234002149041668108) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416393367) (lf 138551552344110) (lf 1098979471933669432) (lf 12416393367)) (node (lf 9076653869361651925158) (lf 94563637510188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 882810542271004722) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 6789140490831622602772) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 747687705345048612) (lf 4630814725)) (node (lf 794657) (lf 774698306382430224) (lf 120953527566416) (lf 794657)) (node (lf 15503843527) (lf 9298167921729048674362) (lf 15503843527) (lf 15503843527)) (node (lf 13282196226605860044840) (lf 120959097602128) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11476885643) (lf 3449251) (lf 882796790993616934) (lf 11476885643)) (node (lf 101716168319113) (lf 83568521232408) (lf 101716168319113) (lf 101716168319113)) (node (lf 1071978770998018190) (lf 860280996711710732) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 765686707470549000) (lf 7718199347) (lf 7718199347))) (node (node (lf 1677893651) (lf 1135014318951071772) (lf 9002920932959310135346) (lf 1677893651)) (node (lf 11216124825265393434640) (lf 8265123215508996046876) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 51133398278219) (lf 105014366961700) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018041) (lf 765688906493804556) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537361555) (lf 1008908582051905594) (lf 111057922768956) (lf 10537361555)) (node (lf 3825541145) (lf 8264979109117012951084) (lf 3825541145) (lf 3825541145)) (node (lf 1153045214564941984) (lf 882810542673657912) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034785) (lf 7231889370199221420052) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 8117396144929766834212) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 9150404794865009737744) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107553867) (lf 1135026961187029076) (lf 6107553867) (lf 6107553867)) (node (lf 16175145129) (lf 1099000919389798492) (lf 16175145129) (lf 16175145129))) (node (node (lf 95118293049477) (lf 3506559) (lf 8560280133385698639910) (lf 95118293049477)) (node (lf 837764100167843978) (lf 1008889885857841176) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 102158438002440724053245970) (lf 1004423672578670604) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389599349) (lf 909801896486076424) (lf 8389599349) (lf 8389599349))) (node (node (lf 85772108734596) (lf 878301994438541356) (lf 945857082320977976) (lf 85772108734596)) (node (lf 7852204083) (lf 9297933724652820332584) (lf 7852204083) (lf 7852204083)) (node (lf 9224371956382669815962) (lf 122606687060006) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 909804095509331980) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 123158389325908) (lf 891820485607211076) (lf 85837127663781805736280084)) (node (lf 1531963) (lf 9298140892434703007788) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 1099000916973879352) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 7748461254658811691028) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740061028098481635332) (lf 3490139) (lf 882795694166409252) (lf 9740061028098481635332)) (node (lf 819747502366670982) (lf 9298167898639304491024) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5436432397) (lf 860277697908342792) (lf 5436432397) (lf 5436432397)) (node (lf 7584194605) (lf 9002641686692668473352) (lf 7584194605) (lf 7584194605))) (node (node (lf 13892706443) (lf 1080953530431176720) (lf 1044928579018129450) (lf 13892706443)) (node (lf 7315234853) (lf 8043537106642709839900) (lf 7315234853) (lf 7315234853)) (node (lf 64327135158293) (lf 105013293056020) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 990866690986868744) (lf 16712130803) (lf 16712130803))) (node (node (lf 1253401) (lf 1135001675037114412) (lf 8117477220718175928376) (lf 1253401)) (node (lf 7852040213) (lf 8855364989270316662824) (lf 7852040213) (lf 7852040213)) (node (lf 6510321693) (lf 105014769451050) (lf 6510321693) (lf 6510321693)) (node (lf 140754468946164) (lf 8117477196528920117260) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 990879889489035404) (lf 1117024662070427760) (lf 9002956971651933814852) (lf 990879889489035404)) (node (lf 4094124061) (lf 1080966172666970158) (lf 4094124061) (lf 4094124061)) (node (lf 6778560549) (lf 1004411581708681284) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 8117450179329202356244) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90119) (lf 3408159) (lf 7748524305053594992660) (lf 90119)) (node (lf 188431) (lf 684626311284719632) (lf 9003056050843736145988) (lf 188431)) (node (lf 1024061) (lf 117653516222510) (lf 1024061) (lf 1024061)) (node (lf 16443547813) (lf 1004423676336767044) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731907719) (lf 3440993) (lf 8560199067492894195748) (lf 9731907719)) (node (lf 1384489) (lf 6346382606463792283672) (lf 1384489) (lf 1384489)) (node (lf 6241738765) (lf 1004400582565707784) (lf 6241738765) (lf 6241738765)) (node (lf 7584211047) (lf 666607515668217864) (lf 7584211047) (lf 7584211047))) (node (node (lf 44531361882121) (lf 774708756306296856) (lf 9002893906963499352106) (lf 44531361882121)) (node (lf 59926403915789) (lf 6715389547731715719196) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509879364) (lf 1004411578487455764) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880247) (lf 8560280116893024223240) (lf 16577880247) (lf 16577880247))) (node (node (lf 84626873552489231146975240) (lf 113262784528430) (lf 1044936275599687736) (lf 84626873552489231146975240)) (node (lf 31339772796967) (lf 1134999473396285480) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369885) (lf 990896932791222314) (lf 8389369885) (lf 8389369885)) (node (lf 1056891) (lf 990868890010124300) (lf 1056891) (lf 1056891)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 9002956945263654748180) (lf 7158066364012550996100)) (node (lf 8191210140627507527822) (lf 6715371526736136437776) (lf 8560280153176907939914) (lf 8191210140627507527822)) (node (lf 1614019) (lf 9150422830154240180278) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 1098987173548294214) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033271307) (lf 3260781) (lf 765703200144965670) (lf 5033271307)) (node (lf 57727112224777) (lf 9297915701458217795608) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523139655) (lf 1004423672310235144) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991999184976) (lf 9002749773083725561864) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10134659219) (lf 878296495806578716) (lf 882803388868755506) (lf 10134659219)) (node (lf 385065) (lf 9150404801462079504412) (lf 385065) (lf 385065)) (node (lf 16711950551) (lf 1004400584444756004) (lf 16711950551) (lf 16711950551)) (node (lf 16712130805) (lf 7231862344203410636812) (lf 16712130805) (lf 16712130805))) (node (node (lf 10268876937) (lf 1008913531129298998) (lf 990899676335603772) (lf 10268876937)) (node (lf 466999) (lf 1116987273641312300) (lf 466999) (lf 466999)) (node (lf 1827035) (lf 945860937054306354) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 8117306064141126238228) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 6789203550022498926628) (lf 10000375941)) (node (lf 15100813465) (lf 819734300642885648) (lf 990907373990936658) (lf 15100813465)) (node (lf 15637995717) (lf 1008919572671791182) (lf 15637995717) (lf 15637995717)) (node (lf 16712016103) (lf 1004423677276291154) (lf 16712016103) (lf 16712016103))) (node (node (lf 1140957195) (lf 3219847) (lf 1098969576328626214) (lf 1140957195)) (node (lf 1044936279962468516) (lf 819738700702728216) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62128917192783) (lf 1004403881369075724) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 8560090965708674318344) (lf 16577880275) (lf 16577880275))) (node (node (lf 46730922074117) (lf 927848736896958504) (lf 1098976173398556722) (lf 46730922074117)) (node (lf 133603213631667) (lf 9150666010240467468316) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961242) (lf 1004423674189283364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 8560090967907697573900) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 1135014320964337722) (lf 7248412732) (lf 14698111123)) (node (lf 66524279021593) (lf 9150512896649229615148) (lf 66524279021593) (lf 66524279021593)) (node (lf 843811) (lf 1004413779926663224) (lf 843811) (lf 843811)) (node (lf 17249050873) (lf 801722101559345172) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 909817289648865316) (lf 11208351879)) (node (lf 1026915284316102818) (lf 8265069165716397735952) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 58829979607051) (lf 1135039055815114836) (lf 58829979607051) (lf 58829979607051)) (node (lf 7315742763) (lf 134153237332076) (lf 7315742763) (lf 7315742763))) (node (node (lf 774704907278172292) (lf 878287698908119056) (lf 801734199408476202) (lf 774704907278172292)) (node (lf 1417261) (lf 8265123213309972791320) (lf 1417261) (lf 1417261)) (node (lf 133605361344659) (lf 1098983321835044876) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028069) (lf 7453367386077380771848) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838921751) (lf 107213927120940) (lf 7305793459875714990136) (lf 5838921751)) (node (lf 7852154917) (lf 1008898681950552104) (lf 7852154917) (lf 7852154917)) (node (lf 53332555816989) (lf 105014501179430) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366077) (lf 7453367388276404027404) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572230805) (lf 1008923977362178134) (lf 8560199085085080240196) (lf 121506572230805)) (node (lf 102816351084699) (lf 9298239971626505338924) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 122609103093820) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 891794094777925652) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 7748542319452104507412) (lf 1204357)) (node (lf 1319055) (lf 8855121781696298680336) (lf 108858899562566) (lf 1319055)) (node (lf 8389107741) (lf 136347495596078) (lf 8389107741) (lf 8389107741)) (node (lf 7449944167) (lf 122608700719172) (lf 7449944167) (lf 7449944167))) (node (node (lf 84122371432581) (lf 3539297) (lf 990882084149657636) (lf 84122371432581)) (node (lf 57727112241189) (lf 8264843990133075312664) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436383245) (lf 122604673794056) (lf 5436383245) (lf 5436383245)) (node (lf 16175194347) (lf 8559955857719852957704) (lf 16175194347) (lf 16175194347))) (node (node (lf 79724190736521) (lf 878304192119652376) (lf 1098971775352274986) (lf 79724190736521)) (node (lf 11611226276) (lf 8264916049926136627228) (lf 11611226276) (lf 11611226276)) (node (lf 65426781003847) (lf 122605479264276) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 9003056017858387312648) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330428900450345598984) (lf 117660831105070) (lf 945857084065988664) (lf 10330428900450345598984)) (node (lf 101717107957927) (lf 9150593959243499175976) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218653) (lf 122606955888682) (lf 139103322218653) (lf 139103322218653)) (node (lf 14093889000144529899614) (lf 8117513225325939146764) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 9003056024455457079316) (lf 2483101701)) (node (lf 270365) (lf 8855193839290336739344) (lf 9003056054142271029322) (lf 270365)) (node (lf 1613893) (lf 8855446061760190873654) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1004423676739420234) (lf 1908841) (lf 1908841))) (node (node (lf 5033517067) (lf 3178869) (lf 9002812839971183280166) (lf 5033517067)) (node (lf 57728185999369) (lf 7600833261072361553944) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 1098983321566609416) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17181843694) (lf 7231871349203642138632) (lf 17181843694) (lf 17181843694))) (node (node (lf 12013723795) (lf 878304192388087836) (lf 7453376416366379712562) (lf 12013723795)) (node (lf 368681) (lf 9297996768450533867548) (lf 368681) (lf 368681)) (node (lf 16711868569) (lf 122606552842276) (lf 16711868569) (lf 16711868569)) (node (lf 141303956283625) (lf 9002749775282748817420) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12416393353) (lf 927843788759089210) (lf 909835981346619452) (lf 12416393353)) (node (lf 3825655849) (lf 8043600165833586163756) (lf 3825655849) (lf 3825655849)) (node (lf 12987084341976450695248) (lf 1044940128856637490) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 9445859000902036996286) (lf 747678906030800916) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 801730898994544676) (lf 13221666949)) (node (lf 352291) (lf 981863889644142608) (lf 1098993765584830546) (lf 352291)) (node (lf 15637995657) (lf 9150593980134220103758) (lf 15637995657) (lf 15637995657)) (node (lf 16175145189) (lf 1098993770618060882) (lf 16175145189) (lf 16175145189))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 882796793678037030) (lf 80999653353768227677749252)) (node (lf 1044936279962452104) (lf 9150422813661565763608) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6510223377) (lf 1004410478438940684) (lf 6510223377) (lf 6510223377)) (node (lf 16309182643) (lf 7231952413996934955016) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657363) (lf 981891932425502760) (lf 1044932977333436466) (lf 86321931657363)) (node (lf 1089973376620322978) (lf 6862963506918730334248) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139083) (lf 1098983323445657636) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 7231952416195958210572) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 981897981551394894) (lf 120953527566396) (lf 8043618171440365453450)) (node (lf 136901614182553) (lf 1080958476085788716) (lf 136901614182553) (lf 136901614182553)) (node (lf 1990885) (lf 1004418177973239864) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 8560090972305744085012) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 90167201726500) (lf 13356032135)) (node (lf 1368103) (lf 1080943082922999824) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 9298239996915272777818) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250187) (lf 6051162634893771505672) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301739535) (lf 878301992559493136) (lf 7453313361573549899818) (lf 5301739535)) (node (lf 7315234859) (lf 9150593950447406153752) (lf 7315234859) (lf 7315234859)) (node (lf 1089990970752647314) (lf 860278798225293332) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136355885498596) (lf 8560172030501967134728) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14429659287) (lf 1008900885470511148) (lf 8117450199120411656248) (lf 14429659287)) (node (lf 7852236857) (lf 819747496795750440) (lf 7852236857) (lf 7852236857)) (node (lf 8389369947) (lf 1044957720237375526) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419772) (lf 8560172032700990390284) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506840682637) (lf 1008926176385433690) (lf 990899676335702084) (lf 121506840682637)) (node (lf 1126004372998078618) (lf 1008906378532012078) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258181) (lf 122610311200828) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 1044916484390223892) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 9002920916466635718676) (lf 1204359)) (node (lf 1269903) (lf 702640709794234384) (lf 945866977925791818) (lf 1269903)) (node (lf 499745) (lf 1117012562409111598) (lf 499745) (lf 499745)) (node (lf 7449927751) (lf 1004413780866187334) (lf 7449927751) (lf 7449927751))) (node (node (lf 11342520453) (lf 3309923) (lf 8117513238520078680100) (lf 11342520453)) (node (lf 31338833174537) (lf 6346436649659320827928) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315628101) (lf 1004411577682149384) (lf 7315628101) (lf 7315628101)) (node (lf 16040911055) (lf 6567779555349635563528) (lf 16040911055) (lf 16040911055))) (node (node (lf 79724123619464) (lf 963877532842246168) (lf 9002839868166017318962) (lf 79724123619464)) (node (lf 11611177100) (lf 927827290380156956) (lf 11611177100) (lf 11611177100)) (node (lf 12618104422856248672278) (lf 1044940126843371540) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306077753) (lf 7231790286609372577804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893333) (lf 131954482479150) (lf 9003002001051137835064) (lf 10268893333)) (node (lf 100617327796375) (lf 819749693805674540) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553297944732) (lf 1004403883919212594) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105567) (lf 9003056020057410568204) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 7231871364596804927524) (lf 4630618117)) (node (lf 6509830169) (lf 6715389541134645952528) (lf 115455969345616) (lf 6509830169)) (node (lf 12027736546106338197510) (lf 9298276005921082507318) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108807751488355205487820840) (lf 122609103372362) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624254603) (lf 3375481) (lf 8560118003799113007142) (lf 13624254603)) (node (lf 101716168335497) (lf 8855211858086892765208) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071978770998051014) (lf 860277698176778252) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679251) (lf 8560036922513145774088) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 1008913529384468508) (lf 909824986633027634) (lf 14161436819)) (node (lf 335889) (lf 1008892084881096732) (lf 335889) (lf 335889)) (node (lf 2039961) (lf 1004411579561197604) (lf 2039961) (lf 2039961)) (node (lf 136905641238713) (lf 8560036924712169029644) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107144219) (lf 963877535123947578) (lf 111056043720764) (lf 6107144219)) (node (lf 466985) (lf 7600896322462261133356) (lf 466985) (lf 466985)) (node (lf 12987084341976450596896) (lf 1099000916571226162) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067553) (lf 747678909252026388) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 828752495416639524) (lf 1543577607)) (node (lf 1400995) (lf 1134986279256440848) (lf 1400995) (lf 1400995)) (node (lf 1908873) (lf 1117010363385823316) (lf 1908873) (lf 1908873)) (node (lf 15638241449) (lf 120959097733212) (lf 15638241449) (lf 15638241449))) (node (node (lf 86321394720901) (lf 3383707) (lf 1044926379995037734) (lf 86321394720901)) (node (lf 90068884532266470469812234) (lf 8265069170114444247064) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618231379) (lf 1004413776973873164) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389566579) (lf 828737105475076104) (lf 8389566579) (lf 8389566579))) (node (node (lf 85772108734610) (lf 94568939110444) (lf 891813885987225656) (lf 85772108734610)) (node (lf 4094107699) (lf 8264916056523206393896) (lf 4094107699) (lf 4094107699)) (node (lf 8191345281055680184474) (lf 1004400584578973734) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 828739304498331660) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237020685) (lf 1135020368882270286) (lf 134148204101692) (lf 51129237020685)) (node (lf 1116994424628641944) (lf 8855401020266358947884) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1990887) (lf 105015709368376) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 7231952420594004721684) (lf 3187075) (lf 3187075)))) (node (node (node (lf 22541666230281) (lf 3391835) (lf 7748515306650433257508) (lf 22541666230281)) (node (lf 100616656707719) (lf 8855419019271705673744) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436432453) (lf 1004379691844468744) (lf 5436432453) (lf 5436432453)) (node (lf 7584194667) (lf 630578719991365640) (lf 7584194667) (lf 7584194667))) (node (node (lf 9731956875) (lf 963877532305375248) (lf 891806189405831210) (lf 9731956875)) (node (lf 59926403964941) (lf 756690502392545308) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995624981) (lf 1004400583371014164) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 909801898767892488) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 1080958476085649452) (lf 891813886658396216) (lf 14429642887)) (node (lf 4093943829) (lf 9297996775047603634216) (lf 4093943829) (lf 4093943829)) (node (lf 68725987057749) (lf 1099000915765919782) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245789) (lf 9002902897670079692812) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 990879889489084564) (lf 1080987068958376032) (lf 8117513256112264724548) (lf 990879889489084564)) (node (lf 4094124077) (lf 102260219002926) (lf 4094124077) (lf 4094124077)) (node (lf 7315693605) (lf 134153237332028) (lf 7315693605) (lf 7315693605)) (node (lf 3408153) (lf 7453367392674450538516) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335435) (lf 3326247) (lf 81371108868116) (lf 1335435)) (node (lf 1564823) (lf 9150287701274697891856) (lf 1098989367538090058) (lf 1564823)) (node (lf 565315) (lf 1135030259721961518) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 1004423676470984774) (lf 15638257863) (lf 15638257863))) (node (node (lf 11342651529) (lf 3309929) (lf 9003001990056021557284) (lf 11342651529)) (node (lf 2751766537) (lf 756688305919426584) (lf 2751766537) (lf 2751766537)) (node (lf 12249052440094292082700) (lf 122604673957896) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 62129722695761) (lf 738665111048454152) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1204243) (lf 1116999920173121560) (lf 990889780730888242) (lf 1204243)) (node (lf 11142328842320922066958) (lf 1080949679992455196) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16577650887) (lf 1099000914557960212) (lf 16577650887) (lf 16577650887)) (node (lf 13872496543863466164280) (lf 666609717912698892) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88520954912905) (lf 927848737836482614) (lf 891820483057057852) (lf 88520954912905)) (node (lf 9076653869361651925142) (lf 963864884029014060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 1004410480989077554) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 738671706776043540) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 9002758795676143108132) (lf 9463472261)) (node (lf 10805813401) (lf 8264916043329066860560) (lf 1098999263142838352) (lf 10805813401)) (node (lf 13893165191) (lf 9298239979323086733370) (lf 13893165191) (lf 13893165191)) (node (lf 13282196226605860028456) (lf 122610311200848) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13624369291) (lf 3473785) (lf 909818389160493094) (lf 13624369291)) (node (lf 128105521160357) (lf 1008889885857529880) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092016033906830) (lf 1004396184787566604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 765686708812726280) (lf 16577896691) (lf 16577896691))) (node (node (lf 46730922074131) (lf 774711505823563816) (lf 945853783786258482) (lf 46730922074131)) (node (lf 1466419) (lf 8855419025868775440412) (lf 1466419) (lf 1466419)) (node (lf 67626072694859) (lf 122606553006116) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712016057) (lf 7231889365801174908940) (lf 16712016057) (lf 16712016057))) (node (node (lf 10537361547) (lf 1008913531397734458) (lf 1098989367538040892) (lf 10537361547)) (node (lf 8120639513) (lf 8855274919476792344620) (lf 8120639513) (lf 8120639513)) (node (lf 843877) (lf 1004410481391730744) (lf 843877) (lf 843877)) (node (lf 1056889) (lf 7453250299084138692628) (lf 1056889) (lf 1056889)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 8560118002699601379364) (lf 9597689991)) (node (lf 95119098552453) (lf 8855274904083629555728) (lf 95119098552453) (lf 95119098552453)) (node (lf 7181295691) (lf 1080987063388209236) (lf 7181295691) (lf 7181295691)) (node (lf 16712016041) (lf 127556167499880) (lf 16712016041) (lf 16712016041))) (node (node (lf 6346382602072256233604) (lf 3539327) (lf 1044926380263669798) (lf 6346382602072256233604)) (node (lf 1053944578930204834) (lf 1080947480969510936) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 102158438020455122562727954) (lf 1044940126306500620) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121131093) (lf 74772159889416) (lf 8121131093) (lf 8121131093))) (node (node (lf 1237015) (lf 837764099630121004) (lf 990893079265771576) (lf 1237015)) (node (lf 4094058533) (lf 837761893560336424) (lf 4094058533) (lf 4094058533)) (node (lf 1810525) (lf 882810541465698342) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 76971183144972) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280076) (lf 131954482479188) (lf 9002902928456405270596) (lf 85837127663781805736280076)) (node (lf 33539064487979) (lf 8855446056262632734764) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 107764957872188) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 8560117993903508357140) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740061028098951421958) (lf 3539291) (lf 9002893903664964468772) (lf 9740061028098951421958)) (node (lf 1035927981128999074) (lf 9150666003643397701648) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 6241738821) (lf 1004392885984198664) (lf 6241738821) (lf 6241738821)) (node (lf 8389500973) (lf 6051198663690790535176) (lf 8389500973) (lf 8389500973))) (node (node (lf 13892706439) (lf 1080971122617221136) (lf 93465736609834) (lf 13892706439)) (node (lf 4094009357) (lf 8264898035527627112476) (lf 4094009357) (lf 4094009357)) (node (lf 64327672045637) (lf 122605479100436) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 1044909887320621064) (lf 16712130791) (lf 16712130791))) (node (node (lf 13745439023113) (lf 1135014320024813612) (lf 909828287046959160) (lf 13745439023113)) (node (lf 11363716799950966112292) (lf 963862685006069800) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 68725987057693) (lf 122606955495466) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975708) (lf 8560199054298754662412) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270363) (lf 1135039060579942512) (lf 8560280149878373056580) (lf 270363)) (node (lf 8389107771) (lf 1135009369000722478) (lf 8389107771) (lf 8389107771)) (node (lf 16443580645) (lf 909834889686761540) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 8560172037099036901396) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 891794097328144404) (lf 77978150488493595035746308)) (node (lf 10551960966120767406094) (lf 7600743184681767469072) (lf 1098986069003436100) (lf 10551960966120767406094)) (node (lf 4094009373) (lf 119852807913518) (lf 4094009373) (lf 4094009373)) (node (lf 15369543845) (lf 1044942878508122180) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001325703) (lf 3473761) (lf 909817291930681380) (lf 92919001325703)) (node (lf 2751782949) (lf 702645107840745496) (lf 2751782949) (lf 2751782949)) (node (lf 7315480589) (lf 860288693024784392) (lf 7315480589) (lf 7315480589)) (node (lf 7584211023) (lf 7231790284410349322248) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957261) (lf 878296495538143256) (lf 93465736773674) (lf 5435957261)) (node (lf 59927477723149) (lf 6862963500321660567580) (lf 59927477723149) (lf 59927477723149)) (node (lf 12544308438262509879316) (lf 909832138022010900) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781975) (lf 990866692060708872) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330320810210796666888) (lf 5637521443) (lf 101162318168120) (lf 10330320810210796666888)) (node (lf 30239992635415) (lf 8265123222106065813544) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103322218715) (lf 1004423674591936554) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056887) (lf 1044912086343876620) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1089541) (lf 3424565) (lf 990873289130475540) (lf 1089541)) (node (lf 1318945) (lf 7600815242275805528080) (lf 990902975944425546) (lf 1318945)) (node (lf 1630403) (lf 1116992771199762486) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 1099000917913403462) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 3285391) (lf 765703203366191142) (lf 2885804043)) (node (lf 3825541129) (lf 774702701878804504) (lf 3825541129) (lf 3825541129)) (node (lf 61028197556295) (lf 1044940126038065160) (lf 61028197556295) (lf 61028197556295)) (node (lf 140753663541480) (lf 6272640657369000624136) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10403094675) (lf 107212853067804) (lf 8117450195821876772914) (lf 10403094675)) (node (lf 385041) (lf 837755298235498524) (lf 385041) (lf 385041)) (node (lf 15101255833) (lf 860288694903832612) (lf 15101255833) (lf 15101255833)) (node (lf 136905775554745) (lf 7453223273088327909388) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416393365) (lf 1080971125167358006) (lf 1044942872669356092) (lf 12416393365)) (node (lf 3825655849) (lf 1135001672419229740) (lf 3825655849) (lf 3825655849)) (node (lf 1827031) (lf 1004418177570586674) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 8560027921910960783380) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 801730897652367396) (lf 11074117765)) (node (lf 15100813457) (lf 837748699420803088) (lf 9003002015344788996178) (lf 15100813457)) (node (lf 13356277897) (lf 1080977167783460942) (lf 13356277897) (lf 13356277897)) (node (lf 136904835915945) (lf 1044950575089516626) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1946296333) (lf 3375485) (lf 882796791798988838) (lf 1946296333)) (node (lf 1044928033423917192) (lf 8264961083723387158552) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750412305) (lf 105012756185100) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 801715507710803976) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704458261) (lf 92364614205475) (lf 9002956961756329164850) (lf 5704458261)) (node (lf 133602945163411) (lf 9298239962830412316700) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357895706) (lf 1044940127917113380) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255266907) (lf 801717706734059532) (lf 8255266907) (lf 8255266907))) (node (node (lf 12550627467) (lf 113255335444515) (lf 134148203872316) (lf 12550627467)) (node (lf 101717107875993) (lf 9298086849239174463532) (lf 101717107875993) (lf 101717107875993)) (node (lf 106994141370981130044981282) (lf 105015709139000) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 7231925398996240449556) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355835527) (lf 3490133) (lf 90165322678308) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 8855364976076177129488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 129207314800843) (lf 8855446079352376918102) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 134148204101727) (lf 7181262891) (lf 7181262891))) (node (node (lf 774704907479523460) (lf 774708755769425936) (lf 9002812842170206535722) (lf 774704907479523460)) (node (lf 3020251173) (lf 8855419023669752184856) (lf 3020251173) (lf 3020251173)) (node (lf 1089990970954113218) (lf 1099000914021089292) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863588) (lf 882780299124572168) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10268893331) (lf 963864889196724268) (lf 7453367412465659838520) (lf 10268893331)) (node (lf 7852154901) (lf 1080956277062221864) (lf 7852154901) (lf 7852154901)) (node (lf 6241869909) (lf 122606687223846) (lf 6241869909) (lf 6241869909)) (node (lf 68727329235005) (lf 882782498147827724) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572230797) (lf 1080981571400237142) (lf 909834884116725828) (lf 121506572230797)) (node (lf 138001260109995) (lf 9298276000423524368428) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 14965932092) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 909808493555843092) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 8117477200926966628372) (lf 1335429)) (node (lf 1564833) (lf 9150269686876188377104) (lf 1098987168514834502) (lf 1564833)) (node (lf 1564859) (lf 138546787287086) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 1098986074036666436) (lf 7986815079) (lf 7986815079))) (node (node (lf 92918464454789) (lf 3162467) (lf 1044925280483409956) (lf 92918464454789)) (node (lf 3825541159) (lf 8855139800492854706200) (lf 3825541159) (lf 3825541159)) (node (lf 7315628113) (lf 882810539452432392) (lf 7315628113) (lf 7315628113)) (node (lf 16175194343) (lf 666607518889443336) (lf 16175194343) (lf 16175194343))) (node (node (lf 88520417976457) (lf 927848735823216664) (lf 828760191998033970) (lf 88520417976457)) (node (lf 95119165653132) (lf 8855211860285916020764) (lf 95119165653132) (lf 95119165653132)) (node (lf 47834326425623) (lf 945860935041040404) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 1098953083654602760) (lf 2039929) (lf 2039929))) (node (node (lf 10330428900450345582600) (lf 119859854393390) (lf 9002956965054864048184) (lf 10330428900450345582600)) (node (lf 135802102669491) (lf 9298167911833444024360) (lf 135802102669491) (lf 135802102669491)) (node (lf 138553499295962) (lf 1098983323848310826) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105595) (lf 990868891083964428) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 1098959680724369428) (lf 4630585349)) (node (lf 6509830173) (lf 9150341744470226436112) (lf 1098989367538319434) (lf 6509830173)) (node (lf 11953940565910645915652) (lf 9150593966940080570422) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454243881) (lf 1044946177043005514) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9597722763) (lf 3277173) (lf 828753594928267302) (lf 9597722763)) (node (lf 101716168335525) (lf 774702704428941336) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405532717255) (lf 1099000913752653832) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541480) (lf 7453232278088559411208) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161207443) (lf 927848736091652124) (lf 891810588123512882) (lf 14161207443)) (node (lf 368657) (lf 8265069172313467502620) (lf 368657) (lf 368657)) (node (lf 2040033) (lf 882810541331480612) (lf 2040033) (lf 2040033)) (node (lf 17249018101) (lf 747674507984289804) (lf 17249018101) (lf 17249018101))) (node (node (lf 6789122479188201341064) (lf 927848738104918074) (lf 108857020432444) (lf 6789122479188201341064)) (node (lf 3825655833) (lf 8264961094718503436332) (lf 3825655833) (lf 3825655833)) (node (lf 12986944728738600452128) (lf 105015306715186) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105473) (lf 7231871355800711905300) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 8117369123332002562084) (lf 13221798021)) (node (lf 417827) (lf 1008885487811018768) (lf 1044956067077619804) (lf 417827)) (node (lf 1908933) (lf 9150666037728258162766) (lf 1908933) (lf 1908933)) (node (lf 132506789388457) (lf 1099000918718709842) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 86321394720907) (lf 3506557) (lf 9002893904764476096550) (lf 86321394720907)) (node (lf 1400875) (lf 927825091759816728) (lf 1400875) (lf 1400875)) (node (lf 7583965201) (lf 891817738975625228) (lf 7583965201) (lf 7583965201)) (node (lf 9224480056519836713138) (lf 828737103596027912) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657349) (lf 1008913530189774888) (lf 9003056040948131495986) (lf 86321931657349)) (node (lf 1089971177395601554) (lf 7600833269868454576168) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733373595) (lf 1099000915631702052) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 7453313345080875483148) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 1008919579315667022) (lf 1098999263142838332) (lf 1286173)) (node (lf 101717040758936) (lf 1116987273641623596) (lf 101717040758936) (lf 101717040758936)) (node (lf 1876163) (lf 990896933730746424) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 801722104780570644) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7305658333200028598407) (lf 3490135) (lf 1098968476816998436) (lf 7305658333200028598407)) (node (lf 30239724216359) (lf 1116971880478834704) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053955576127045770) (lf 9150666047623862812768) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250155) (lf 6124949611188743929864) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723147) (lf 837759150552727568) (lf 828755795293700138) (lf 5301723147)) (node (lf 59926403964965) (lf 9298167903037351002136) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206034056095482002) (lf 1004393986301149204) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138554908754148) (lf 882780301003620360) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12282159251) (lf 1008913530458210348) (lf 8560172056890246201400) (lf 12282159251)) (node (lf 3825508373) (lf 8264961092519480180776) (lf 3825508373) (lf 3825508373)) (node (lf 6241869853) (lf 105014501408806) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658288700) (lf 882782500026875916) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572181645) (lf 1080983770423492698) (lf 1044942872669454404) (lf 121506572181645)) (node (lf 1126004372998013082) (lf 1080963973643681838) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047258149) (lf 127556167467068) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 81371108704276) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 945837291111841812) (lf 1335431)) (node (lf 1564827) (lf 702640712344371216) (lf 990902974870585418) (lf 1564827)) (node (lf 1056829) (lf 1135026961187029038) (lf 1056829) (lf 1056829)) (node (lf 6912794663) (lf 108864469598278) (lf 6912794663) (lf 6912794663))) (node (node (lf 92919001391241) (lf 3342691) (lf 9002956954059747770404) (lf 92919001391241)) (node (lf 57728185999399) (lf 756688303369289752) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241689613) (lf 909832137216704520) (lf 6241689613) (lf 6241689613)) (node (lf 1080995317913796814) (lf 6789140484234552836104) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 87970662170764) (lf 981891931351760920) (lf 882803388063383602) (lf 87970662170764)) (node (lf 3154468903) (lf 85767544487964) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248573974) (lf 105013293449236) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515496) (lf 666609716033650700) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 101715094462601) (lf 136352529055790) (lf 1044936275868319800) (lf 101715094462601)) (node (lf 135801968418983) (lf 837764092583591980) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553499295900) (lf 105015306321970) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105535) (lf 1098955282677858316) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 747687703466000420) (lf 2483200005)) (node (lf 270353) (lf 6862963493724590800912) (lf 1098993765584617552) (lf 270353)) (node (lf 12027736550504384708614) (lf 9298140900131284402234) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960349040680) (lf 1099000918181838922) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476787339) (lf 3408249) (lf 828753598149492774) (lf 11476787339)) (node (lf 128105521160359) (lf 9150359763266782461976) (lf 128105521160359) (lf 128105521160359)) (node (lf 999912930287337614) (lf 1004392886252634124) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 747672312182259720) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 1080971123422527516) (lf 8560199075189475590194) (lf 7748434236364146507923)) (node (lf 925737) (lf 1080949679992766492) (lf 925737) (lf 925737)) (node (lf 136354475983000) (lf 909832139095752740) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712114361) (lf 747674511205515276) (lf 16712114361) (lf 16712114361))) (node (node (lf 6107127819) (lf 981886984287633466) (lf 945866977925742652) (lf 6107127819)) (node (lf 466969) (lf 837764094328520748) (lf 466969) (lf 466969)) (node (lf 17248821469) (lf 105015708975160) (lf 17248821469) (lf 17248821469)) (node (lf 1056893) (lf 9002758786880050085908) (lf 1056893) (lf 1056893)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 7231952429390097743908) (lf 2617319431)) (node (lf 1466531) (lf 7896026197850478526480) (lf 1466531) (lf 1466531)) (node (lf 127556637982856) (lf 1008926169741606996) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712081641) (lf 122610311331932) (lf 16712081641) (lf 16712081641))) (node (node (lf 95117487743109) (lf 3408255) (lf 91266713518118) (lf 95117487743109)) (node (lf 102815948431499) (lf 8855364980474223640600) (lf 102815948431499) (lf 102815948431499)) (node (lf 63227757764691) (lf 122604942393356) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867109) (lf 9002839845076273135624) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 83572884127876) (lf 107213926809644) (lf 909828284765143096) (lf 83572884127876)) (node (lf 3825623077) (lf 8855211866882985787432) (lf 3825623077) (lf 3825623077)) (node (lf 9224371956933029675162) (lf 1004403883113906214) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 9002839847275296391180) (lf 16846250203) (lf 16846250203))) (node (node (lf 85835946946058649289785356) (lf 117660831105108) (lf 891820483728162884) (lf 85835946946058649289785356)) (node (lf 1116994424628641944) (lf 8265123224305089069100) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1892547) (lf 122607895412792) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 7305739396888977145876) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9739988966106397196292) (lf 3440987) (lf 8117450188125295378468) (lf 9739988966106397196292)) (node (lf 127005875314855) (lf 8855446040869469945872) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241787979) (lf 860268901815189512) (lf 6241787979) (lf 6241787979)) (node (lf 8389501035) (lf 8559919828922833928200) (lf 8389501035) (lf 8389501035))) (node (node (lf 9731956871) (lf 981891930814890000) (lf 909820588183748650) (lf 9731956871)) (node (lf 4094009381) (lf 6862945485923151052828) (lf 4094009381) (lf 4094009381)) (node (lf 64327135158341) (lf 860288693830090772) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 9002920909869565952008) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 1116987276527599660) (lf 9002902921859335503928) (lf 14429905047)) (node (lf 7852236837) (lf 927833887852838952) (lf 7852236837) (lf 7852236837)) (node (lf 53332555767837) (lf 860285396771553322) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719069) (lf 909804095912099852) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990879889489084556) (lf 1117015865977405536) (lf 8560235113882099269700) (lf 990879889489084556)) (node (lf 4094124061) (lf 981886979388424238) (lf 4094124061) (lf 4094124061)) (node (lf 7852564549) (lf 134155384815676) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 882786896194338836) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597579) (lf 3162411) (lf 1098959680724140052) (lf 1597579)) (node (lf 1826967) (lf 9297861653864642740240) (lf 8117513259410799607882) (lf 1826967)) (node (lf 581699) (lf 1117024657037197358) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 1044943978019749958) (lf 15638257831) (lf 15638257831))) (node (node (lf 6198790635083801870468) (lf 3342697) (lf 1044925280752042020) (lf 6198790635083801870468)) (node (lf 7046766629) (lf 8264898033328603856920) (lf 7046766629) (lf 7046766629)) (node (lf 12249124504285399777292) (lf 945860934235734024) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 7584194665) (lf 8117306057544056471560) (lf 7584194665) (lf 7584194665))) (node (node (lf 3422724115) (lf 1135014318682636312) (lf 1044932977064640562) (lf 3422724115)) (node (lf 385069) (lf 1116978477548290076) (lf 385069) (lf 385069)) (node (lf 135804116164759) (lf 1004393987374891044) (lf 135804116164759) (lf 135804116164759)) (node (lf 13872528070710259417144) (lf 9002677717688710758412) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 101715631349909) (lf 107214598209590) (lf 909834881834975292) (lf 101715631349909)) (node (lf 9076653869361651826838) (lf 981879282806931500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 891817741525762098) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 7231862348601457147924) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 765702100633337892) (lf 10000343173)) (node (lf 10805813393) (lf 8855211853688846254096) (lf 127550597431376) (lf 10805813393)) (node (lf 14430036103) (lf 9298276008120105762874) (lf 14430036103) (lf 14430036103)) (node (lf 136905372803303) (lf 127556167467088) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624500363) (lf 3506553) (lf 91264834306086) (lf 13624500363)) (node (lf 128104447385737) (lf 1080947480969199640) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223439) (lf 860285394758287372) (lf 6510223439) (lf 6510223439)) (node (lf 16846332147) (lf 765686710691774472) (lf 16846332147) (lf 16846332147))) (node (node (lf 5704425491) (lf 107213658374184) (lf 990889780731052082) (lf 5704425491)) (node (lf 3959873587) (lf 9298140883638609985564) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 945860936114782244) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302812360888) (lf 765688907835981836) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550643867) (lf 1080966176089964602) (lf 115454224498748) (lf 12550643867)) (node (lf 3825541145) (lf 9297996777246626889772) (lf 3825541145) (lf 3825541145)) (node (lf 876647) (lf 891817741928415288) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 765693305882492948) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10134560903) (lf 3162451) (lf 828752498637864996) (lf 10134560903)) (node (lf 125905692598437) (lf 927820693713305616) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302214667) (lf 1117015860944044116) (lf 5302214667) (lf 5302214667)) (node (lf 9150666052579048063144) (lf 127558314983528) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 702640716170477700) (lf 13086916643) (lf 9003056034351061729318) (lf 702640716170477700)) (node (lf 1053936882281627786) (lf 1116976278525345816) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 133605361377491) (lf 1044957718492545036) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389566549) (lf 1044909887320457224) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910023) (lf 878304193461829676) (lf 1044936275599523896) (lf 1677910023)) (node (lf 4094058517) (lf 927833887449923624) (lf 4094058517) (lf 4094058517)) (node (lf 53332555817045) (lf 1004410480183771174) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 945832893065166860) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663780156267462668) (lf 136352529055828) (lf 909834882237677636) (lf 85837127663780156267462668)) (node (lf 67623924949035) (lf 9150593961442522431532) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925283) (lf 122608700391484) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 828743702544842772) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740061028098951421956) (lf 3318163) (lf 891802891542118436) (lf 9740061028098951421956)) (node (lf 1035920284480454790) (lf 9298239956233342550032) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7315480645) (lf 1004393985495842824) (lf 7315480645) (lf 7315480645)) (node (lf 110016824881924623630630956) (lf 6124985639985762959368) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 927820697673220230) (lf 1116999919636250640) (lf 1098971775351881770) (lf 927820697673220230)) (node (lf 7315365933) (lf 8855193845887406506012) (lf 7315365933) (lf 7315365933)) (node (lf 51132995510293) (lf 882810540257738772) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 74774039101448) (lf 16712130775) (lf 16712130775))) (node (node (lf 31337759301653) (lf 107214597963822) (lf 9002920936257845018680) (lf 31337759301653)) (node (lf 11363716797751540088852) (lf 981877083783987240) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 8389369941) (lf 882810541734133802) (lf 8389369941) (lf 8389369941)) (node (lf 140754468946140) (lf 909804097791148044) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 270359) (lf 1135043458626453624) (lf 990899677409542212) (lf 270359)) (node (lf 68723570860061) (lf 113255335444526) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241477) (lf 1004413780731969604) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 882786898073387028) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 1106053) (lf 3490079) (lf 9002902902068126203924) (lf 1106053)) (node (lf 1319067) (lf 684626313834856464) (lf 990900775847329862) (lf 1319067)) (node (lf 8389107757) (lf 123151745450030) (lf 8389107757) (lf 8389107757)) (node (lf 1099005867796758692) (lf 1044957722250641476) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 10268778631) (lf 3490145) (lf 9002920925262728740900) (lf 10268778631)) (node (lf 31338833174565) (lf 6715317487938654404632) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241787973) (lf 1004403881100640264) (lf 6241787973) (lf 6241787973)) (node (lf 7584210991) (lf 666607517010395144) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957257) (lf 107212584632344) (lf 9002956957358282653738) (lf 5435957257)) (node (lf 95119232770189) (lf 774704903452196892) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308438262509764628) (lf 1004413777510744084) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577781943) (lf 9003001974662858768392) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428900450345598996) (lf 5637693486) (lf 1098979471933440056) (lf 10330428900450345598996)) (node (lf 11437512781245968695318) (lf 9298140890235679752232) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 123709890977949) (lf 1044940128319766570) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007735) (lf 76973062357004) (lf 1007735) (lf 1007735)))) (node (node (node (lf 872488965) (lf 3359031) (lf 9003001981259928535060) (lf 872488965)) (node (lf 2214830105) (lf 756683907872915472) (lf 9003002010946742485066) (lf 2214830105)) (node (lf 1663171) (lf 8265105215404137693238) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 122609103142986) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033287691) (lf 3457393) (lf 801731997163995174) (lf 5033287691)) (node (lf 7046897705) (lf 6715389545532692463640) (lf 7046897705) (lf 7046897705)) (node (lf 43435743043599) (lf 105012488142856) (lf 43435743043599) (lf 43435743043599)) (node (lf 140753663541480) (lf 6789149491433807593480) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013707411) (lf 878301993364799516) (lf 882803390747803698) (lf 12013707411)) (node (lf 925743) (lf 8264979100320919928860) (lf 925743) (lf 925743)) (node (lf 2040023) (lf 1004403882979688484) (lf 2040023) (lf 2040023)) (node (lf 136905775456441) (lf 738667310071709708) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805780617) (lf 1116999922186387510) (lf 107759387836476) (lf 10805780617)) (node (lf 3825655833) (lf 7600878308063751618604) (lf 3825655833) (lf 3825655833)) (node (lf 1827023) (lf 990896933328093234) (lf 1827023) (lf 1827023)) (node (lf 1958079) (lf 738671709997269012) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 7231925407792333471780) (lf 13221601413)) (node (lf 303139) (lf 79170474721296) (lf 1044950569519480914) (lf 303139)) (node (lf 1908935) (lf 8855401038958056620110) (lf 1908935) (lf 1908935)) (node (lf 15638257833) (lf 1044957723190165586) (lf 15638257833) (lf 15638257833))) (node (node (lf 3020038157) (lf 3391869) (lf 7748515307749944885286) (lf 3020038157)) (node (lf 8560118005452542083208) (lf 8855256894083166552088) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 62127843434513) (lf 122604942229516) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 9002812823478508863496) (lf 16846315731) (lf 16846315731))) (node (node (lf 5704491029) (lf 107213658685480) (lf 990889781804892210) (lf 5704491029)) (node (lf 133603213598867) (lf 774711497971826728) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439179) (lf 105014367191076) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 9002812825677532119052) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 113262784577614) (lf 115455969345596) (lf 14698111115)) (node (lf 136901614297257) (lf 981879282807242796) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892581) (lf 122607895183416) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 801722102901522452) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 990882084149493796) (lf 11208417415)) (node (lf 1026913085091496068) (lf 9150512881256066826256) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 120410416439435) (lf 8855446081551400173658) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 134155384815724) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 89619861717008) (lf 828755793951522858) (lf 1171471)) (node (lf 4094009387) (lf 9298140881439586730008) (lf 4094009387) (lf 4094009387)) (node (lf 981902380672499858) (lf 860277698713649172) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863588) (lf 7748515291257270468616) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10268893319) (lf 963877534184423468) (lf 882806687403638840) (lf 10268893319)) (node (lf 4094107685) (lf 1116985074618056744) (lf 4094107685) (lf 4094107685)) (node (lf 68725718605909) (lf 1004418176765280294) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 7748515293456293724172) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521223348365) (lf 1117010368419266646) (lf 9002920942854914785348) (lf 88521223348365)) (node (lf 855786745484361882) (lf 837769590141796398) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315726437) (lf 122609640030268) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 81369229656084) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 8560199058696801173524) (lf 1597573)) (node (lf 1826977) (lf 6198808649475800924176) (lf 990900776921169990) (lf 1826977)) (node (lf 1564855) (lf 1080981565829988398) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 1099000917779185732) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731907717) (lf 3195235) (lf 90167201890340) (lf 9731907717)) (node (lf 2751782921) (lf 9150287705672744402968) (lf 2751782921) (lf 2751782921)) (node (lf 6241787917) (lf 1004410478170505224) (lf 6241787917) (lf 6241787917)) (node (lf 16175194319) (lf 9002677715489687502856) (lf 16175194319) (lf 16175194319))) (node (node (lf 720655664502898824) (lf 107212584943640) (lf 7231952437086679138354) (lf 720655664502898824)) (node (lf 11611226252) (lf 9297933718055750565916) (lf 11611226252) (lf 11611226252)) (node (lf 12618104422856248672326) (lf 1004418175557320724) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528440393833) (lf 6051198665889813790732) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84122774184073) (lf 123158389325870) (lf 8560280143281303289912) (lf 84122774184073)) (node (lf 101717107859607) (lf 9150666016837537234984) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160135155868) (lf 1099000916034355242) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105591) (lf 9003001976861882023948) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 6789149506826970382372) (lf 1409392645)) (node (lf 2214797329) (lf 9297915697060171284496) (lf 990907372917112912) (lf 2214797329)) (node (lf 125357547602052) (lf 9150666024534118629430) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500754985) (lf 1044957722653294666) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403029131) (lf 3309941) (lf 7231952430489609371686) (lf 10403029131)) (node (lf 92919941079177) (lf 8043555118842196099096) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813078204559) (lf 860268902083624972) (lf 113813078204559) (lf 113813078204559)) (node (lf 17181843688) (lf 7748380183268449107976) (lf 17181843688) (lf 17181843688))) (node (node (lf 12013756563) (lf 107212853379100) (lf 8117459203021131530290) (lf 12013756563)) (node (lf 925741) (lf 8855364982673246896156) (lf 925741) (lf 925741)) (node (lf 1843353) (lf 1004410480049553444) (lf 1843353) (lf 1843353)) (node (lf 141303956283577) (lf 7231871351402665394188) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1269787) (lf 102265520816186) (lf 1044943972181000252) (lf 1269787)) (node (lf 8120639543) (lf 8855256905078282829868) (lf 8120639543) (lf 8120639543)) (node (lf 12987084341976450695200) (lf 122607492759602) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 747678907372978196) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1105927) (lf 3211591) (lf 8560090981101837107236) (lf 1105927)) (node (lf 1351843) (lf 1080943082922688528) (lf 1098999263142969436) (lf 1351843)) (node (lf 1613961) (lf 1008923970718318676) (lf 1613961) (lf 1613961)) (node (lf 16712016101) (lf 1044956072647655516) (lf 16712016101) (lf 16712016101))) (node (node (lf 95117487743115) (lf 3539325) (lf 891803992932794406) (lf 95117487743115)) (node (lf 32438747504683) (lf 7896134288639582126104) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192721) (lf 1004411577950584844) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 8117396129536604045320) (lf 2007157) (lf 2007157))) (node (node (lf 702645114753925252) (lf 1080971124227833896) (lf 1098976173398786098) (lf 702645114753925252)) (node (lf 1089973376418857106) (lf 774711500521963560) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003542139035) (lf 1004396186532397094) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980598971) (lf 828739302619283468) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025429) (lf 1080977173353726030) (lf 127550597431356) (lf 33537051025429)) (node (lf 136351858475176) (lf 1135001672419541036) (lf 136351858475176) (lf 136351858475176)) (node (lf 1876131) (lf 1004423675531460664) (lf 1876131) (lf 1876131)) (node (lf 1157563659344281824) (lf 9002812830075578630164) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1122313) (lf 3539287) (lf 7453367401470543560740) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 1134986279256752144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173196812426) (lf 9298240000213807661152) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15772246187) (lf 6789032397843495747592) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301723143) (lf 927848735286345744) (lf 828755797172748330) (lf 5301723143)) (node (lf 33538124898317) (lf 9150666008041444212760) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995625029) (lf 860280997248581652) (lf 51132995625029) (lf 51132995625029)) (node (lf 138555110105316) (lf 9002893888271801679880) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14429642899) (lf 1080958476085461027) (lf 882806689282687032) (lf 14429642899)) (node (lf 7852204069) (lf 9150404808059149271080) (lf 7852204069) (lf 7852204069)) (node (lf 68725718605853) (lf 122606687453222) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 9002893890470824935436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 720662262378037388) (lf 1117012567442522202) (lf 107759387934788) (lf 720662262378037388)) (node (lf 9224227823600260169882) (lf 1116992771199516718) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 12818677820) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 1098959680723976212) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 990873288056635412) (lf 1597575)) (node (lf 1826971) (lf 8264843985735028801552) (lf 1044946171204337738) (lf 1826971)) (node (lf 1441222253529727008) (lf 1080987063388209198) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16040927463) (lf 122608834707526) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268844169) (lf 3178857) (lf 8560280132286187012132) (lf 10268844169)) (node (lf 57727112241161) (lf 6715371531134182948888) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315431437) (lf 1004413776705437704) (lf 7315431437) (lf 7315431437)) (node (lf 1974385) (lf 738665109706276872) (lf 1974385) (lf 1974385))) (node (node (lf 87970662170760) (lf 1008913529116033048) (lf 97861904072754) (lf 87970662170760)) (node (lf 7449468971) (lf 981870486713909276) (lf 7449468971) (lf 7449468971)) (node (lf 14430134471) (lf 122605479493652) (lf 14430134471) (lf 14430134471)) (node (lf 113643749955258445950943288) (lf 7748299120674179547148) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268893321) (lf 138549404860462) (lf 9003056044246666379320) (lf 10268893321)) (node (lf 7010591510958326464662) (lf 927836086473179180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 122607492366386) (lf 1826911) (lf 1826911)) (node (lf 2056439) (lf 6567779561946705330196) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 8560036937906308562980) (lf 4630683653)) (node (lf 6509830161) (lf 7600833256674315042832) (lf 1044956066809086032) (lf 6509830161)) (node (lf 14430101703) (lf 8855446063959214129210) (lf 14430101703) (lf 14430101703)) (node (lf 13282196222757368004648) (lf 122609640030288) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624270987) (lf 3424633) (lf 9002839861568947552294) (lf 13624270987)) (node (lf 128104447402121) (lf 9297933715856727310360) (lf 128104447402121) (lf 128104447402121)) (node (lf 1071978770998050958) (lf 1004393985764278284) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255332435) (lf 9002758780282980319240) (lf 8255332435) (lf 8255332435))) (node (node (lf 1220629) (lf 1116999920441557020) (lf 909824988512075826) (lf 1220629)) (node (lf 925713) (lf 1134992876326518812) (lf 925713) (lf 925713)) (node (lf 1794139) (lf 1004413778584485924) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 9002758782482003574796) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107389979) (lf 981891933633462330) (lf 990902974870536252) (lf 6107389979)) (node (lf 991289) (lf 8043618180232095678508) (lf 991289) (lf 991289)) (node (lf 15101304993) (lf 122607895019576) (lf 15101304993) (lf 15101304993)) (node (lf 8658034801) (lf 765693304540315668) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 828752496758816804) (lf 4764803079)) (node (lf 1351717) (lf 8855256889685120040976) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1117012562409111636) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 1098999268176199772) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 95118293082253) (lf 3441023) (lf 9002956955159259398182) (lf 95118293082253)) (node (lf 129205167038635) (lf 981868287690965016) (lf 129205167038635) (lf 129205167038635)) (node (lf 63228026216531) (lf 1004418175020449804) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867093) (lf 882780298319200264) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85771907383428) (lf 819749701120606252) (lf 101160438956088) (lf 85771907383428)) (node (lf 3825623061) (lf 9150359772062875484200) (lf 3825623061) (lf 3825623061)) (node (lf 9224371956933029609626) (lf 105014501015590) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 882782497342455820) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127537679366701088780) (lf 119859854393428) (lf 8117459212916736180292) (lf 85837127537679366701088780)) (node (lf 136351858360472) (lf 8855419034664868462636) (lf 136351858360472) (lf 136351858360472)) (node (lf 1892515) (lf 1098983324787834936) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 828743700665794580) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740061023700435124228) (lf 3473755) (lf 8560172045895129923620) (lf 9740061023700435124228)) (node (lf 127004935774343) (lf 9150593946049359642640) (lf 127004935774343) (lf 127004935774343)) (node (lf 7315529803) (lf 1004384089891045384) (lf 7315529803) (lf 7315529803)) (node (lf 8389533805) (lf 630578721870413832) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892722831) (lf 1008913528579162128) (lf 93463857561642) (lf 13892722831)) (node (lf 3020201997) (lf 756690504942682140) (lf 3020201997) (lf 3020201997)) (node (lf 46734814781461) (lf 1004403881905946644) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 945830694042075144) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 1116999921515298860) (lf 909828285167910968) (lf 7896026202252887867526)) (node (lf 7852236821) (lf 8265069178910537269288) (lf 7852236821) (lf 7852236821)) (node (lf 8389402717) (lf 860288695306485802) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609606975708) (lf 7748542315054057996300) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990878240020267148) (lf 1135030264486920288) (lf 945863681135755332) (lf 990878240020267148)) (node (lf 8389107771) (lf 1008908577555300398) (lf 8389107771) (lf 8389107771)) (node (lf 7852564517) (lf 891820491177246788) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 7748515297854340235284) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335443) (lf 3359023) (lf 8117513229723985657876) (lf 1335443)) (node (lf 1564815) (lf 6346436645261274316816) (lf 945866979670638666) (lf 1564815)) (node (lf 614467) (lf 1135039055815114798) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 108864469827654) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 3178861) (lf 9003056033251550101540) (lf 1138699)) (node (lf 31338833158153) (lf 8855193843688383250456) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249124504285802430476) (lf 1004418174752014344) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7584194641) (lf 8560027915313891016712) (lf 7584194641) (lf 7584194641))) (node (node (lf 5570207763) (lf 878294296783290396) (lf 97863783120946) (lf 5570207763)) (node (lf 3154485265) (lf 1134992876326207516) (lf 3154485265) (lf 3154485265)) (node (lf 9076798001593970114710) (lf 860280998322323492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710125199416) (lf 6272631652368769122316) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10805780629) (lf 963877534855512118) (lf 107757508788284) (lf 10805780629)) (node (lf 9076653868811560468630) (lf 1008900880973807660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 1004411580500721714) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 738671708118220820) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 765702101975515172) (lf 11074084997)) (node (lf 15100813469) (lf 9150359758868735950864) (lf 1099005860212703312) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 963883575726997582) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145191) (lf 14966161488) (lf 16175145191) (lf 16175145191))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 1044926379994873894) (lf 7453250302387237781643)) (node (lf 128105521160329) (lf 1116976278525034520) (lf 128105521160329) (lf 128105521160329)) (node (lf 7583965263) (lf 1004400582834143244) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 801715504489578504) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946361877) (lf 878301994170105896) (lf 1044932977064804402) (lf 1946361877)) (node (lf 63225878437907) (lf 8855446047466539712540) (lf 63225878437907) (lf 63225878437907)) (node (lf 67626072694811) (lf 1004418176631062564) (lf 67626072694811) (lf 67626072694811)) (node (lf 2056315) (lf 765688909715030028) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 1080971125435793466) (lf 120952453726268) (lf 14698127515)) (node (lf 8120639529) (lf 8265069181109560524844) (lf 8120639529) (lf 8120639529)) (node (lf 942183) (lf 1004411580903374904) (lf 942183) (lf 942183)) (node (lf 1056881) (lf 765693307761541140) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11208302727) (lf 3277139) (lf 9002839860469435924516) (lf 11208302727)) (node (lf 125905424130181) (lf 7896134284241535614992) (lf 125905424130181) (lf 125905424130181)) (node (lf 58829979639883) (lf 1135030259721961556) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 1099005865245966440) (lf 1925227) (lf 1925227))) (node (node (lf 774698310208405636) (lf 878285499884830736) (lf 1098969576329019430) (lf 774698310208405636)) (node (lf 8633913990596238000266) (lf 8265105198911463276568) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410953375891) (lf 105012756578316) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582389332) (lf 74774038937608) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3691192343) (lf 927836092177694764) (lf 101162318004280) (lf 3691192343)) (node (lf 7852236851) (lf 92364614254632) (lf 7852236851) (lf 7852236851)) (node (lf 6510321755) (lf 1004411579695415334) (lf 6510321755) (lf 6510321755)) (node (lf 68727731888189) (lf 1044912086343712780) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 85837127663781805736230924) (lf 138551552344148) (lf 7748542345840383574084) (lf 85837127663781805736230924)) (node (lf 11585104750433446281242) (lf 9298167914032467279916) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1990851) (lf 108864469516348) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 9002839851673342902292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 84122371432583) (lf 3375457) (lf 909817290051633188) (lf 84122371432583)) (node (lf 8486322021408760414342) (lf 9298275985030361579536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5033730061) (lf 860280996443275272) (lf 5033730061) (lf 5033730061)) (node (lf 1957999) (lf 6567707497755597504520) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 878287699444989976) (lf 882798990822244394) (lf 1187857)) (node (lf 7315234829) (lf 9297915703657241051164) (lf 7315234829) (lf 7315234829)) (node (lf 64327672045589) (lf 1004410478975811604) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 1098953083654373384) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619751945) (lf 102265520603182) (lf 945857082321141816) (lf 18143619751945)) (node (lf 11363716799950965997588) (lf 1008898681950863400) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 6241820701) (lf 891817740988891178) (lf 6241820701) (lf 6241820701)) (node (lf 139105000128732) (lf 9002920912068589207564) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 270351) (lf 5756068777307456864272) (lf 9003002007648207601732) (lf 270351)) (node (lf 499757) (lf 1080977167783411758) (lf 499757) (lf 499757)) (node (lf 15638241445) (lf 122608700489796) (lf 15638241445) (lf 15638241445)) (node (lf 3522845) (lf 9002893894868871446548) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p37406 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e0627c91f2a3eb140427c91f4a6ff071c079822290d31ee42ce937909a621c443988d3119221fc43485af03fa144a9bec7b90aea4d9c116937b911607643ffc83f0ffd4de60db874709a6150a9bbc09726eb09040d653738e9e0fa2849d09320e63e7427990748b6716642d953718d1a1a2c2f1536f881e05a41cb536d8b321ee42d7936b8e2a4da644188b7917222da9b3c599045a15d42d75365877e0f041d78a96a6c7035c0fb53618c3a19729afc47d092e3dfa982c60526094d7681391ff09ee49125b7c78f0f2e1dda274c6cb09d12b265b78ac8a6b74d4c49b5359837603440f750d78f8a1de27dacfb521ae13dc86653579a36393427b8e0ea3933fbc8e484f7235113a609984e8a6ab1f14962933b0bc53d767ae8f1109ee3d5a9a9c3f513814d46213866f0bc50fae20683eaa69f081c10881aca69b00fc02f809c96df0ef41d68b6ea697083c10e81aca69301342174ac995920eac5505347825213aa9a2c00f002e02729a1d33b267d4d062d285a10a694cfe02f827ea67b168c2d284e4a677189431087aaa67308ec0d65337885204a427453358e9e0faa849d0931f4213bc7d1509389fa13dc84952c58f8a4b12999c42909d14cc630780570c6e4cbe03c932d91361f9643e87e4a3b7476c8f384a323e14cae128861d04f50fb620683eca65310343a783eca64f06f40fa53258cde02f416f53238f5e1b643b65321847a035c08a4269849e180c1344f3f9e7e3ce41758f609e7f0bf41738f3ea50f0bec943531b8bd618da169c24b01420b4a7bccf7926363da423e8f8ca6373de498d847b1ed94c7e2f5842ca63b093c156839b05014c6e2408f799efa3de42498f62a633123c245847923c14c5e08281071cdd4c56024814e9d6b3ad41488f08a627120c23f91fca623103435e86c107d14c3e12580ab05a5212643e8848a61b18140268266a617180c3735309808a0982983c04504d11fbe41987eea60b013407253038b92172c3ad5301828e076297fc7b5082d1e0606b80d10f02018c01152fd8e921f0c3d54737884a169c2d2843e8e4f1c9c39b87aa823319e433b8bde822704641058112a5f7093c0248266a5f303dc08852f7a5ee17dc2f99204a5ef41e42f7907aa5eb4bd48f785f524814bd62f785f123e14bce09984eca5e31f8c42152ef8bfe0392976c02325260d141cd52eb808a0392974c0b308d54b9e0df81bb08d5207e469881ea5cb16642d881d725c722043fdc8c90ff51d263a587490bc50996333869481cb093c13240e181c20024072427d84a209f2970c0b308d94b7e96f91ef25aa477296fd2df08fe11f47c352dfa432125c7ba52dd8cd611b4234801b0ea2178a778cee51dfa11f477852db8bf61ccc32e52d98e9a16243be52d78366151296ac48508fa3d92969c0b308dd4b462c4877ea59f3b9477e84971ce54b3696691ef092a3e1a966c49309323d92965cf832472125c8f552c99076221e4448886a58f1d1c0db83dea58b1a2c3d552c38d9604cc1a641f98d76178c37d86ea83ef07dc10381f8a583185402c8434a57f0a2495ec259257701dc461c80d0fc7230c3f152b990ce234c3f852b78546096295ac845114322c445052b38e1205d41cd52b18336063c11152af8bbe172c21752ad8d921d641a752ab845a08142d7880111a621fa395c7210e561eaa954c1610de6062c38e92a78fee222445e52a58d1e1aaa951c15f0dea0e2438e882711a622ca950c74d0aa905662ff826282a7056400581528d5f109c95046a98d521e4435752a18cde02f4236529fa2be0ab4860529d8bc61a5435e87aaa50316f431a525b824a048c1114851849e0ab41304815a53a20523c0c1e103ce0344111812310a11dfe3bf878d0f01214612880dd004607840f3925a9037095494044b78b4e12da3efc7df1035213643e88508fa71f4c426529d9182225a42fc42325392076460881c8fb31f6442f48998c1e10ca3ebc7d71131213e3eb884ea53b1804217529b9182205294cc24f04d14a5e3088636a52b04a40ab47ed910a22a43f6416f82de05cc011529382e205b4011529182ce0594011528f8e9a06fc2aa46ef824e0d32040c081011a008a374c6ef0b961ba2946c3b707460ecc5b7528b876e0e8c1da8ac8a5130be417b82e51e7d4a1e17f82e921f54a16350869f23294a0e2498ef8a503049c360834ca4ff082410881f4a4fb06ec0df846ea4f749ec8bd849722c949ee242847f22dd49e6213842324f246e424b919ca4f3121423f91a6a22349e493d911106be461a93dc36b06a6450a93cd11722ae0d648e2527784a2005c2ea8280a4eb082c10981f4a4e30e2c1e84259848e0962935c2510ba60d0c1405267a4d649c49335263a4c649d41a98367209549d688b835520c949c6938906d06aa4482939c7950f1a0b541f6526ba4d60dac1a9836720a149c61ac836f208949869308993064a23ea937c427084646a48dd847b2399499e9359266a4db049c01185df069d49ae935835f06ea410a935d05f06b6444a934c327148b0cdc5225267a0a644341b19160a4cb1a7c35091cea4c7444482b835b22ad4986193833711d1497e3ca879324bb018c92dc06704454966193833714a1495e1568312a4ab011c2174e6b8086055a734ce6b1cd2009c0158f0e9cd339ac73d80311cd139ae014802f006a39aa929c239082d) (ReplayFast.packedGroup 6 0x161c0fa545d81e60452a2dc1c907d551662e485d90dd5510616a9440a8af21ac4415455a07e0c048825453a036490428084f923de48cc95794518a421392a27c14103ad51364398880a8971ff441d54498c061baaa03d4070859511e0378454a88b05e4998544390ce21fc2d954418682008aa1fc06f031550f60dc81bb004521664398858a87706f499454398b664e8c0c654378f1e1e5c3be54358f8a50ce32c86a6a8631f1ca17c74f0ef950b615893aaa8571c043d5542988b2509e34484a8a84b1d4c1f586c58d8a1eaaa11c0492531508631b941f8fae2032a0ec66d05c1506e3ab83eca8331d342c2877ca82f06c41fa81daa82b01240d654138f9a16e2a08c0d727d5503e0a6814b00454f4e3e393d2a81b16cc9d1818aa81706c4a04c1db0ff622042d654079026212aa02c2190359500e3a384590a89023604680d50225500620b87f703154ffe949839ca7fb03c425553fb8eb215629fcc09927cd4fde06a80cf00454fd637b93f382c614529f8c16907354fbe02180dca7db03d408b48038ff6200a467c7ff119d4b5e32c92d6a7d7026408953e98cb21aa29f3c0f7022d4f960738222a7c706dc2a253e186820e5a9efc16907394f7604b9398a7b7017c13e53d981ee12e435693d78896045a9eac61d04f94f4e11f858b0b714f460df8556a79f084c08853cd8e8215129e5c449022d4f260e487590aad4f1e0a081d8a78b08b42d853c39076221c2d953c1807e099a9dfd2e303b54ef60d981daa77702cc07153b983b64b8c2d853b78fa221029dac03f26a91fde3fb883aa6ff22b444053799092201a9b2c04926ab17fc13353438fba21fa98fc43f08a9017602d805d04454c763ed8806a627081444a52ed8d1e12e2972c01101394b763a08888a5af1a3c35652d5807e0982966c1330d960d3a965c0070026055a962c8ad0ee14afe0608112a55709449aa478180861e02951d31d04f949b620792ec9593166495548698de621a246dc2512685236611692e491af00ac95f45af8f7216ba46ac3b12545234e96692ca9193095493648c78b464dfa460c59b26f122e62429312916300b498f48a98e964b12217c427085d22669b28ac89113166c96b487d883a226243cc47725a920fe21392dc85a3092c16845b18b3216c221ac41d086909c6124827084df092413744d988421362219c41d086515062cd85408a8b166c2a244a98b3e12a2402c83f100920f641f883c906320fc418482b907e20aa102c8890409219644488648ffb22243fe4833911221e23fbc8890fed00164198004902720cc40947e790661f9a3edc87d0fb51fae43e87ea914f22a4453485b9152216a431c8b910c5209645c882490d722e443548ad9192231a439c8c910e52186464886090ab232442a482f919220ba448c8d311211f7646987dc90e3234c438486791a6219a42bc8d310ad20b6469882c904f234c41348a5914a22b2410c8b110412236460888c8fa323043e8485d918221723c5c8db0f15234646a878a912b23643c5489391ae1e2a448c8d10f15171644885c4911f223c2e2488d911a1712404c8950b89201e44985c4840b201c102480590120812400c80504091f764008204800b1f7400247db8fb600123eac7d500091f463e88004a767012c9d645438b36150a287c59d0a1d144e2ce85128a23167428845158b3a1452255c59f0955136e21084daa76316642d745ab8b3216aa2d6c5990b594e2611c9388a6e710349b952a18b464a829a6c2af26994cfe128933ea4ab108c92a534988464d229a8c25326a14cd62069334a68f10a49a35307849e4c1a984c24f26114c3e332930ea5cf109c97352e9884e4ba2979c6cb25e54b4e21392d2a55b09549564159849e0562970c42725c14b0620e92c0a55f011c957528f8b124a3a428c04910a1099e127826684c3093c1304263849e098a25dc5a709750b6612982d885bb094c16e42db84a60b6a9d7c42724a915462d18550a75b108c2174471884e11c2235c42708d511a621384688ddf095437744b58b4e12d2259c5a7096512e62d384b88733103c1cc439d881e0e721cfc40f073d139621484e487df10341f743e9881a0fa21f3c40d07cd09fe128827e84f7094413d428184a20a0216fc25305bd0d2612a8348869b09541a644ed885213b2273c42909cd09e612882788a3f169428f4397881e0e5a1cdc40f07350d4612a8350869709541a5434f84aa0d3a170c25305c110fe212843e88db109c236446f884e11ba275c42909d515662d185588aab168c2aa45538b46154a2abc5a30aad49f6213927c8b7316842dc538f884a4e3a9c5c3c927154cf6214933ca64b094c99253ab8c064bea986c24f26194b0e12a92c2a567103c95953a98096217a9d3c5fb0dcd4e469c88116a74b061c9d1c8830feb22e43fa4803900608129d0c03708594e7e2fd865d273b174c373486d911221b2414c8b910514e6e0318222a733090408b5397837a07ba9cac1d11ced4e4e13c827b000e171c13348af909222ba7dac1d11e693ec67d88fb4a723018c13e538f80d6189c21f442d883610b29c6c5d5002e09f29c5c40f0dfe05a41cd53898b321f042d75273838a49ca9c3c7c10aea05049b392e32705431e3a685890ef513a621484e89f634e1c7d88501218d4e1e27c84f51f594e162e380e4a70708ac1fa81b103b1)) (q (ReplayFast.packedGroup 6 0x21f669e8cb310fa3234a7b82b306aa36e243ec87d194e53dc15983551ba521f623e8c952a7e21f43318c7f29ee0acc1aa8d7690fb11f464a887d0d72327264ac0391a3e325417c94f7050654ea69ac7d70c6932762078d35050609e413d94f70022174464e846f0a8e124c6504d358072347c17c953a90fb11f401c841b1a3e09344478809109e204c43e828319230be412c487daa5a103c13c827b29ee013c00885d11922325423684a110f9347ea96840f0c12183c140805f192132ce69e952d081e34b463c8d311a8e53dc02f860f05060a0434e85d30c6a225c659847d1a6932ce20d824d2a7e347c3318cb3111934f6037952d08a932ce35c8d3d081e124c24b8d411966151c05984eb08de004c2e88280aa6f183ca9b553f881a54f633780bd05c154ee12c9537901a38463eb8da38d3a18d2020cceb2a5a103420780410b8e17942e485cb0c0a17f4300827b05020a0c02780110026017c17083512a6e368c7118e5f1b62352c7318d8d083a183c126802b0cc60bb412c880b0fa6223421a86b90a124ccc7254da3881a103c1a882e11c2236746908dab1aea36b420e860f048e00ac33182ed04b2202c3e9888d086a1acc6d14e118f4e087c708953b1cb612e471e846d08ee38b2a9dc41d0d6a093420682e10c1e54ec3e9888d1c2a21f46c484a10cc211b46c0553b912e18d41b18d470d3634e270ac60f083a54ea708c7a7043e385470f84b908da11dc708553b8fa6223443e86650cc61284a9cc46d1c6154de6558c7906c63202a9ad4730c6d54ce331888caa630ab497d552f80164eb26d0c5d306a101060208cea9a13230c12c4d059a8a0ab46e84cbd85b235d264cc2db1ae901066d0952d0f4e087c2079349275a001c004800b004a012c020804704f20a0414185d10ba618243238c99097211b264cc40d081e0d4465e8d05083e028c6848c991c2a34e402b840d081e0d44123952f0fa61f4421a811f023a368e28493331b4554be3f0880b00ee031c12c83610bda36aa6d0d52d081a1e9c10f840f09724d249d680070012002c0258047050217442e9846d06a232f423c8d059a0a34d41b08da0997b32bc65e8361196554b6207952b8c4e01ac1405529881e11a423595278ba20044140552580220372a91d44b03b154862fe93b2aa3f151c969551d8c024952a8dc69d0cf954660d283d4aa2f1afc3725515881a103c09986cb06a135c62fe92549adb228433e4d5b881a54326abc40f1aa30eb45d84ceb9ab633ac6ab840d081e0ddc1ae8d711aa2358e360834a9ab7103c20694871aa2356c6b8835f1aad356e6b693a91ab612246b15513881e069439a83d0aa2317ec375550f83da39aaa86c0b105b1542e307805708695426307931aaa0f04a40aa55058c0253faa81c40d081e0d2c1a495018b96002c13354fda9fa0f3aa7fc041275953f63ca840f0f461cf40d283cca9f700fca7cc60304cd53de20794f580be09e2a79c40325fd53c6413883489c3138428f54ef89a611642b2921ca9db1f2432b86a68d8b1b24362476f8e861dbaa75cfd7230e0de482b54e98f9a539e12285b8a84f03c4a1354e58f1e1e7c35354e38de6058428a54e183921d642aa54858f665212a6fc0f301ea008a045c08b00fe008aa6ec55f08b212f490a54db8dee058c1c454d98af6076aa6bc1610de6144aa6ad06b05363b7a417c82f11a1534e2fc842ca9a30a9c14c909c910b2214154829b20b52216768829d1d291e264418885116e229c38e87890d45533e2d994cb1056222aa66c00701c5532605880e28233532408c8bdaa77f4efc9d854b5876252d2a65c3b102be1bd41c454c9823219ec63754c78de652fc45e888710da16cc0fe8512a98b4c9412985590172070c16f85db0045530e0ba851e9523158454854c18466062aa5fc6f30e312ea60af8161175152d60af94b4a97b06e40f741319ef222e48f08497244904b6098812d044552ee2bb85790abe2cf2a5cc5770af22a42a5bc5770af215c459b54b58f725036119940ca967001c00880e2a96308c420187b5076a105a625cc4b14ee12f45334c4b8996130462554af881a06f411154ad837a0fb2a31c78d0d554b5e16e869128c52f0e9e992d7178652b425f8c4aa95b13245e1d3d31786529ea538c6c915f22bc36f548182c65202a55d48724cd50464178836a5af2f0c9e994a3047a4fe25e1c7c525ae50449e98bc317ba0c7460c4bc3897a300418e8bc2a9530b7405a80b1022950469f493d32822528aa53c4bd1899528ea518a77099229eaa52c1bd2669528e26584cd18d929661d18a58a9434cd4a4fc6c10dd552762c5823f264d526e0d9856926011f663ec84daa68716640b093430b65524ea4981c30691526602a8270a9274b0ca49834aa92f18149d954958e821dba956c34f255a1b2c2aa54938d921552a48c797255a0e6aa47c16d072d523642d8884a9170cf496354898ae608cca425487824e0d22a42d3b126fe1db2a41c429084e154aa40c6f7070d51fe009814ea8fb1b740a39026a8f7070c11148cf919e076aa3cc1a502a551de02a8611263951d61098556a8e71f5c447547180de09ac31582c8a8df026408b480382c2200aa36c23f28251d5e3ab82d707d950962069424a8d700f402e8022a8d3069429a546780ba0272a32c213022d518e33784b6a8c310ec25a545f837e) (q (ReplayFast.packedGroup 6 0x9dc40842ed85c60b94a938d7684ef1f9403b81071b8904860208ceb2a5a103c1768d452a9621f464a82e304ee329414182ad1b7232146de95410836183c02b8d91049a33343e984350a12048432f85d10bb2223414086b900263412090d52d1b7a321402b87d3086a14241268db9005a106c20781211b7a1f4c21984a1103a093420682e108ba11b46bb888d1b8202ac987833f0fa1048604f801100320a042e987d1024234169998dc8999b225c682445d881a0b846de8d7708661994250846d1b8109e6426880684ef094420793931a8a550413b8c8106a6322213bd5412a5a09dc13c8d9c88b710342078a5b067a295a13cc3531bbd09deaa082770822365213bcccd005a552c6a2887d0506325402b860f04ba106c13c824d08ba0c1c68f827701fe01dc3f087e708b62274375870d2635347e1d08795081e1e8c39e928b02f24cc438983531be509de126802d0506015c30795410836347c38695092662225c0bc81810fa610cc21a84a10a12116c37682771aae027c00c87d102aa4ccc0908d0c9aaf1e543ce877d081e49dc128821b042a008c06e81ed25b2139409a4277881e49dc128879d0f4e1ea4008801304ee037499985e3251e54a4338445b8c1e1f4c21984a1081e174c35885d905022234970801108b638546c04d1f8742086c3ce8795041a103c94586eb0dd206b42e9877d050207b4a92445d805a347c6bf80570c1e00b420d840f08ba1c3494586eb02f21ac403c87e10fce1f4c446889d0866116c31a84a10d3a355a22ec0570c1e00b420d840f2a124cc444b817903021f4c657843302aa128408d801900261f44140845d0ba211b46684d7f87421e5420787a30e7a338c94587132889347e02b860f005a103c68f931b0c6a1c34389928b02f201e43f087d30866128425f849708fe39046abc40f0dd6174c2ec8281002254e268fc057005a226c3f28e10999b55046668d989a03009c7084ccd86a6376a652c251081e4e4a13cc40f000e096c13c4c9590fa552c6a2952d2a4e329414182ad192a36e46fb8c8d00ae333444d87e51a0200940248079030233f2680cd7d1b721e9c3ca87a304d2383439e87131c121a9c34e82eb17c13336a968df70c1e0a0caa586350d3a382264acca5055a0a0ca968c951a3e00b46808ccd1b7a387402b807701fe037c0598dc108fa374a666d52d192a32941568d1f1a0200b41419527081e387c6bf8d5700f201f4027810105023334711c5c7260d355e3ca87a304d21cf471187131aae0b9c6ef4e1f8f2a1e8c02b953700ee387c134873c9c3f0cb41e08d569a0300b4a968ca5055a0a0c02480451c3a34040808caf19663332680c07700fa015c0c08d009c3b36f466080571c2132962078279000e329268fcd45190a347c1348d45009231d4aa083571901347e6a28c8504361e54106840f0f461cf465594fd1c3e39146a28d1f194a0a0c98d889b109210b42808c751c3a4a62722cd45006e31d4a118e1d8b9655141ac8c80994b103c9c2827a992b1f9c44e8d45192a009401680371a3e31d44288c8504d253f4153931a992b1f9c44e884b2a5a10b46528c9505060ab46828c95055a0a0c3f3889d1a8a3874a84870d043608342078e449c3b32541568d45043608342078e1d0e1a391694c8e1fa82a4a2a70ed52d192a0a0c31d869d1c3d32966a2952d04361e54106840f0f46171c301827b05020a0c156825f00261cf4682928b035a055c6528e45092e398c70e8e1e9c8b33346718e1d8e265422682cdd31b7a183c6d14ca584360834207928b035a07b46528e6309f6394a652c4930d3a395c389863a992b103c13c800701c921f672d954b1c0a54fc6c3824b2a5a38746a28ca500ae106c2078663192a5534141827904f621f400885d10c1236ac23e8e2d08da11bc2508433109e223c35c84931c8a151c7274c959c0a54b470e8d45194a015c12b840f0fc21f4c24b847d19b638b464a8ded04f63414aa083531b555536a968e1d1a8a329402b802d00f201dc07f954f19b60114249847d1c9e38b4aa680b31ba203740c081ed1a25553e6a28101194954fea9f8e2d08fa396aa93c40d081e0b6ca9382d8aa97552c70285f11cb55536128840f055a4e4aaa5c5e70bd638226a2c2af29ed0bb602082ed1a8a17b42f58d2c9a8b38142fc8d4485db01041768ceaaa930c945a355478f4e1e543565545881a103c0938350aa870584a5f92a7a54e061aa9bc05700f153f665587131909384608080769b43174c3764d398bb21b9a3f4c1010fa21fa40654cbd800e004c0aa4c7f881e53f2176c2ed2a8232f463f8d4506c636aa63fcd3918fe351a69cd5412a5a103c1b180391b3a36b4aa18279050654dc6484cbd9a5a0d8c6cc4c7f891234e243ec40d081e09e413d80131b410bb643e82ed18fd32ce02b818100f1326601b842d1c22210a176d52d081a103c6598d3d2a8234846d68039197a1744aa18279050654dc12c82e305da3262a9bc2832a6d550e65e85d100721034008805f05c232046ba82a32a6e0bb412c4cbd80721034207827b05020a0c008953704b20b8c1768cbcaa831034207953b86960d242e98d4180260a0269ec40d081e38346b18d98996710342078d9d1ac6388a63fc40d081e397c6b18daa90fb21f463f8e04993b02c41704c958ba2182497084a1086531fe72d84891c79) (ReplayFast.packedGroup 6 0x340c2428d370092564c24b8dfcab2718149d65591818208842d2820f0b46389c08a81052b19563e3088055052e09baac6ca6b14e6134c538558988fe382a95bc5ed256d3886710938f1add5616308860f2aef34749c78d329a0755dc2414ced8b4a169c308860f19da4e3c6814a618946040c5304483ab0a120cac4558b834a4d02ac4c48f1c4d384e2d285a70c22183c6b0938f1c25561e2d285a70c22183c6fccd5d271e37e2712c5a50b4e35cc9c78e24aaaf16942d19556ab0b38ac2428e549c3716942d386110c1e35a49c78e1aab071b04ac0c127069d55fe1c5881aaafb180c01f9298aaf7168c2d392e8aaf322dc4494e61aa3a168410782170b464ea4aa64e5d8d823482728c0590c2a10ca717c4e7267a004c2e9873694c316942d185a714be134c5304e07a6d21c7266ec12700920552400c86b100131660b082330f6614369d293b083e314347178e5d03e211f4703406180c21cda0f8c79b0f2616842d181f119ba3162723c79b0f2616842d18cdd8ef2163262cccdd1c8e07c47308e5d0a1a38bc3cd87930b4639443bb84f10a721d8462c47d9823e1f6266ec5a30b4a139c99e85cb2a5d07c62868e2f1cba1214a8e8cdc83a7030410782170b4604dc0e981f10a7213cc59855778182168410782170b465532abac5a50b46169c235846900321764276450d8b46169c28692e919b955ce1938c14aae3318c1938c0caadf0c3c56f556d8b42168c2c6556b8b46169c989c0bd0cde11c2572c6c1069d143672e84972ace381a253c10314291296286850b094e12949894ae395ca2b8a568c5a30b4e2b442698acc95cb130c5725569aa3a1de2ab3c5a30b4e11ac23480090b924eb2077c4c915a903b607680ef0fa1559645b871caac7180c98355618b4a168caa2555f873e0f42576c04b02a92b9e093815495132a245768ae30af62b9a576c5630ade2bb2570c6c10dd92b7e0248268959f16842d285a7159e2b7c2618ae0a9171e943c986ac905f1d1c417948aaabb342403e555b862a09baaacc5a50b461ac43598cd72aaf04a4276554b8b4a168caa55555824e4c52aa9c1792681554628084f719ca335caa7c6bf267955360f7858eaa9704a4273554588524bcaaa0c8430fae212c3f3860f00ae18d41988076aa7f333c9c78cb6aa732cdc2b08b30aa5b1d640e483ecaa5315dca93c71926d24ec2a8ac251049e0b0aa81c5990ae61b5c2d78a91a6d21c62544ca8915222a2aa7ec3c50739530e1548da2a79f081c9e754ab871649ac1a6544580b209ba749ce9306c60d9473d4e939cfe0de474954158e9a1542a03c66f08dd4e4e2f38d7f270b507c12c531d83520664111530f8b1a06fc2ca5277837e1562339c6730c69397e30780570865394e1c5827e9c971d3c3bc4e458c2252623efc7df1011390630786369c3f0e2c1a64e1d8cc24c7270ac0bb017a0fb2410c7092985205e16a81c507cd0ce613783391042205a708c04302ae383600c80e29b830a1412c4d4b8a8e4d1a69ecd150e3133c600c80de99bf11f466f4ce799ce11746788d9506c233e269cc09f05c133c6673845d19e134c61ad8d9899e30d6c1b98cf09a431cd43754d198e6a1ba268ac83d117d339e22e8d211a2a339c1ae8d289a2b11746988d291a4a34841af95131a9533be2e48d3899c74bc403c4caf8fbe212a22ec45d195e1034207948706961b046a58ce706ee34a2657ccaf2a2a0104124840d081e37246b18ce306920d2ca8180190d6217641708cef1a7a34647258d8d083613dc3318df306d2375c15c82bb1956345472f4cef9b9233bc1b8836b19f133be206840f06920d2c2ec801905c2540c6718d631b9201043ce87a70f2a370467a8cef05761de467c8d130d4e1d8c18a869d183d3706206840f06920d2c2ec801905c21ac4a818ce3195e37041bb8dda9b83140420d804104920ddc6da8d7905720aec3318c891bda3456458861126f1338e6b18e631b92382468a8cdf0a02338c1b88dd299fb0c1c6ad4ce388360104206840f0696540c2ec828305720aec6e08ca71cb6362402a88b10c220c54420929b04dd32be65785f50bde3822657cd3d0be2358c731445d88ba17e42f98e0888bb372467e845d19c633f46e4845d06f232ba22ec45d06f20dcc6b18df29bef004406f4d0d8016006406e445d881a103c1a595151a1a358c68c84f50bb23704677803900820a14172845c99c7358c6714ddf8912374a6b1c40d081e358a69ec33b1a793726206840f290d37062068c9c9b7b01dc6c0826e99fb0cec206840f290e34f41bc8cfc9b3b0c546be4d81865218d2263c60f00ae18d403b84c7086535fe307869b0c69355e3078cea9a8b01dc68fd32d0c6933ae3508634999b183c31a42ed8d7e4cca090c3ad172501066758041024209dc1768ccd081e4cac1588d1f1a96206c698cd2106a634a268fc36706aa55046ca4d058bb20b82666c2ed04ee33341b683552a8233c2666c40f26560adc10d820d056a06b41588d4b192b1cc494542ed84ee103c9958283056e0ac4a9682ed192a17d41b78d3118f2339c01681810a0254dc652d2f1085932561b78d2c85db103c99582b505620bb243ec03908bb501c12c433f805a10b4978807685db1b3c206840f295509de207932b056a36e4207932b056a0adc64282b11a4a00e4141861d0502013c2fc82ed04b2)))) (q (q (ReplayFast.packedGroup 6 0xdd4038cd111bc1014630786110c5a38941699587005a18342dd85bf0b42165c2d1850106ca10b4420884b108e21743f787e7114a0294ab08dbf00a2047c26c814909b607340d980530c5e1b7c3ae856f0b22386a028c6110c1e18b47128365014a55846df82d32b0e00b42dd8501085a210442e85bf0272136c0bf860f0c220b4cac3862d1c4a0ddc280813900a205ec2cb860d0b7e00b42dd842d108221741b280a52ac236fc26c851510de201443588430fae182c2e085c3036a14fc3e8889300e21c4440886990c7502962d285a71bc9014601685bb085a21042e085c300a21f4405280a71c2655ac6bd462d8c1e18445648bd919da1cd41699587005a18342dd85bf0b7a16842d285972a9e1ba429a8dbf0eba05e427b811f085a2104425884510ba1fbc3f388a109b2136c0a481b300a60a0c151862d18d6180c13182e30cfa2042029c07d00f208a4029805110021452564c60f0c2208742d287a10b4e18ac6838d9f1c4a2b2408c841318d60d54ab9938f073a2b3640d8d529593183c3088d0700de04dc9a581810c1e18446cf8e2505560b4cac3802d0b7617042e185a10b46169caa793411b7e1c3427b811f085a2b645668ad71082212c42180ed0fde1f9c3eb814900f218ec0d9856300a61ef456442d38c1e184422082d31a0e367c71286012ae60db49a48c6aaae7183c315811918d655be1b38de09b3f18ac1b783712a650b4e16984410c1e1844ab78e250e6a180437586c11b3e0d746f0556f8c1e55b61bb8de0aab316842d287350a690b4e30786110f4a1e6c3c9862b0232104c635954b17b2204472386a51b7e38943bb837505a5555e156930caa7f140427b8e252a9e36faa99c11918d54cfe6af8e198566017c7294deb83da163a6f2cd9f271e354a6dfc5a50b4e359c9c78e189b170abc99f4d858e6e013c03c4c938b4a169c649938f18f935a639e85349a2316942d3938f1ab1341e2d285a71b7e4e3c6aa4ceb8b4a169ca9f4ccfa5361f8265dc28b054631f265bc3751ab131ae2d285a72b0930ee6e783671bd5304605882dc97eb552c5ec8dcb06ce379a5ecc7352b1522ae455835506ce365a455cdb706b6364a29ec7e710a514ee9d484138826345a29cc38b069512962f6829d19d5104e0658cb10b46169c20984771a15104e9748d068233105420981191a2e547467f85a30b4e4ba423e8d068233391c08c44158232104c0f685a10b46163a209c119019632c472388ab199e14e4670954b19ae07c43d282210f26169410785970b46169c9d58adf0572331c353810f061e1a74ac6956b082610541928cd317fe303c608853d0a761292455c53919c2552c66b81f10f4a08843c985a5041e168c4558ce527560ae4353810f0d3a56341928c0f1812134c60848ab8b4e16949c78cb70bce552c66b84212ab22f645fa88ab18761b7c386958a98771d8c6634bf58c2209242f3888d04d2198465d956b19a52f6627a8441199514e66618411198d09a612585e72a6504663cd87930efa344406581f10f4a1e6c3c985a1042e168c08c8c3b18d609a418386a707da14e45ec86032b0654c46b48e551ade37c46c58daf062a0f6c5fa856117ed35a610b879b07da37946d48deb1b0a35a4701c69d07b60c545fc4de58b42168c3b38d591af60c5434e8c110ac2305a635ccd919c21d9c6634c3b843a1e84635839d0f26168c2d395570e7a180c40d8de50dda53fc2ec8469187637546f883531b5d30ee61d87671c0638ec2398e2a987737ac2498ddc84d301241348c3aaaaf14e43748bd89bcb31ac164853927562f62635cc3b0dd2180c37685d30d8214cc02487a9043a1e840aa8013254530ee29c8bd99cce39643b38df48a7314e43b087651be114e672a87631bd5046668880cb03e21e943cd8793042e1a9c08c8bd90a72336472a83070d3a37ac1f683f118752f662d1957318d514e65ec869d19c255ecaa5853897b316845ec4c15876a21460c387f78fee105a08cc7a50f261a9c02481f10f4209a408c873d10a21a747338dd50e260cbc5f2485190a216842d18c6b17b3157c63748519caa39646e7869d0e2631c208cc04904d22144a1182610bca17242e5860505060ae4aab81191caa39646b48e031946390c34e805509ea2f8c60f831f067d04662d085a30b4e11a45ec85390abe046229cce330a7239225eccbd918d60c8460a4d119a22345c0658cb10b46169c97484811a0d120ea3986328197032c2419567092e12446ff42d39bca0b4c6f5551b8db6318a169c76109e21a6c63140cb890607c406585eb2ace382a065c1f10906345c0658d492aea3924ab58d8b102203042d185a708d2197c2e495671c1600cc1698841085a13d4ab78e6685a7092c16982e32845340e18a833891af00640ab48118b4a169c308860f1c410f6600c814e85a7108440e888d05a61ae435983d91b5e560c73347eb80aa235a065c4830196559c3f58e55092a382a3f5c4970932380a065c1f12b32203c45088110fd60bdc01885ed0b42168c2d3846b0b1e1634234809f039a1d7432f80cb020a546c71f44838906340cace8e330f361e4cab687791cc25622acec1f10bda566440687d7053a1a742428e130c69566e093814eab3300c42f682f7053a0962acbc605269156362d285a32b1956562518e509a07340caca8e331a920124ac99588ab2b) (ReplayFast.packedGroup 6 0xa7464381391a4d09e62f580510c5609e408c8071193109e62f580510c560e9413c8c99082509e61dc849304f10ee62f58039085a212c4098c90874b18ac03884ef082609e461d804303da15bc45542798086349c6a181ed1a56055c1a981271a4506d60d181ed02a5027e315809f0232104c68e81b5196e35ca0dac21d0f422f646aa839d06aa2b3204fc0530c5601c404f8d5d0bd606d4216884b0fce118c6b982790d620ee41d2870d0dd6180c68e836d1aaa0b4c63e8cbb2a6d0e9604f8d5d0bd601c402983b904f2118c6b9862b036a10b442187d70b82359c2d285a32a120e9462984d718ad0e9610e87a10e6a35541ce83a50a662b0a1dcc4631ae601c4029809f1aba18ac0da85eb085a210c3eb817926821c3439a95090772355213cc071013e357431581b50bd610b442082791ac211f46b7446386ee356213cc053083a0144ab58d4f04d235ba04fc5c11ace140c0388053013e541463e8d650052559c6b082790bce35ba13cc057083a01442d285a30b4e128c4e28c3f1882397c26b8853109e0014231888e813f17046b3807100a6107402885a71ae617a43598d652ace358425189c5089e31f404f8e5f0cbe09e204fc02900a6015c2e08d670d6617a42818071083a01442d185a7138a397c6208853109e0014447809f08c611c46b045c18b4a168c21492f31aa6553c1b28d728a0716942d1811f023a359caa28d52836b00dc01c81191a3904f615985be80e304f403881b506e63774aa784f71bcd136626484bf16ed0b4e2d085a50e6a06ac29a41b580e204f40da83791c1d06d6038813d026e16942d1850126ae10a497984d880e304f431582d3036a01c469785011a9901c609b85a50b4601c42e0850126ae140c6b945c18b4a168c6ae8e010a070ab42739501267901c609b821d0b4a1e842d185031aba01c47004503826e08742d287a10b4614049ab8d7300e310a4979933d00e20e6c2e98d8a836b0b4c09e80532a9e380469f8d670bd600dc28181391b9604dc64f934b0369140eaa78603055a099c0228e49092e5542169c13d00a613dc27c8d2f1aba383c301813905a60ab423082670ba61356003827c85a70b4c2f38e0a88c3180c69042d3991e00a409b934b1b7606d69a082ab03021c34998413d827a172c99e86011c8e182a09ed4ff00a616942d19349036a495409e952f09cd04f609e8c9f09f23984656413d826e39a4ab3842b0442083c09e8cb51a6e34fc0888a611a7504f602b855b083a014412385ed05460514a9b93310fc21f9c3e9889d1cbe10d431a86f30f6e0de41b9836d027a1c643e888bd10ca140c26a888d08c2378a0dac2d30c1606d42798d3f193e38dc151802b00ae170403c8179030255646e545c18fc21f4c72f84a32ace38a20dac60b00a2350c6518e3b0bda0a8c01581b50fc21f9c3e9889d1cbe12fc31a41b59946015c0da85c100f1182e3058e5909f2390a305c4ff09e63932169c4230b4a168c979954f05a613fc2e1cd4d09b30d846d942d39a8639641b18da8836b373c65180a5805232ca038c7930b4216943d0934b1ad1014e305862d00a617ac2e1804d0bca4eb2029c62b0c1618b408c81b500a601c4052953f0b85029608c8d5f026e324c3c985a10b4a1e842d18e172916555c683934b030214d4567873d2a9e36fc2698ae315a101c6305862d2b2e170c20d81b5192622c442187d700a216842d280710a6a1c34154931a80e3106c0da8c931162212c3f780531abe18ac305862d02320294014813702f24d2c0a482ad05a638941bb807085a718ac305862d0232180c133804519d6074403840538c56182c3168119036a324c1698dbf0842014c712860309b21ad4003804d0e6e170c2e988b110861f5c34c86ea8d6b182c316862b0232014c712860309b20b4c6df8421036a324c01493ad0b8622c442588430fce1f5c34c934102f2099c37582830ba6361234cc1b519260144386873526360aac68344d985a636fc27b869880a70b4c6df862b0c1618b408c84f905a636fc0da8c930552014a169c5a50b4638ba029c42505a618ac305862d023202940da8c930052165c21086b50e1a1c3c9a081790882170c4588841109621743f787e709b2136c0a481b300a51ad60da8c9300a218dc44d884911621a6622085c28c5b16942d395768c1706d464980510c16183601585ed29860be444e8813256d182e2d285a71c41170e2d285a71bf115be0938156814b047c08e856f1b7e1b2c05245c182f255622dfc38b079d06d62248de10c56357c0da81391a6616fc1b984128b7f0d6c1b380a52afe341a2b7c5a50b46046c08f84ed1b7d06d622481b485a716942d186b30d6a36fc97980a4836b0b4c6998d5f1c4a06d42e9862b0ade0b4c69983791c4915be209836306de0294683838b0ddd0b4e6af81b50b8e0abc9e041b580c2357c0da8d33055e4f6a0dac1b5014a0b4c68380612add06d60308d5f00be08743d0833b036a0e6c14041b580c2357c053c2b327b5014631586090c22183c0288c9300c206d408c841318d615bc05280a706c6341c5ec8e248adf1824308860f00a2324c03081b505a655cc68342d380c24cfa0dac6110c1e014464986091abe06d463581392ada38920dac36106da029470c8d0682730abca7d40a78c560d541ab953280a3183c308862b0c5a3894028811918d6)) (q (ReplayFast.packedGroup 6 0xb9c8824c53a3860bac87b478184a21e02620c233287130fe3cc9462987708cc9a14bf58bbe49b25bdc7af2a052dde2f394c295c708b4a6c4ad98f66522256bc58128f9236ea7b88da8ac708b42b14ad18bd64e82567c0f128512b360db94028b5f16642d748d58f7223523a2c1710e892b2601592b694c354747234a07852e3912380c16929f9138638084e0916308fca2f441b883622c24ffc7c124a5271615e93b4900300fc4004415826e10524a2c0f725d9244e2d1928e813f027c6b54911840e084c08a48a1863a0c8c49d4893808e4eea442c88505320a9c74f488f8a8e11ba437d25b02ad219601e81a302a9213e30b86190f55211e37a8386908b0b042ff82c89023161ca364801857a4bba3f7c1bf0aa9019603282228e8b09cc1ce4737854a2212388c23d01ea088a137c61104dd1c3e387836106f2450a387d01d06c63f1a35bc6b7229a0de47e546b786c60d8481546b5a7564bec2ff8c7e8d33169c07b82228cbf094421286270e91158e2b193b08c5b244448985e28c1b08ac11a823113fd182e305849308fa46da305d1a3090246722e0c66f017a162423745bf8d5a0b1434682808b2f405c8458379247514fe34885e28a7702ec2a6846e85bf02c416f450b8f221e643bb45038b4651ea26bc22b282d131e1d783ad15d50e963dc94be83a738d4ab58d8e827b1ee4119944329ad040e1bc83651a4501c609e80710206382a0a4c6c10dcd040e09e80711bfe04f403885a30b4e18ac08180cb199611dc9748dfc820704f41d280711a5e014c0a4803505f24e4a038c3a50292014c3d287930b42169c31581d300ae135c03880290206179c35284c71afe1a6c44d8c4518b61f942628076898f0144263410389ae074c3009505074a0524aa78e3f00e2014c110820f24aa044428184a32ace1e943c985a10c56334c714810314d2130c35695908a0701442d085a71cbe310c52e87d30206133c44b8cb50bda18d226bc62b0a75131e3068d3a894f14cc37541d38c5614ecaa79505193e18049d6804718e63984ab38ca303a6325a1d2d54f013e08842d0820f0b4e18ac08c813700e20e94a8295572696522c25384c7193e326c08b86a12b1a31142628c5a898f18ac08c81811b96371c110820f022e1a84083958c894f08841078adb022e10d619b8a06874b18ac08c8071029204f404f83a51b760da46ee43a58232118c1568045199604dc10782171bba07bc0e88af6829304f404f8149074a04e41548c8e874b0a0c9864279aa722cca0a4c13d029209e4315841317b20e9213cc13d00e209e414e951d1a5d09e613c82a3086a54141b98ddc84f3083c10b813703de08846978d2b196a54140e88c7b0222129c69d414985420aac697950518f504f63158279027a052415084c71a5632d41b480ca898f0aac04f862b09ae04620a4c13d013e18ac26381190292135e09c83691915131e09e82790c56131c0658cb506ce331a263c36d02ff0da46954149805a014c2f58071194a32ca09ec4c70c5605fc5ec8413023e01c439a813d050609e404f85bf006e17ac216884b0fde0a0c1dc813907ae05e40a484d70552322a26bc1d106ba32fa21ac373191505fe09e809f02fe349c09c82a9190d05fe14e813d84f217ac315817f007204f466180cb00e210b442588132b3104f60bf803904f217ac04f862b0e6a2f642098071085a212c4098361086a566465f813d18e510d60bf80390bd6014c3158bd9082601c4216884b1026014442187d70c6a096402b8331067d05fe13c80530bd6027c315817f196a046409c8071006e31cc216884b10861f9c3eb84d682ff027c31580cb00e205fc69384350272321a21ac0510bd618ac065802f085a210c3eb86370e1a04dc037934b268105fe02980510bd618ac065802f00e210b442187d70c6e18d43db884b0fce210442e87d3098e047c36785970a060b4c63d80571cbe54dc21a833f0d0a05ec0bf850b297e03ac45988bf100a224429f86b709b5140e02980510bd618ac065802f00e210b442187d70c6e18d442084c7023e1b3c04f841d055a140c3db85a50b2e169c5ba8b7b0d0a142cabc94be8a07217435b84db0e8a251444644d780a218dc38695532a6d131e13c80530bd6553c367809f00a218ac66b80cb005e01c421688411096210c3e987e710261f5c26384d70c6e18d43db95991a7e04e464f80572a6e10d4a6b94bf10ce22ca26bd54f09ae0a7469f44d782720aa464f44c78c56032c01780530bd601c4216884b0fce027c26382a1055634fc09c8c9e898f00bc6598c9f06da04e469f427980a609e426b80370bd601c421688430fae553c04f8051098e327c09c8d3f094a38da263c5eb085a210c3eb884b0fce21043e982a9098e38da26bc62b0232104caa58bf51a7d09e6315827909ae140c2098bd91a9237541b38df08a07135c13c8503053a3522281c05300a217ac01b8071085a210c3eb86370e1a212c409809f1a9209641b683612a8237546d7813d1951135e13c80530bd6027c315811900e200dc216884b0fce011423186030272099c1418ca919663752231c60309ad09e604f827908c6180c02284d7855a099a231c2790c562f6420980370bd601c421688430fae1cd41dc85eb013e01441c583cf0506368a1dcc3b91a460dcc6cb43b986c20d74695427984f20a9c1d2c09f0552) (q (ReplayFast.packedGroup 6 0x41a42fe8d1c84bf1e643c887790bfe359c12f8cbb05fa0bac87c82ff05be3d7a65dc7990f221de46698cbb1a76334a6a4d3690b65334e2ff91d119a60c9c33b8ba485bf17246a482de9acf17fc6b382ff05fa4c247af4d6799da34de19a867716b134d686e828f1e151b4e13086d30bf6180c84e46d384c21b4c69a8d370ca6427269bc7990f221de42e485ff1a6e0bec1738f911822442269bcd3b197534d613086d30b92324c1738d371a6a32ca69bc2fb0bfe4c247c84c93992633b65aa83231741324e19a8327168d1b4e8e785ff20d509862e48261192633b417e82eb1a6e180c3694d379926098467687990f221de4315879f0f221cf417e869d063a307464d8c1e99db1a742e48d370c02180c6b3905320aa357c63f82dd017a02c46764d678c0618ac1538b5505960ed455980951ac328f46aec325174134de34e87910c561e643cf87790e7a2f8c5f08c9b08221d8c65d905e99371b641db9160992717246498d37192609841ff862b0f3e1e4439e91d322be1c4c197831d1839324e1308c9320d6104482e4c938f2218ac3cf86030e7a324c65d86a1193534ee19384031749326e8c2836b24812ef620183f11779324e8e9915f0e262f84258c3271745120e5ac83f7169509862e482611926120c17e82eb09621b4e6598c11207912c66498261090617243cc860504be1b4c25847df9eb211f47ab46d385fa0bfc69d8c9b09123d5a258c2eb05fa0bfc2e484b109123572258d0f105be3d5a241c69d0c56172424187df0962180464882c50da6328e6758ca29a8733b483784851e4533b624b847d1e4933ae24484911e45328e83884971e4d31fe3cc94ad08022c32369c799007634ea258c7df0c5617243cc87910ef2181c5f186d30ec61e6484884770922421c7958e15008e4b842588d068fbf1f7c3008d5f1a391f7e3cc87910ef22f8c63f86d399d641b2241c69d12de25cc14185c90bca1e643c886050c060ab415c8cbb0ef22f8c33a848319da1b4c70a846d0fbe12c625892d68da71a743cc87910ef2328c5f14483a35242e436986d90c22120a676c67508fa42ec76c91bb0c221b4ca398b76994717242f287df05be4c9443cc87925be12248ce47df8cea1a744b789730fbe12246768ed721e2184402a81071a051f7e76d90bd238a43dc02a86110da60c543ef826e992717246518c931a6f180c69b906a9927328c130862b0b92324c8358cb30c0e0b9c8208d4305bd324e6b08c9291b7236c8d34d618f320ffc12f86050b92469c8e1848b1a763d82649c5c91aba0ae43028283074217241ff91a7253e3b7c649810721f60c546994d5d98a60b7c64d4ca384c218ac3cc8ca31aba180483c8d6119220b14847848b0132024c7948d071acb02c406f4c918b9617242e38c91071635066a0834c9ac3328c8358d531abf0fc45dd4d5d84c2328c85087990f221de46a98cd29aab0c9c5804d538d42423a6a1c799008e34ea669cceb17c5328e14187990f22181430182ad0572097c3bc8cd319761a8486a8ca31a852f9636e86db17c9353e902922d08fe3e526a4c5c90f3234ea651c5c90bca490477e91ef00aa34ec7c381130202328c5204d438b9649041af83772282560480d4d3b9822341a690c12b0699341e1f694ad038a038a669c7990f22180c3bc82b90c0a0a0c1d085e5234e4a7c8e98edf00aa470c350810717c6328e36e833e99270b7c99288db9ec211fc8dc426184c2328c34e8d0705220aa446d82fd05d640c4649903c91b717242e38d2111b61804669848920664f6c74c4cd387e22eec669903491b71e643d287910ef22f8c63f876320763a8c46d8c909a43171c81893db1d2d341e3cc87911a0e2d543bc82fd0c023476830848920c9328e1308d1d0d4234846514d3799660b9c69acc11208134ce01680552b1e333c03b4d2184c241ac17390410b9230446594d1d84c2423a63ec23d03dd09863cc87910c0a180c3bc82610d4231f468382910552122468e82fd17c631fc3b18cd3219934762e384891dae4f6c85c4d079a422d5263ec2610d4231f4683829107fe1e643c886030ef232a468e4d0787fe2d5263ec6a11952180c30285e5234e474c7f680370a02341c21690c1108618441488d3484c31e643c886030ef2181463e869d04c20bf46888be318fe0a443b18cd3219a125c9848f3684c331f434e87990f22180c3bc826105fe348414890bd19264c2479f4d218cf62e42130c69d16aa0a4415490bd1952180c669835104c200fc7708e8306ca3afa63ecc7d07fe470a68ecc7f19a6437c1bb8fb298fb1e643c886030ef2470c68882a90c5631f496a8eb498fb1e643c886030ef234446498cd306a231f2688c40316b1341e6548fed0c06474c669835106ca447a676d0c319d71b745e54ca396aa0a441548ca32071334e2e585c90f32324c64883ed071604bc1a64cbb8f321e443018779196f100c5f14cb399660bf417d8f2899673c8417f906a992717242e38c92995301241304ca38b8e4f6c7504c9f80aa2104425884325361f9c3eb8dbc9937326c17e82fb1f0d326e7ad82ff238532663cc8e1505ba0fa2649c27d00220b72648c799190f0fa41f580b905b9236e1c588da98fb31f434e8c7f97c60fdc5dd4c7da28244141ed8335177531ae0a388d886a3172c2e3838b1ca6004c1a84c57837204d2629cc5305fa) (ReplayFast.packedGroup 6 0xcec366471b8e3e1e1438d55ab8d9e1de2442c737110956a61918b98ab4f55445a95577947e0c945d148b5916a28ea770d5771dc156863d995a0ab4b0fdc3a186d70ed9568e07e822295231ee436d8571152156762d4959cab4315dc2d5559f812e044a5e6c6db179956762658a3684bf556412f5599816a0b72ac8c3231ad62d4aac6d58d063a0cac5b4558d974a0c8c5ac558b846615c428094f0ab132efc5dc8bd510b32b3442c8aceab0f1564108851eaaef0be4abb55858db21b746055577a20a0b9484747718f5e1dc438f45bf822616fcabb8007002208f4071557f863a0cac5b15579880e0f0497f5577822e03d42df4de587823792abac32b063a2a52ab9c32b063a2d9aab7c4031ad555b660882dd016a043aab3cb5706462e8aab2c29d050a3aca93dc7af2962100c36c927a95232a442d5555186462e7aaa4d55106465522aaeca9306462a92aacc64b0d51554e3d78577046654a6a4287872a5155465a984bd16994e469ed9390aa932e5c25e8b9eaa830a741489034aa7f2d4c5bd8b4ea6970aa4147829b206d4a263d786d726953c2e9448f0aaa7319343544b7b84662dec36b878715b154de18e8a02aa6705040ee552f8b124f42a8dc325172d540e1928ba4aa030c9455248b5864a2e7a3b8c8b50ee128de51b84bd14754a9e9538718905f1bd42cd882ea9ff1ee42d954fd9106218c28254f1a74a16b2518d4f129fa0cac1918a30a9fb53c450f831d144153c6199832d2a9153660ba839ea99f025c9a154cb82c6144aa45c3751eb5500609f81451669334e09f8cd2a5c708cc2d988810ff604fc6e78c41040204040ea509fa5c64ec2751c2a905363a8a35bc6b71d475004a45909e8e1f1c3c8488f9f06ca412a0fdc1fb1d45530e7c287131f11522e1b28379209d3a4e4268e92a9131ecc2b993b0985f0f041d68c2ea8fb08f434c547ba572062aa39c57b081235aaa31c3af1acd510e10088d88fc7510c154829d1d351f5603b87e30fa9517e2ab855103864ccaa22c55b0ef5510e846829b1df550e61ff8d9e95132a2475f48b5915a22d2a14c233299d505e3de85b2a8071ef42d554018d6e3e929e1c5850aad4eee2008b02a76b10046cf528f954a0c9c5594c91865e0c7455e425f84be324c6b6809919220b9417c82f50b924a3c089537d9a6e3332979d25b02ed0f8e1f18222992335b4649809925e6097c12b8653058a0b2c04c8d6f17b60e842e485c70f321e4464886951ad603dc2ad81170efa08f45f1857b16194d2e2be8770a69315dc5e752f39ada324c19380991ade2e7c12f8d6d19260c9c12b80990ca60b2c1d08653013217242e387990d2a03dc08981171822081c11e8b0125e61004932534381ee4e6299fc02b2ab91fde118813f08021fdc0c452c5825e088a93dd2c5106d3d3693d8f531e9611f47a651938ece1d8c8c94c919922357a99ec4011ad54cc61938b9ea65b07240e084eaa5e708e46b483f507da2e5296bc02b1592015c95d52c9912e4a6c74952c18b92171c34a52b782ea0e7265dce6919754a7e17c82e521f54a3e60890faa4db1e643c8877c9adb39a465d8d60901f35b440747ed846e16cc084c7ed02113a4e30a9444919f06cc4679494992740e464941fb84ae3a4c74783611d8d07760ee81fb03bd07f601a8258831b156c3be4189831a07f40c45253828e4df28e8c20103b146de153828d206d39a61978e68a1bb4a148c2869d23052de65bc84bd17113c8e152828d1d213c2e7858f22a10f08c4a0050818166037a794d0791e5211fc8424ceb99d641e42458f28a077423c17f8f26a0730cbc81c4d3b9a76421483c847b213140e6195831d16c93cde035827c9e573a441488e9e9e4b011c0714f23a0820ba47944f1f8c22563c40ac8150c693c2e17f82eb1e3d3a8e7498ea29bff1eec1188dfe94cb299425e8a749dc3423c175903e9db335ac62d4ebf9ad62ba2614c16102be30a2750c6d92a353a6618e8c169cb308cc72c4e69865a0c745274e598dea057c3dc85b3110639263fa8829116e211c0c383650e31391e3f080769c8b1a748f74e379c6e390e350869f205138de80d869d20310dfe0a286db06fd38be3d786d90e3138a63dc82330b6538962908bda9c4312f46f24e1b876e0e8c5d84e17995e2b42426c819109a4b026a9cd530d3e385a6a9cd5321393866297852d07a1385e34e908c9c2732ec04a8e0b864e2a92700c057067d37fea6594f1082d35be12285c90b8e35ba6fec0291d3137e620b9565107137961188d689b9f4e942d94dcb866e28026dfc6f50e3136f610081d49b53184431a4d9f847235a26c5c52d17b5361692d814e9aff08640874d6f822e03dc34a4d6ba7124b244ff4d698f824f0c4ff4d37a65a01da676c337147d2f365e786d9179932ee193833714611b4e19b8a4084c30aa475a425f84c2097c3694c7f9c0e16ca16fc09b0595097e12f85fb0c0641a417e8cbb0c0617ec834860120ee1e643c8840317c61df46af8c7f08022c342e082de99a705145834cbb84be17ec301869f21190b7e23e908284bf1e643c8877904be0b7c17e8cbb19da2f8c3b18cd299db1e643c8877904be0b7c67687631a6d359e37a871c9a7734ec83a848120dd34ee23e8493210134de17e87990f221de468ec327174933b665d8cd38ca6427a65dc2fd19da0bf469b42df84be))))) (q (q (q (ReplayFast.packedGroup 6 0x35445d9450b89060edc6b5855b0a152596346868b0f7208cc3d387990f4a1e7c4b086db028a550c4b3937125560954a6c896492cf10a4212882112cd357e258825f0f321e446aecbcb0ae235ac6af8779037a52825d5c4dd12252e9e5c98ba71756354625e8ace973b4bac072803f0225057624184ab076e2e743dc82330f321e44669815d2776057c37a8187254e1fd4367888328892c16582868b0f3225ec5198401124528ce3d387990f4a1e7c9b892ab04a609545194b9d89620edc12f8d510d1a1a2c255879902a6334c0ae8b0512f6258437586db17392c1620083f116090576669823301fe27fc41c883b0fea209445b87fd030e0624100815d00de044c06081d516022c1c19186db06fe4aec38d4d51961a100469ec5791ad5120e258848317b6321e9f495a6979f1b9c9334b4b86462d2a5cdd3e92b192dee1cd839902e209f24bdc343190d120e4bd8d5109622e6c34584ab0f320f443748bcd16f608f4a5493e9295a120a5bdc15319a63f7a241c2332b1a2dec2418bcf2b512deea9f8b7b2b512f3e36b85730b5e220c45b871b0c561aa24bdc4b117361a2c255825f0f322f3c9f484ab047a25ea5e7cbcd0dd20edc3dc8bcf02a6334c5de8b9d9fbe0f5c04c865902264c1c60882c507160fa25cdcbe317960f042018b7a946f086408b497b89561a349c8825f12f525664ac895726e128d610c811494672e741cf497b8a6a1a34345879f02ea0e7c12a9471104210949e59371087a112407983450046034c089495592f225ec2f144ab8962097c51888b52aee28044aa84ab147a1a3c1e08a35146628dc366471f878252c436c8d3c8d9b08cca7f9369173512aeabb8a01116a08cc51882830962097c33f8d5d0d1e546c07584c529fe21fc42b84ab0e3e3544366471f876e1c7c500d5011401255645a84b104be255451e8a3507a1073e3dc82330b3253fc6cf8dcf10fe073c3ee4a358d1e384c5088a351c15384e34784011c1756746f24a3587e21f5451a4955916a08cc1d08a31050612c412f867f1aba1a3ca8d80eb098a53fc43f88570956382c366c325046653fc44187b912aa254c5c9937128521b347494e0b87421c7e45a871f197612c46ae868f2a36131412f87d51bca0c946dfc3f117291f563458799037a52b41f5825305ba0d0c3ea471f89623574347871e99770c94580471f8f72100438f418380de060a5cdc7b927491f5600e93708e3f5674971440b8f5e102a258c4b10e3e14bc70544b18e3e382c29993312b8212c43de86db099236fc45e8b9b0e3e382c25887d51976090434b8c931c26097c0b481ad28460b2c31587150a52574a6dfc8870ae2500a5cdd5d9076e36fa3eac69719260e841e287190dea5762205c22d08151c7e38f852d173502a642b80f127fa509c3ee805701521f52732c5db0d292e6eae0933104661a5c6498e6509921ef42d988830fea32ec38f825f028a2e6c1d0946f030a01bc32d823d05964c1ca1193cf03dd2e6eae08145266208cc26487bd0b66220c3fa871f1736061a732cd55266257041da8e64a8df2e6c38f537b83620fe49804e658f7a1c7c3c28b9b82c2149c5cd4d1d846605142b9850c99334e8c9d84b9d84220fba38fccbb0d2e2e742e985d90d2a03dc649871f048a51ba38fc4b1076e12c499895db2bb208cc34b8c9319321324a7f8883116e32ec11e87b7173a174c2ec869501ee17842ef87a72b821c7c5cd81750d3206ec0dc8081022d326664c83b70961326625895db2bb235543db8cbb173a174c34b85d90d2a03dcae0937b2b8e0fe45cd95c3086e0d0c64c84b4973b56fc2588d512bb2576c99895ab27a612c4adf8d512bb2576c99895ab1a3a19dc12f86f50f6e19fc37295c10dae15f4add8e65249e22cc44885870e820c9c5ce55ab896256fc6a895d90dea057c6aa95dd1a3a089c3db87990f2257040a095ab254d577637a815f044e1edcae086d702824a9aaedc4c91cb157661938b92abaf187c22a55d582be1bd4ada4bcfabaa2f3c9bd8b0eabab08cc5bd840b160d2e5e1938b96aba71bcc5cd55d181320b22ae7c25104aa0e62a94d3690e35102e2059528ab9b089c9d8888311021fd43fd91d1a3a2061aa94c57b0db254a2adfd5bf09625704ae38b9aab97162c3be487390e62342ae3c7b7076e051436d82312a852e6e1938b9aab870c9c5ca55bfab7e148499855bf82ea32ec07f95bf050612c4ae084c92b864acc19d95c6ab93026416555c784661ef42d98883116e20941db95c5828a1b6c6208dcf0e360df40ae92baab8756fcae084b104be1bac0a286db19760e8414182330f7a03fc3cf85b31882373c441815d104a22dc38d869d25760df419d839f055a428295dc02b25762b22ae0c327173156fe34b8c92a6f708cc09f87850aea4d9c100937a8a7f1a4c29f4cbb8d2e32eaadec6db1fbd5116a2293b0ab771ebc36b8718ab73003c00e80e2ab6f0ed4428c23110a11b3645b86cd0d9e52faadac1450db64a9aad9c3a3276956c6a38882090a304fc2008850ab5f010c0a855ad8f321e443bc4d5187823542a5ad307022551c612a84290d96178a9d2d429296a51c46b34905920624142f1497792ea25dc2f1496192c2258c2f14ea39d4607ea366c6f702c61e643cf886b10521b323c2c23302824e949b3471f82c204f4a5f84f91b9d1b36289948109a2) (ReplayFast.packedGroup 6 0x132c25e8a2486572e64518837f012e02a418e832b06fe09045cc8bb7192655fc347868b16ba55b45d384bd1dc12ede297837e97571154294843e974f0904345956d0152097c9758ab6973302a49f48e6906fe14bc5cc4b9ba6760a025ccc0a9063a0cbc1bf809504824fa43cf8e991322264c5cd80a9065e0c749f48c1d06fe02545f6934317fe0ebc5cc4b9b878a05a41cd81ad024e045c089804329bd2e6625e943896930784071437f81520dfc648837f01524fa4aba4b17840e5192584c66725c12c1e02183d901c50dfe054831d16122e64054837f183a2c1c58d8b1716924f4c74c4b4998120f04118823d0ae216bc6b5888307e61fd45fc943b037a19a45a44b1786fe2c2460e80a9183e19ec11884072af220dc456928918112c4e1e08d3c960f0dfc5848c1d01523024444c7bb07822c1a3eac4bd0b590dfe3478b9901522e6c1bf8c010faa3064a748ba90ab616146058b1d1826050420280c908b207743fc887111121e0c1da8b068fab0ffc3478c01097a0ed46cf437f97362e640548ba717560ffc1e082310f76105c41c8835104a20b45898ba9180e22dc41287f50152097c0a289730db60dfc0c38beb0e320b94100878707c21f545fb4b138d161a3c0548b1316322c5412294e9295216142348b1708b205141bf815305ca3eea5d5c0a90d1e0ffc1e08d6b1c4215c45fe4ba98b1653a25d3c0a9174e1eec1e08227080a105c41d87fd175253a42ad858512b2050460280c927792ea61e087bb160e301a5d3c3c10152101469e4b9b81522e6c9f49572946b082451a4b9b973602a411883c12af220e445b86a90c56561438d4ba1865a54da5ccc0a91cd24fa45184b4b8aea53c25a4c7a70f4a0b7405880f30446043c0ad943e968f15e49dc4ae38af6427c5714b09865e02a2583c405028215fc4ac4b0582c21bcc1dd95b489bb1b5c26e4b0396060bf417390ee9607439c175915e96030bac81e4ab7a50e3cfa557c57911b12a0e1d886cc92e7057c37a8e4892df15d4ae64923a9fe1bcc703415d8cae1aa2054c0a902ba12c632a86a88287149c5d4413b8f663472054c15d0a6612c45598bcb124612c40ae852d17b6324c04c852717a6058454193e70962324c0ae852717a605842968bdb0f8208c41418ba10cfe2f041da80ff12e625bc25e85990b66373ca06887f0276050c0544a838f8208f458683b50f09248e2588d60890708ac200841682bb120c297815c89072abc491848292ab094412782c092472abc643892327d22aba491caaf15061b6c49187b90d1a1a3c12f8263076e255413d82392a9216cc44188b70e321c6c37a9541169125561db868f04be08e4aa48d6907e21f545a58b94924705745578a8304be2adc1db86db0f72248c4aa8b030dea1c6445e88870ae24e22491caad0db61a34345879f02d20f141cd95cf1602255449185e3160a1b048b04b018dd22c3c2009160956f0edc55b895506462c0255bcaf1168e15d4200959095074fa45414aaf8962097c5f08bdb179625545868be117961e643c883b7155a35745f14aad8ae655ba4aac57509570edc99e415d82ba12c455993e92ab905760ae84b1095505761db815d12aa2ab455b825f29d2162c3748bcd27d20f5c5574ab782ba25549e98a41142225ea556c4b115592abe8c391990912124423b91711eaa4ebc8be4aad979628449e98be29557174c2ec8694942308c43dd94f30afa100c38f88370f0e22b4991496d827e10044ac48738b3e2b343a3887292b3089c4ac841692cb32ec508495582ba0edc6698955160e1eec11886db2a861484584495592aa0f446698153076e10047e84955876e25540ae896d04be2aac1138cd329d2156c2c28aad0f762592556cbc70f762c140d99523082d2aae1138cd312da097c52087bb160a105c41c883b0fea1ff40c382010afe07624aac96d0d1a1a2c12f879912a92a0ead48b4e94832e641928a3892f7540c5204955876e054c66986e9179a3fbc7ef8bbd07a225ec201895492db12c458683c117961eec4b3c57f12cb08c42008851082e080441d87fd260125860a082310812160497f8959907220ec3fa87fd23a113760af86f5254d0576258815d15661a3c5558ab104722ad45528799155a13744ac8ab70ae212f42d7887f10ae509c56784572a5e2aba4acc2390ae616bc445883d076e53ca26ecaad15621ee45419367111620f41db840113fd0576258815d09572f84241d3e92acd057625584b104be120c0ae8bdb09ba2c2c5e4896b12da4dc411883c10f761b6c0a2954317a22eac4ac86bf12c257545d649619042111c35449598d1e2efc5ea8459179215943458469173e404c913917d03da4ecc1e88f7f23ce1f54245958889bb25ac4b6937107821eec1188401082e20ec3fe813f179221443fb949b040205840378bd5260207545e884dd0ab603049e792a08b7f15c4a93450ba93e0e6a0aec15d090612ac1db8d5f0a161a3c3dc823304be25642df94ff110621fc45b88572b5a1b3c35f871912261bd45d345bf8d1e097c3c895490cb20264a5a85be92b31a3434587b904662584aea89588a17120c0ae83b71abe1a3c12f89650a161afc4898bb70faa2ecc119896729fd2ede6f28bb3a7d25522285c48302ba0edc6af868f0f7208cc12f87990f22142c3ea90c70ef6156c9d8896790fe215c6df83f1176e)) (q (ReplayFast.packedGroup 6 0x14a42978a750f721d7c11b8a54a67b221c74cc18d2761347627092610ca63a6468e5323864e4c02985c32517d9290e1938a42a6034a2450c4a55981e1bcc38e88bd110e132c2d9475f84721ee42cc87910f3219fc52a8a49117a22cc37988871bf222449d8855b0ebe1df497152ff8992293a971ca53064e29f2955c7fd03b94a261159288a553284c521822b0dea4a22953ca4f14261efc943c13f10a208040ea5259981e29269538a4894eb496453a4c0f864a303a63fc7b904664aa4379810718fd496619b9258981f0cdc6074a75a50e29d2953c32714e149661928c16983b4a9c92c832518394a9e92c8a7a9a13342403c4a03a54e0cdc1938a029acf120c50c4a558e3a359c3798a54a54f282c1928abca51310046fc5287864e29328e8c00d0036037274cc3d10f221e9c3d28799109e1e7c1298669016239942f183431e7e084474c517d800e5492270c09909c145563cc879f2b0d3d468c38fd706ee455a467c409119d2a1e1d78a8695830ebc5604909875e24224d3c3ad134d0ce602c83389adf1e9c3d2812b258935863cc87912b95334e8ca8f51092e45b2617c24501ee0452613c7bf082d2fde05c8e6497a31a7c9264b3b8f76105a544c42517ed23568a1835b212120be832911706c64712349c12902a113869f4882f06561e642708cd30226023451b8b1701ae033c34982cb2a2a0b24709825d060e0fb4609915722be23545e6915491ab1e7c46a874517ea0e6c29f8021069d23565cd843b2b2e1152349c3a10656044c06780d727d213846b78b17146e334c41787990f3e0f44750917d23a209741568c2707da1a4caaa92cd15562f345e8855911aa1eec54485911ac2110428f8c2f167635aa6b0d4011ac147460898b17019e0f44750830aa2fb1e648bbc3ed182543be3bc86c111a9334e27093e9105e334c70990dc9adf2c5c51b81130f4e09146b78521022e1a6492a80f508aa3eee30f843e99a7334c270926519a61384770d1c30d3a4702669c32b09c2044c58b80cf105e0f4475080d7146e4fa43cf830b04ba0ab46138693155623545ea46938d261a4407b8ee100da2fdc6694ea1860e3cfc1c582c49c43035c1874c318f321e44615c6eb0ef1306e1938c1a964351047108e6491ab1e643c884610ef115ee2bd86a10d3a3bf22bdcefb0d3e3c22270c32b0226033c27082b10af63994185457ba7d2111c5fb84e1056a094458b8a3702260cac3cc87910f3e23545cd80130af61de499a8b1d8d820d322bdc79f0656044c51b84e104a20ad49f4844717ee235406b862b105e2f542bd48d58e8a0e6c1a093f68af709ac195811301ae4a2c5cd80f5022e09147dd8ea1163a30ac46a8d6b164215ec6184fbba51635748ab4bf7884e2fdc65dc0f709691386195811301ae2c5c51b8447089a194c3c887a70f4a1e6442793e9105e1e7c8638fbb049e0aec183839d07da4a2c2708265197643bc34f8c1322ab11dc8aa50efa2de11cc8bd44e1865603dc9fc84b5048a109c9fb853f09c214d27ddc32b0f221e9c3d28799109e4fa47dd8b4297a3529c5e84b2d897e2cb26fcc7bb1bf1431e07a806c9f770b041958113146e111c32987910f4e1e943cc884f105e1e7c34880f7096a01b421383d119a60e7a79fc79907d63992770c61f084a1a4421d8cd29d7f183c5bb4e13876e384a638c05718cb00ac95e4c2f957631946368b3e957f30bc55f83af158d2f1e0338b9a967715e42af8b3a963b2f1c58e947318e130ae6ff8c2a9d432aeca5c8ebe9d330ad4aaf4e93a2aa457c23e91509ccb19a41704e49847a035c0874e2180320d3a6bfc2091afd384e1da8abf957e2bba705c0150022001c139929300d9381e1ae91129bcb45847e8836522192afe1938abe9ac33f847f2847b1fd1357e804901b08fa3fd255dcae9064e2aea69ec74517e9334e12a85e3068a4fda595c3f10802100c5954a37841228da636c16110a1309e1e882ad073d181e12e86069833094c127830c83bf1004241944b03bd300618783eb05c12ede0938c6c905f533c29793e91a7a20bc464d4a7064e30642618c00905f533c3c8852f27d20cac0898d3d0482045c07a879f01aa033c5fb87a70f4a1e645db884f0d2a177410c94df119219a43158213179a14a406b867f0f76334c58c8c2726ee04a4093855907de0edc200882f1abb1a7c8af4c278f760e842418839116e518c38e86f3184d334ea67879127d20cac0898d3d0482045c06a8bf70f4e1e943cc8bb7109e1a542ee821929be19a432982131556035c6699377024e1bac1f787790992304c1db8ea122c123261e293f1068223249bb4d3da7d2533c5fb832b022603541208bb7022e1e443d387a50f32213c34a85dd29be08643348653155634749bb81270dd6444268ec32b19a70aec1854bb7a99e090408b80f5176e565caeb8baa96871a54334830a963b2c741938b4296332cfc1938b1898db31b4a6f4cbba30a459c64dc47d22ed321e2018c9a83ab08ac200848328960752636c5df0699319e20083f11621304e20083f116512fde2ea8e6497ab2f54193840108062c7a5eac40108062d125dbc7a70f321e943c88bb697371e9c3cc87a50f222e6a5e8cd9f18d92f36333846c978f31b41938c18905f30ac633882f186d2ede16582c5078a2e6a5d3c6c126152e662bd84aa944b02bc056822286ff) (q (ReplayFast.packedGroup 6 0xcec3be82330ab64ec4535888310fe1b6c0a287f5104a22dc40f871b03120df40c385ed04061fac18d46cd89c20cac4b38c1d141a1b34501823309923a82366ca030f760b8c1418799037a0fac19d84c9046653fc44188b7104a5714366471f89c2259c60e8a03031a28345258a7525c61b643dd88b10e3e29cca5884030e8220dc456876d0ace29aa38fc18d12ce138460e8a0d149629d445892e30e3e49a41fd92e314921b6433b856b0ee21a848e1471f831a259c270832b183a28345258a75116208fc501871f14864b8c36c8799037a52b416a83eb03de19a41a086e902aa11bc02586771a9d292e9918a0294930c9c525471fa5c61eec37a871e92cf35a42708a03183a259c1dd87bb064a2c6c3fb8101149135a619b89669acf16049e3496789c2280c60e87bb141a359c50c896714d5359e2708a151406283460e87bb064e259c5234bed8cee1dba52ac4370a3d290e9858a42917700ec06e41df827e077a3f6c56510e51a8e165838f058906369f4818d09c229540c684e10fda307453a8a0327a61a8c7098bec8d471fb43c884e1031a29d4351823f0b72156c9e98a03183a4b8c50688bb0d3e49ea624c4c11891358655592c10dd531fe36c87af046a0edca798d15297d1a8e27086a3031a2952351c18d09c21fb453a8d6109c2280c3518c21983a0eec5f646a389c2280c5068c1d25c61a8c45dca1114d51a8e60e92e30db21eec33f86a30d3a1ba492048a786e64072351c6d90e3622ec45386770d451fb62708c1d0fda280c0608a4987761eec94348b3916638ba428c325183d1fb62708c1d0182283450187bb254e1834428475f94d61b361938a468b7f02c418545b3846e53fa255cfd1221a0d8482944838a3e14d20c6cc2118fe1ee43af80c109c20cac3d387a5031a49842df9515090616cc06c80d1047612ac94884cb00de021401187ed03724f922d9c483099631fc1db832b0ebe16fc0c6809b059609742418c7f0f3e35a4366930b2b5a527c9f844838ebe16fc270818d24c20cac241809b09570364a8a80d125221e9c3d28a48890731fc1db875f0b7e138463f8483250a12ac50c448389c208e463f87b90b66222c41e8d6709c208e463f87b9090616ca2dfc18d18fe0e841e285bf261635a637a82370f72132c2d98883116e1c6436d8991866e239e1928c088d9b08dc95445bf831a31fc27086cd078a290c37a83a10f724bfc11c832714d61b6c2df44ab8af212aa366c18d18fe13841e28a430dea0e843668a9114d51b363dc86cd117a221c11c94168d9b0f1452186f5074238bc38c86cf2b5a4b8a241c88b107a120a0c6cc7f0ebe1384195879f14064984119818d2a2a239c1dd899101b2034426586cd26161d14949802307360d04590c337064a35a41f88bf893230eec3dc80c1250d239e3af818d2a2a13849308a0318fe0cac3cf88e701b20344506932313221d1469e929307362c84185825d18613a866b483f11b7b49a452d499189c231fc3af82330f72290c37a815f0d9a56d49428a6a91cf1384501823318fe1ee40608a0d1b7906362708a0304660cac980818d09961d7c93083d101a203641d08799066e0c946b4899107e22fe40de94ad07d63a840449440831b0cac98084e1140631fc3af83d10f320e8499192610f22239c1f8818d1ad5239e06880d90f4e1e643d2879111ce23e49a18a5a91cf034406c87a70f321e943c8832724d2239c9a1c1bd295a3cfc75094410efa07ac02e533d915a1da2991d2e30db2100caa95301874231fc2708a030f7203049809287866e0c949438b1aa6170cdc985530189c2030463f83a1140608cc3dc8dbda54e21461938d67143220ec09f885108021ff46de52a997aa35a2524ca4926720b2400987809cb34d0c47e4bc78f4e1e945e3939b050135be3548c1c98ff138460e8c218ebe1aa2607cc9d0615042608485b092e70c9461048bf824e56ba3afc4e10cb230741db86590ebe138460e88bf12e629562978a7492e708dc32c862b0996248c2948c0e92471ee449148bf8656138452a8659183a1d7c45f92610ca61e7c4b995cf0e8a31fc06c80d1047e34f494980230a7e0e6c07e8d6e98ff280c5a18337064a2c6c200813f1fa12fb619b83251812284460f4973940625cc60e4b439a1a56ba4b9c22f066e0c943dd8bed0dea057cada8c08917f19643158a0314ea31fc60786530c2e1e7c5a18337064a2fb42658e588ebf138432c8c1d076e138432c8c1d14aa18ac19589730a5e29d4294809b24c21e7c92c875f2b9e1d140b488bf14930344a079338917f1eec379871d117e20f49808483890628561938a1292e725cc2708659140618ac50a85211491285660e87bb0de608c438f9289160a4b8c6b08a1492e7138432c8a7509c219645018c1d12e6295419586590f76194c30b862b0f3e4aa43798a4916874adc95982b116861a4421b95b0a55308cc3cc87910e3a1c7c45e933d25c525ce27086591406138432c8c1d12e629d43158a430dea1eec38f92e31ac24c8c95449738cb21eec4b94e9988a60b024b9c2330f321e4452186f512e61c7c4418e9925c54ee609984ea941b0ed41db8a0c97df0e8c5f74a59876e29626fcc6f5075e37e2521ca4314ad295632c8a5494df1b6436d8a6ea74b100c2008a1ca6870c944ca4d1d864a241a52ac3a10c56138460e8d1d078a) (ReplayFast.packedGroup 6 0x190c32787488eef1f0c3bb534b8d1e1f1411e93d8a64703dc9eb894480fb138c2ac407b80fa000403d47f7876a1fda5b2d32316ca0c94515475f93221d7a311c6230f554d0e1d48a42a6470cdc1938a20a1670a1414c90b2a62f1b742b391cc9f4305a40d64bb58d7e139241aca7b065a2f821efc3ff07e22ed20c6cfa12405059612a816502d206321c3c839106a20a441683df070d4c2e3cc878d0d4d4c0631f864b0e914bfe060830e8c93192431e8748a5f305a41eb464d8c8219343a4407180e207c296fc0570d3a179c154937c98472bcc1938afc95eb0fdc57a4c17982e308a95bc28d054e42fa954c28d054e434a434c55d10d11a563348694a03f17e480f4d4983da3522953c74d27854a1e3a6952e9ec71c2495b4f378c4e3cda23cd2df08f2122424884771ec5494e929927ba4f612242488f4aa4f73d3c24b9166a4a746148b7848b1ea5492623b9164a3cb114c354518d93ca27b426989da9efb199c23444799efa11e424591e49efb3db42398f7c96f32de47d0516980be3a8262ac56d0af23152886cbf307ea2c527d0d24909ee40aa5bcc4f50a022de414590209ad32de46b48fa896f313d42808fa089b313645bc50ef86460cd46044bff86462ffa868c3bf15d5433e12292f8a13b1164269900aa12b188413d4c1786460cd460b507f8cd20c3a839ca9f064e2a524acc14112b12d2e1168141169540ee129824f061540de18a8d329e574a449ba4ed1a696559479546958c421a52759cb5f064e2e0274fc73b08a93a467e98fdf09ea3f62717d0371c5e3a7c74882951d2938be71782a1050e3aca717ce2f1da140de81d82ab05260a7c81b503ba07640bc14b905aa0770a8c14490b29de73bc423984891de5407e2f885eb21393de6239848921093c062f685f30bf24802773c47321a13a86310827c9d13423c23e907e9c5f0a2c7534d33852e34ca706ce0d0a0213dc8c64e0da2e213e48b44dbd9b7a3a1474484f51d1d36f66de850109ee3c026deceef09f23b9a6b4c4f72129352602186929a2b002c7064c3da0e63e7427c907a98630c745ae4c2397120c9c5b14c21815e038a5fbc69125a632ea132c4ad04c92eee02b8055219d2ee636593b8973300d47424b298be24bda543d03b05f23e1c17b903a94972a1c52542ef9f0e470c177910496472c8c58683f316512a1e1e08a8692cf003400d80e2898f131c4b383c11589207e484881e968f407c27a8ff892130f044844b2784a2093c1634b2196422c9c1f98b0a964710141fa8bba964310141fa8bb8959708e4118822b151529fe53f83f708122c9a53fcc3907ea2d02525cb23075a2a3a524c0990581269e1f88c3c92e703641894967898e30b2473cacb075a308a19cc615067122e626494a6903f269c48d47718db21b6c1928c0c89c3096c04882ca88171dc4a7943a58aee16c20b5d3e902d508be3dc8d49074906361a685df252105ae117852f09c21e441178c1d031a0cac3cc8a750f7222e411b840b103e239c11d87790efa0c3c26586cf0ab620ac2d8816b02d2220c92c8a43116e0ea41d248e789c2307445c840b14ea0c9419b8c1317f22c6c0d892531811207e53a881f10a120ae3d387a50cd20b845fb80b504451e2e37a83a9067a1e2c4158831108f211c1efc20107bd207e11b8325066e100c5fc874311623022205c22f09c24984195818d1832239c2058313061e096c12e82d5103e30c43cc87910ef21e9c3d286c107d6081c10981c110de008c042934e903f0cac0c68c1909c21e44117926111ce102c18782d50626096c948866904ba1e643bc92570572259c1f582130382008c036861f103d259e3c8879921dd239e3cc87a50f3e08ec0de94ad03de0fac16a814d0296503c9488973295d102e2708c1d14ea22e44288325066e0edc2058b1a90a30cdc42848b989c21e441178a75031a0cac3d387990f4a239c4b392e3117208ec3be8313061e170433482e117ee565c05a9359044605a40c88a591e9922e62708c1d1b7a22e41fc81b124a61d7a4b3c4e114ea30746de874307f608e4458875e91cf13841178a7524c20cac0c68c190f4e1e643d2879f11ce4b8c4b3823b037a52b40f783eb05aa05340a59291281e088c4b9c06301f61c04555834c92cf307453a8b991171239e2708791045e30743dc92610656063460c87990f3e1de43be8313061e1b3c2ad825b04724ec444188b712ce239c9f887452881239e60e8a5911cd259e1d083c511cf1c6437a8a429173285450c4825846e2092458c6d70ae6521224acf79026222e424c849523c91f56567948d0fa91c6e36c871b296120960628b46903f178c3c887990efa1b04a2d858e8e37345438d47719a2a38ba38fd3171e9e0404766422fa7d208ba1bec97314fd0c6e966882086130164138422f831a138419587a70f4a259c60e8a0306361c7c1178a75047e52742c581f724ea07d492d8308845f08bc26583bb164208bc26594ff110620943cc81bd07d60cec19b88e707761b6c0a2837d04ae0c4a38fc31b09c2308450146cd84b60c4a18dc32b12ce0634270871f063629d411f949d0b1607d40fb81b906132fdc0aa825b06110c6e4b3871f09c21e445068a03031a1e6411986cd0636296c75083f11ad6156c247848703ee1dec9d48f5686370cac5278791183a1eec17187990cfe06f4a5683eb059a)))) (q (q (ReplayFast.packedGroup 6 0x2a32631cb3518b651cc6315247a87a08f41118115019a4a4a837d06f20f211cc842506f891211dc837523194320c9458d50778dee0584a3d93f284df0e8c137501fa48e12249184f019e02407c83c85e720ed3b8637086e30bc5391677086a11c893b868f6869f240133b61228114906b20d41978cec958f499477042d1972251cc611426f876a2b1a001c2eb062a198c137800305a13dae15c94fa9e5f12447974e099c123e447048f6b1f0944ee244913aa28b4b7c5014f6b9c1212247b5513b88ee478a827c6ff073d291e1918333148d3e967d2835d209d40ce89d9033052241da89dc29d050a4322527c33506460ccc527513581ee03cc2365133a16640bc148905aa25f1f1435650b3853a42ca896c291216144ae06883d88b7f16fc1895049860e30426dcc315172b0f6c5ca4d4b81ee1a3c25b48538e12536233ccdb920f519ce2a38bb88a9710dca5440c38186125c24891228607009c8a242478cd6152c23740c390a610740618491090a126489e8fc722664ecc9d495210bca172c3029143227e352c825860f2276091c18186b3089e3b041518ac90cf2203444687d70ce5214e24884412259030e24884850932214c0058019275a172406184d12afd214eabc95730922121424c8853018755ccacb802f092255d4220904b227644b412383031592108408f805725ae202c06187d090a7565c999851710a644f4ab7844d2269214e2f393330a12214cab7912f2099214e2f3904910a644aa897d12f10a70a8c429950aaaf355ccacb85d90b964eb40049578aaff44f4899888f227555e624884852aea412c8998303159211b4220880b094244b43e98e5eaaeb113489f55738922113c760556f8a8e13aaab6c36306ea0de47e15565aaca559e1b08373224155967f7835b1f9d51be8e6850123454e6e37f939aa89b06c41fe81daa8570c6c95953258b92176437652d785464b5a97fd3a916b521de67e8ce690b71694a1545458afe4dea0ffc4590e8e06dc566854510ee07fc42d84a8a5e708f40f94ccf80ae0a3c30a8077199e5262574c03d28dd2b4e0af880481df03bc57484bf15a503be25e80eea58b4ec4283886111014ac62af84590a892fb61eb839c8a8b16c4a268544904b132c41247b18f622fb26d0c5c71b410ea61fd83a89d233f7427b916e9c1b38347484e3b9c763e547b784891f1139565dc882090cb049c4324d318892113c69881e303c2539c3c894a925ce11e2698c0991a6251b472a4f8d891e12347b64e55aa06324a698c1ed089e08fc69884789c7738ec2458497248138ee902849123e13826704848b092e48f2704d201092247b2702c79f22d20e726fdd2f30445376e2448e3a9b73095c9ec912906c23ffa6cec5f10bd617d49284d998916125c8474aef877a2bba6bec5d10b9219726adc5d70b9e1972698cc2f28ba11aa696c40f02da4b14664c6ff07353236a1e81ee97cf4dc43534b5b808210342078cc91afa3674698845d1b3237ec6968c8d051e356c6ed83db17ce2d6c1c182bb1b7137ee698845d1b3233246ce8d7d1c1210343d387951c0a1a9c34e8bf907b6376a696cd2d1ab7356c664830a9a5b34b4698845d1b3233246ce8d7d081a0af46ed83db16b534b60208285052234b2698ccc925fe356a664ce09081a54f46fd8d31199134b669689c51c0934c66ad80c1060e11746ed8d311a5933262428cc89ac70eb45594d5b881a38246b193251ab633242428dfa9ac738246be8d9d05d6376c2068b950f3a1e541fb83db174a36646b187789b3b36740204e3b8856234c24584871f1938ae92d803d10de05540f192b0941308c411a8a0899b338ec715957b19b2124472a4e2b9c56395423b8e3aa88b092c05087d0a5bf0e9c521514582024b7a5dfc4c9177d3f2626494449c83047c27c86b309b522ce4598fcf09ea3f22459c50109ee4512423c5ed05462b24a0f8e40905b2a7c09f8afc87530ea419e86f50e8622cc413882d108d55760df823f0b0e07caaa9c5671181540e11e80d703e94efe11693be838f071ca81548d807652326fcc62b1bf11f2e3e587c70dd15526ad29543875e232c45b95baaa831c34374553f8d7a1afc3f75537a75a11e2a97c74d0ef9549e0e4875907d5077e1da81deaa4b08240f755238b9e1784372551b945213345c455038386008aa25d44b082d540625984b50f3e53fe10c851ea9e7084c2ac54f18e9a1562a3ac4b3096a1e64a3a53fb83924feaa5cc7510eaa178aa54c0f709710f6600483d8a94f145c2a3888f0bb21392a50c04701660372a4ec521087d526e17180e0a91b02cc0115485815a02cc25b546f8252008aa32c813159137062fc8dc0a8b7009c03b52bd8056038c06e82e301fe4af233cc80b0cf1214e42987d3102619e644b8ac90cf23332a2bc04d0c0a4a6228ad41728ae1452a22c7bd0b6150fe3b185ef0cf950e69e085c727b550a637086e30a7d509e20786ff0f55501e05e9406a7fb1e4425c53e58f9a1a3c2dc820b097133c60058cf0a4bb497414053d9a7b20de41b18fc4a7b33e741b29046a7af1b141a553c7a78e277c36d89fca78f1b7436c89dca78740947fe847b20214ef636386c30f5520563088814a777187413f46bb8d7a1aec3d553b98c061bb295cc3eb026a1d643a984e48a2705040c392b90a251be637d86f90bc54e6e1e493dea6fb) (q (ReplayFast.packedGroup 6 0x10a44a289d1097a04c44f793fb122627044fe87b32b422204456876f1cb20454214813113de244c4fe85df0b9a176c21185d5084e19ec23c80d712ed04c640189f5084a39644a289d1097a27742b8938910fe215c56741159cb2200c4fa8425084e04542c789ef02622514a6e89d0826324dc08a89ef036604c440189f513ba15c44fc95ab099231aa48dcacf13a104560988115126e200c4fa89dd0ae2109c21493fb29e206bc48d95ab26a64efa48dc9c10262200c4fa8937045a39644ee8571084a25144e884bd26a6502a098c115100627d449b8e5913ba15c42138429271222043fd81310b1e4feca7889c126b608449c393831ad6246c09b83a126ed04c640189f513ba15c40608423084e04c208ac80313ea24dc1168e5913ba15c42128427085227f42ca9489248621fc440894510e21fec4e892dd13de4feca4189c1040e084ca2680c10229400e21384290ab24c3c2a849e7884610a48f485012469265680e84f51fe923f621284270852402c80a84a32005200e919941113a227742ef85cd084e10a447e94e9132a14844f388032b0e4f4c4f786e508b2134c90992210916359e2808f7703da402a401d23313ba14844f3852f123650444e88021001e109c214893702a20504401956d213a27ba401d2330a5e246c49b822711fa53a4213842913fa164c9fd89c107fa06c44014995884e10a4a2989ef27f655b4ac389c113fa24dc1fe81b10456200e919941113a22654078859f13ba14bc290891b13ce200c6b35453a46650444e889dd0846109c214845928a6477a47ed2332822274447e84c1003a003c21384292bfa57e4909845908fe27bcaeb8f80abfb48cca0889d111fa130400e8423001e109c8ee845913de561c49b80dd018a3d92afcd23313ba177c01085cd001e13d427b852f0a42279c26989ef2ada20443728151203948ce00e8423001e109c91989fd27a657e406e8478abf713d47c455f9a46627f4ab689ef13f227742128427085232ec4e884bf08b2484ca29c4d30a42279a919c9f913ba177c2e68423084a109c214875d0cee1b94a298cbb13a212fc92091ef09ea48caa29c5df0b9a1d7437289dd13f219dcad895f9003a003c47e80dd099a561c0f69452abf327e44ee801d001e490c3e3956d27a6539c4f7893701ba23f42b280c5099a3e0a921c5df0b9a1b9492154ef884e10a4a77524393f22774211842913fa15f433b924323fa13d492755f78bd23c7a9bcc2331b9d2b462f58ad10c1e4de2afac16b096508be11c83b7045d578621284272bc1158e3dc8562abe74e8c2d755e9abd2237aaf8c327120d52be21284290de652ba4ffc403076e27faaf7c91118f956d621284290de61bd4ada55ed931e0ca447b55bf884e10a4adf55eb8f9a1aaa4cdc4250852266c41089c891d7109421488eaabd3572c4864acf959e2652a57c6f5295d25f6212842912fa20844c555e7884a10a437986f52b39347668e88deabcb278441089a0a67b4cf444048cf84561efc46755e3931e0c9c4f955e181ee12eaaefc4cb11b14b7622c92dcabbb1bfc1cc55db837a0f9aaecc5f904b1575eac380dc8613185418455d58e7a574e3cb8778ab9b18ac35354af935220844f4417d8bbe17342ed85d5084a10a40ad817d0a3e18b20b2c23d004200742ed800f28765294a5782dd02ca035c0aa939690b3157c42c55cb884a109c65d54f1884e10a4a7847d58aca1f52ae3c4250965504621284272821571604c8454aadb1614a0a5565aada5592ae1c39104fd56fe48a93fb121556d64d1882113c556c6211842708f123ae475882111e556aead589f50f7a27e2ad5c7b70f7227caad4c42713a627c4a6e89f6ab4f48e48f595a388fa4852acec927104224c2a0ac427085250527c7c4cb09822732783cf8f02023c1aac8d46d01b9562627b9242ab0f161c9e3557f8f921cf43cf94ecaaf3084410481f2aaeb195422a54118d1e12ca9e3c1bf29054ac62be856513e10e1e497838724df108c21384948a570c9c4c44387870e06fc4eb81bd1362084c0d7926f13b214ac47880d712c60c744c4452b8f8208e43a3852b138e1314958452b884a109c25d868f0a554b1ea6e89c6a4df1584a7480d713b60cbc4b1499d884a10a40af81610a6115864788325131114c64ce882113a914ae4ed832913110e1e1c389df0806177c2e683870dda0084007852b13b208fc0f981550a624f1c937452b870e277ca4189d70846109c2b0860b23950e1e2ef85cd070e1bac3bf4387a906275c2ef8021001e55d44ce834d294a26c43a3833d070e243c0aa83a703e608fc4ec83f113fe50449634387867a14ac29889d507460fc44ec86f7070e27faabac7c30bbe0084aba942f069d55d6010800f271605540f982092aea33241e38946aaeb08f419988f08c7b171c2e9863d17cd55ce36384e49e5308eca574d439a863ca2458c3f7116155be8c3909106ce4712a85cfed20d60de48e954d9a9b20dd4ab254d9a9b23ea41af8f96a9b30d741bb9050a3133f6c8b684f7231146de9de84eaa26728a41928b629cb747c480e84f72469336e72d849719b51dbe1fb876e9663157c2bc8571166138c624b847f1c6142ce85991b7226551ee2bb857117054f661488fb08cf34f6433c53f3944a568a43ec5f910f928762028a1ca5bf0ccc53e43e387260f8a546d401028e) (ReplayFast.packedGroup 6 0x21aca6b860a83b3039c4ef817d12720ff42128429078620844f4859d03b20454a5795870d0e27dc4e987b90e8d0ff62ad93c725610f0e0be80e71272277c1e189f72b0e4ac4073817d12720f0c4fb958713e204544ef81d913520ff44e994af159a21d443584d687fb166ca578425084e10a4a08899913f61a143db889510da14c4a8089e88787039c0be893903b20454a5789df084a109c2cc87b90f6227c42ae886913d20f0c43f88910cfe0ff425989d287fb157443489e907860ff443f47b1822a1ee42cc80e702fa24e40ec94af278e1a1c2ad89d30e8f12f42d5887f11221a244cc468781ce05f449c8427085249dc3cc95c68d0b1a2434389d3282227ea26bc53107c10ff64388acc878716bc11985291239076621384290e7e1d1c93b89f082fb07641fe874301ce07341e185930a9e177c2e686e5022a0074007868502fa1db4ad880dd09ae53a43fe89db119a1ec23b6c0c12b6105f60ec83fd022a1ebc0d889d9045a2b8c060817c8d0b1ebc211842708521b5c913924523fe1db423f84f7255623321f0c52113d10f0e1f0874303b30f0c1fa80e713be153c08a81d90c1714bc48e454f8b0615fc4ef43e187860454212842708521a141f087970f3e15642a882130ab6153c1fa84bb0c162442342c42708521e342da855087c3109c21483e1290615643cc854f0ab60fd4af081152b62182e06086ab0c161ebc26b87fd119a1db43d886d713b5182e0738115295e274c4fd859f0f6e1a1446887fb09ad0f861f0854f803a003c0e680dd2b610f8610a85a307c2153c3d58a8923ca2c5a1f0c2070b720f0e0e680e70b2a0fd421184270407182c8dc91a708f6472a0bec0e7039a165493740e78406039ca0a855b022a05f406087bb04560fd426b87fb106e0edc20b417d82fa039c48894f0840705f407394150ab653c41098429122655b408a8933125e0f0c101891f01322c5a1e1c425084e12f425a892c84071ee42d58883111622dc3dc95e7035e1a5c47f823307c20f0c10187191b9e1b3c27c89e68d2f084c9ee43e18b3210942148c3b15a656720bec17d0852039c48988e32ada24cc08a892f0996579c121c3b7152105f607394f1042655b4212842702fa12d47c788f7097a23ba0bec0e7001e10a4489802102ae0fd4115817d003a039c007842912260374a0a855b29e206bcab6824311ee49e4a044243884610a40628f5c82fb039ca7881af2ada04544ec88f10f720fd441241658846109c21491e1243a13dc80640e782ca039c3e3801d001e109421393d302fa16e4a73820b0486037425a83e1125e24b4471856508b2130490a43e18ada0f8447889c7018a13047c143e187ea15b408a85df0b9a176c2ea880303b218b4a77890c83b31eec1e0895882fb1a5c2ad80e727a60594211842702fa264c492941113062b3443d87ff09ae030423c417d8d2e156c07393d302ca04540be89352bce504449686890f7621ca0bec7ed0d2e156c0738165036e166c08a87bb04560fd43fc941110060f844e48acd0d1203c443d8873100a1ffc41e86f103b22cec297817c87c31eec0db87470b361bcc460887b106620c444a831707c1200e1fa822b022a1eec0db842508522084292881f082e20ec3fe883303b22b340a0890c8ff31eec212842724c232ec4e7868910e61bcc29089e48fdb1a5c2ad81650e8e166c08a89db026250444e38acd1066262434487bb11291a5e2ad8165022a109421387b70d2e04c43f6867f0d0a12cc4e34131822a109421481308fdb10942138873138e32ec4c4832911e11a5e08a87b70ab6039c9e981650e8e166c212842708521a5caf387ed112a21cc419892d1182540449847ed884a109c33f8685096624b238ecf652bf63e0234bc69724c210942138cbb07ea08ac2ad8165022a56c406084d70ff21fec4388837159a230459d83af133505963f680e7131a1f1c355832302d6252a073c0e702ca04544f587b903fe275c2b89389110622dc9f486a9129618ac1df871c82cb039c0b2855f271221fc4388acd28221d1c2cd87c5022a271c434899b0dea200a0b2c0e7022a1eeca0889cd02ca1a244c748038f724e24441887f116e2244a31867f2b9914c626994ca82631bcc37a853081d3108c21295c481cf200c08a84250852039c4ed89f313da264c47d88690b3206dc07484cb046e27942d988211116269456985291231039e48d813111ea57b40db87470b3656ac08a8425084e157c26485ab1116221c47588950cfe1a1c25d898911d2039c434823712fa262c5698529120d23ae37986f512fa0ca4475491bab56246c342816511eb263419488f4923727cc4f68993097a2162401d5cb0262200c34286891325200ead581650fdb27b4193898c83ff109421486f30dea57920b2c1650abe12f40ff4165822a56d43f689d8826356ac08a89c7139a273c4e5859910d213242ae8747133616ac37a8887112a1a1c4c14115884e277440189f50ae2396408a813113f21324a01887f110221c44568165138227443d8893682cb04c4401842708524fec0b2858d24850596214842727f627bc40189f5026227e426489dd0ae2500c43f8857022a396448d85a701ee05924e8c80313ea04c44fc84c913ba15c4a01887f10e2045472c842707ee24de4fe928713de2b34ae589d08263045472c880313ea27742b88425084e))) (q (ReplayFast.packedGroup 6 0x10a400b81db27f655b4ac386e513861b5c8f8923509ee076480e41db802e06cca088131022a177c2e681db0dca07fc36b8243003a003c1e194e92b210f0e21184290b2607b472d42438846149420c41ff93e211644e941db81ce06cca0881db02fb05f40d941db936e11644d640178262005c2ad81cd282a0ff200bc13101ce0454213842903fe4fec4dd87b90b5622043fd8243122653c449581af045a005c23f944f03b6236448584f70a0214a44d98411298d005e214842727f6039c489892b045a53c40d7874d022a1ee42d5888110aa1fec4418863036604c400b90d70d9e141c0a0890b003a176c170801d001e0c3c34b80dc802f10a421393fb1256005c211800f12ba5314adc80c91e76127c17881da848704540738429084e07fc9fd89bb0f7204c42ef85cd08461b9480189c30e7e1b5c1e191f083ff06cca0881b301ce177c2e681b703fe26b44e582430b1a1bac3a790d6848704543dc81310bbe173421182430dca274c36b8741078647fa121c0e7135a06cc3e2942e83ff1164098811503fe090a0dbc9eb08b227320d9c13101ce04542138429036e26fc9fd89ed036656ac4f9852b231a15942118425084e10a4a8089cf097a11648ee85ab26d210942148821134a1bd4294891902be0ec4ac587188a5710a421384230a56477c8f4847723ed14ae08a81310db6177c2e686eb070f109c214922108e648d20d9c1b30852109c07381b7137e4fec09881150bbe17342118387231a4f4c37289fb0dae492c91a848923f10e1e0db83870a9e273a1c3c1b70852109c07389bf27f627b422c852b036604c40db8429084e039c4df93fb13da159408a85df0b9a108c90e91df0b16484c37289fb09121b5c91641b3826206dc214842701ce26fc9fd89ed0aca045449a81b3070e27cc2b089cf08b214848c689e50a8221d4435852f29ae24622b0c1b70852109c07389bf27f6572c49a801d0846003c213842901ba23ec062854f231a3d9c7bb84731f01153e212842708525402295c52123190e1e0db8429084e039c4df93fb13da24d40d981310aca045400e8423001e16a43dc93670b1e21fc42b89931aa2273cae580dd11f60e1c0628f6909ee577a292c47f23e1106621184290e390ff62a7857d07fa24e21c3c423084e10a490e91f308fe3e2a0ecc52f02a106de08a81b70de61bd4193897c836f06dcaf181150992090c09841cd8ae215944f541b7836e0c9c2ef85cd0dca04c408a8423084e266436b8677245a1a1c90241b7836e039c1938980836f1d3c3e385df0b9a30aa098c1310a56276a098c0e7136204c44ef817d8e9e177c2e686eb21ad04c6214842701ce26c49fd89d7036e04c408a87af0bbe17343ae86e502fa07340ec9411138e1164497838711e2130490c4387a822271c11f8429084e4fec4eb856b0e82166c4c4868911222314a4a840712c6035c9cb8d31022507664978423084e56c44ed833711e2035c4b18407234e470c23991b8839b06dc07389b1022a1ebc2ef85cd0eba1b940be8429084e4fec4eb856b003a003c0e685930eda56c406e94e9119e276a0dbc0e7136204543d785df0b9a1d74372817d0852109c9fd89d70ad627642c683870ac622044568409292905f6214842727f6275c2b5875d084605f44ec858d092a0e1c06081b308124efa0bec67713b61d74214842727f60074211800f08f205f40e6859329d203720bec429084e4fec4eb867713b650444e38459084619ec23c8963125e035c47884c124361d8c8d940e7822a05f40ec87af036e24bc09880e72b0e275c2b584190cee276ca0889c710e61a244c4441983b206dc0be80e7022a1ebc20c842307ee469a20cc92f2b0e275c2b5874308324f8c43888c50edd106623983f72385039e0db813102fa04540ec87af0bbe173407386e513b215dc29286d50da215842ce85770b3224bc46e87430832109421384290cea1d8c244847d092e568443f8387236a46ac7ac8871112207b49f186131fca1f642e2456181ce177c2e686e502fa076408a87af036e14944ec8577125e108c305867b0ec6258c93c8f5701ae1582305c9d90b3b1dbc9bf93888a4b2764292842307ee46a2292c743084e0f0c1fb91ba878715dc239847d267a56820dbc11503b215f42ce81b7078656d43d783c32b4a550c4d144d79a9e4d7c8f384851edd06de08a80e702fa07642ce860b2b0e177c2e686e509ae15f436b87af0e86108c212842708521bcc37a81ff133e06dc3a391db2a02266a26bc57d0dae1ebcad288cb116e56ec1d789091342149426b899e8c1715f43d795e72a92249a2cec7690d0a1094214882103b215f408a87af0e8605f43d895871262167430588910cfe109421384b3125a1a2449247b18d0a1094214882103b215f408a86d70f5e039c01090030a6a05a41e195a513c6232c45b94bf074252423b4c68503b204540be95e72b0e0f0cada4747884e1d1c9e68871118a486c24487688e8f11f4343c47324811a160ec857d022a1b5c2ef85cd01ce1b9421184270d0a489c8ff847d249d1a1621481d9022a1b5c2ef85cd01ce1b9421185932b6207b41fb91c88c171ebc46295a489af15f43a18423084e10a4269955323f24884438847d118a1da21e1c743047222c20ecc0e7084a10a41e1882113d205f449c811513be0ff40ec89f110d2230426989f710ea) (q (ReplayFast.packedGroup 6 0x3062121c365208907fe12a825326e507ee0078241029a503ca6f80cd022101fe007824103f601fc04593f728b907ee0078113273203d49fb41db801e4f3c069943c83b3003c04a8f2a839b0fac1f3866d182106de391872d0f5506be0f6818b81664fba0bec2eb1a05059637d862882c7082c10981f282bb0a5c7d841518ad216042ba8c68821308b42bc84cb018a0422098d1d1183104565278b6481e315642a9874d0b2903a62018401166d01ce5bf8af728e62e0a010c4cd097e281200bc5f50859003e007832f00e5003e00b8021001e0454078855b0a5a14cc0aa813101d2278c4ea8151028a058a074c131001e005c0748533004205542968429084e4fec0be8423084a05840ae89bb13b205140b181651c1a1cec22a806f00e605f43df83e082cb01cc0be80170e6a1cc47ed869b1fb9058e0be8017084610a480a8fd70e6a26520aec131002e045407885330ab601cc0a8815d2746500a098c017022a03c407485330a5a177c29b855b00e617342ed85d5120a245c0a8940311021fec19b813111bd05760078017022a03c4299802102aa156c0be8423084a0544a60815d288d03a600b852d022a01cc0be80170042003c21480e913c627ac29989d902aa245c0a284d31fb2405439d86a1204103a6078855b022a01cc0be80170bbe00842e685db084617540078425085214cc0aa815102ba115403780e9066e243c31689152bd2134c47e917f0e6a279a0aec17d002e173400787310cb61cec13394ea82a301cc21284270986133caf4815d02a223c465d89c682bb2724ae588f282a301cc3de817d046605840a2850c81e304540788429084e15443c69483040e16e4a0a93c7084a51d49fd80730bbe00842e6800f02ae1bb40a8815d0986271c4968ad713a505762ef85cd0dda003c010815713b227dc56b893282a3177c2e686ed02fa2cac6cf91c513b21b744fb40f1802e177c01085cd0bb6175400781510a5a14cc0aa815d01e2278c4ea862d13c215740a2901682bb01cc26684c911ed03c60078021002e14cc0aa852d02fa108c21280f113b2243c4eb855f01d246040378e9e81e301cc0be815d09a627ac48a87bd01e10576211842923d248bc27e901482a3005c2998425084e32ec0be80170042108c007842902aa14b40a8815d08aa1cc439d8e0c82bb10942138cbb002e14b40a8800f0042055403985cd084610a404c845304ce0ff484981cd02ca06dc264829d246d054621389d9258e275a098c90f122a56fc09888ff045a1512098c90f0bbe173421184270852035c48986ed123a1b7426b40f182c203c2074c0730f7a05f4a068c41028a2672039c07302ba498400b80e900e503c60a2937880e707640be801700e603c40ff89a5022a054429689e5123227cc0b1823303161fc441394db04da264a078c0170a660764039894f127e03c49a281da81e305f400b8425128a250c49e859f01e204540a8852d129224044a681610dee530411989470fe21fd443387dd110614c40d79489129653c44a84073802e14cc03781d902fa005c08a852d03b601ccae58131139e24644d289e513b627cc61486f7046612f42b885ad110620a4147838880e707ec48c807311f507ee037813083b7005c21184252aea253a0ecc1db002e07ec037873b03b107ee00b81db0e6a005c0ed83c7001e05440fd93452b9617341338425085220842ef8021084e1cec0aa8243070e0d3c9fd83fd07860c8c4c443fd801e00840aa89011292250c4a3894b028a134c47e438783f6003c0a88021002e076c1e38155268a14b4ae585cd04ce0e1c4a1894d097a1c3a1c3c01703b6090c39d86a9070d0f861f890868787108c2148fb120660a445bc4387801e0544010801703b605541e385cd04ce108c21489db27b21ada121c01703b60f1c9c641fb802e076c1e385cd001e099c0a887350e76090c768838b0042003c0aa81fa84870084211800f085205546de894683b71094214882103fe27940a8891902c2076c4a7817d002e14b44ed89f30f820ccc3c288fb126a572c4e78243070e01bc25e940c8487005c10c8242870f08f408b4243a71a039a0ffc4b1002d076e00b81db01d3196c07441dba4c205760ae801683b3108c212845483670c1c165417d876a05f40d9809902a204c4af889188367005c29983b51a3905f61da815112020c8c48341518a66005a098c01708461094aba41158a4e005a073c6ff073900763d993b0802f039c08a85df00421734211800f084a109c21481310366005ca08817d0dca090c00e93fb2b0e270c4d686d723b611cc1c3852f09ee0544809401d826206cc00b85df0b9a05f437283fd0486007408a84270852164c0ec81ff09160f0c91081db1efd0f0e213842909ea359a0ffc423084e10a48ef91e70dae27c426983e083b305f409881b3002e177c2e686e528220454211847308ee07fc36b9204803b0074211800f084e4c640ec94e928da11cc06e8f68848704c40be83fd0bbe173437281b3002e504407381150846109c214824327f61634ad481d90dae11cc8ff4243937612f44d6417d83661f14073817d13021aac191816b1281076e27b81ed2025076621184270852478490e84f5244d005e00b81310bbe17340ed86eb03b1076e21184270852477427a921283b3109c90d40178262039c08a85df00421734211800f084e) (ReplayFast.packedGroup 6 0x20c4419c8331a9a0dac695483386de0d9c6fa48318742206c4558d2306a634aa412cdd9104a346a414c5ff05624bea412c1811959207e40f8037005a31da40fccff0052323a0bfc17f103e33dc1b38cfa903f0db41b98db682ff349c0bf8ce8900b16942d3861b087d170e2e18df506b636ca401c67b08291ffe39d95188b870d8c1ba8d968207168c2d281032a8a170c68747f98ff2383a3fece0f1cce1fe623e8e348fdb087410787312682114c0d647dd84721bcc20547d9834a1f5639d83d68fa333a40d28d268f6305849bc45c39c9a0de469f41038206346c674836319e5040e08185c2891f0c9c6334475891e11d2029c05500ae014a24cc0071bed11d623a848d0902389a23ace3308ea38fa247c5a30b4e4ba4247848d09323352247cce1091e38fa3c5c34f073d1c6e1dd871a8f0b151435547818f8a1aaa3b7c55f1f911db62c294e68def1bdca6547698076519a2d4c5a911711d66192833316c51d26a4f812710364e6c0aa467b8bfe19ea3a3c60528451d062fd873302911cfe96193fa8e6f4be41cf470f84aa09444ab936f12051bee42983d08ddb1ccca88464f843a088403644e38ea2138c3f740698bf61bb2032c06900c9190e3278643099d1be63de93c4839307243ac94e109d20faa373c5771f911b5e05e866f05b91b562ce877c8da308ec9a781ee8d6f09ac99d861d00e1090e121906c8d2f03ec0114689819a034c283468781b203440b74685853a17b4015867f80ae041c69b8d568cf70aec97d4675a5c217249d744db823e136a326c74d0ef119260578b488c7b1e7c3c8873c86a30ab41a8826683f7052c0fd463b8096541a31cc84d061116ee31d85bb0c71188e30f86228c5b34e43e8440b876e102a007c00f248d18860078ee08c27003c31e460b801e2ba22f1c00f2919178600794b88bbf003c5f341c7801e071a2edc00f19191756007943c8b9f003c32645cd801e4df22e2c00f0c9116b600786f88b57003c9ff459f801e50a22cec00f2601166e0078f2a8b33003ca204581801e382a29fc00f0a7d15a60078a328117003c0454563801e537a2b0c00f281d1546007946a8a9f003c9fb4545801e4dc22a0c00f0f0114c600792fc83f3003c0fc452b801e1d22292c00f2539143600792928a0f003c948416f801e05ba040c00f0101008e0078022899f003c2f144c384aa094482744b78072370224fc06f0e6d0fce3dd83f288b302c479f43878bc20e1a0c1c5e10305109601c95d8884708e45044419855e50e203ec1c300f9105e2158ef287fb2fdca5443f3878231b20efc23103bd0f761db9288870f1c0c69e431d84aa2eda18cc3bb14210c5e1da896c859f0a8c95d41838e062fd2098c57f18a9007e3108bc680370eb46ff400d83fe0c7400f800d030607fc00d934b2076143200dc24f04a60c2c0c1800d0bba006c2369287026207fc128825312be25a422c90f5062a42ea00fc419003e00341c3831712e104c6006825504a6060c9b98131059e4f4c1ee83f306324d2c4dc84bd13550f760068183059e4f4c1ee896b0262132425e89712696257a167c2cf062f0c9c0ff42cf801a0954129818326e64f4c18b82cf07fa0fcc11c89b8859f07fc1278253137a0b3ca2a43fd862e00340c193d302620954129937303fe006c2ee934b08da4a1c1f989b9135626d43ea89ae862f0f74098800d04aa094c0c1937303fe006c2ee895b12e22ea49a5896b12be11b49438859062d0f76098838700190e1607b84b6863326f426489b885d31624a81413182620ba218bd03b12d10ba6174824f04a60fcc18588e485d30954129818326e604c447642058356027200fc1ff064a0c9c47c400da07604c412a825303064dcc00d800d003e239421182e8803f007c2e7801b0bba00344b38c2f08da54da0a7c7c72831007e81d801f029e0b9c1728506829f07fc00f831704aa094c0c19373049e09444ad892112d602a42cc813111ca22841fe83270f82127c4b883dd029e025416083c50796255c3c58974829f17842e785dd0bae240c58994ed12ed04c619281fe803f109420c824f04a6007c185896a803f093c129830b0832130c098859904aa094c0c1937303fe093c128892107fa08e43e081b12146438481e8319003e081441d84170742292200fc255003e0944006815b070a255c1b08397099e0f140a7413183fe04c4286c32511c9130e20c825504a6060c9b9903b12b5060e0c18419863a07fa0c1c25504a640ec4bc8183083210241f381bd1241060e212903b12f214940c185e10b9e1b9c28684c283070e841278251078e0f2c4ab890302be100c28694b10462127c28384c310720d8439987f503060b12292d03b084a07fca8a85250cae0c9c4b845258bc2095412785cf179d141e0ff824f04a2094c28344c383fe094412984c28a1b127c0ff824f04a2094c1b18507a07a0c5481844cf83fe09441298fb7062a3eaa261d0c3062a43f224fc1ff04aa094412990e1062a429a214c6590589109e22394a8884b093c129830b114207fa174c0db05d1108e47683f511c110661fb895a87fb0ff449083f512b50ff61f98405125107fe0ff903b12a6094c94f824f04a60f86580906a85d3093c12983e11e420ba481e43e185ca0bdc79c41ffa076254c1f9840712fe07fc4cb43c38f8a54ba1c4d1cd20ce0d8c88d438781ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33640658cc703da51e2028c00508ea33641ba837719d201440658cb503da170a028c00506ea0ddc0bf81650b4216943e8873b0a6900be268954f2a96040a002c11d000a00bcaa795611b6500be002817f023a11d466c802f1b6636947b586031906027c0f8807100a239846cd40a18d3a304a028c29700a205fc401811d19e600a4124409f82fe047415d930d04ce366c0228cbf092e36ba017c00502fe1e6c10b85a30b4e028c1f6802f057617fc98682670012002c022834f15ca17646728e0f08e211fc71a402f8f36085c05183ed000a074c060802f061e515a017c119005e083c0f8817f1006027c7268d8f195a383c9ab8421023e092c0508053276e106a107c17f05723dac9868e0f092e399a0e9c00502fe169c0e982b91ed64c349e08ce50b92399c97087f883a71e6c10b80a307da00140e99457041e5474187420f88ea33645308ce483a707c4028817f1006027c7268ce51b1e32b470793570842011420d83511cce21046b9929b04d20a5ca4c86b107020d2a04fc17f0d82180c04f40a3843a00140bf8803041e085c03081ef06f607c408c805101463dac03881d3050608846398cd70052209466582498bd613dc64f841a844308840bf820f1ed60184087956b0492325c23a8cd908fe39846474249823207443d287930202284c19386a71431074e3d282210f26083c353810f0229028e030956b059a05fc0e98ce5014632b415c930d0ff9028e0e8802f0146393408f842102fe014c1dc82ad1ae6092417d87e887734c3423f8e0e86f70184ab5800502fe0aec98684d702fe1b04376421d800a05fc4018de719f637d4210811f0d821bb410e8061198e55ac6f180a302fe200c67d80051bea3dac6458029023a059412b837b1046209c3d282210f26169410781f100e20144029829704921f6c40c949929021a9c0879258843b00146fa86030d8205fc3cd821707da027e572834b0016099c1e3949e800b05fc40185a50b460ee4aa2821d02320ddc04f8cc700c235ec125800480c3011418392990b924122002c5a30b4a05fc40183b92a8a087408c8377013e331c6f3811f0d6610840f885e900a210544048061191600a40298005015655ec6f140618b4616940bf88030772551410e811906ee379c27c86b3084207c415c930d278237742e38ad100c2378204fc5a30b4a05fc40183b92a8a087408c83771bce047c359842103e217a4028802f013e35ec12580a1082a201c3ed805319160ae49868ddd092e37c220ac6631be1027e2d185a502fe200c1dc9545043a046401783771bce047c359842103e217a4028956b1bc6028c20a8ddd261a555c15c809f1be2322c12480551c3910562d185a502fe200c1dc9545043a04641bb956b08fe378a1dcc11d1b2e0ddc679421d8bfe05fc15d8267000e201402289c510064c3440f821d06ee379c6458ddd198e3784210811f09f217d402b842d108237c4a228d7b2ad612146f1421d8bfe05fc15d8267008a200c9868cff1962125c68b417f823a05943cd821d042e1e846c9817f1bb236dc1ba83771a4e33dc08c85ff284620a41ce8415290d05fe0b2811d1b2608743d083b900e209ac1ce881b02fe059408e8d930d821e8410e83b900e209ac1ce834d00160d2c30192990f36085c20ac3ed2ad60c1c6e18dd5090a330a1dcc5fb02ca04743f68d92823b04741ae835b02ca0d7c20a83b91a4e04642268dbb1baa12246e344159a363534327841487730cec5ec844d1a2e33fc2448d0a867711d466c85a10b46046420980cb1bd632d208ec33b049a05943cd82170a1604741b28db707720fac6fa954f1ed6379c64586b9005220cc0f880711ed6322c02a829700a2553c6f384210e6a4d0423081790bb237c403c87e104d218b46bd483388ea336430181370b42083c10b85a30576099c022954c904b11d47308cd88f53280c0a2875e8a170cec28546b7800e51fa327cdd90cf635322e1c1650fa2054a285c1651b6e33ec28585c31a5619ec08c450b99f605945ec8db682cb193c28581650bfe1ea43cd8793104a1adc15884d504cd2096327820f0a1605944e28825043a0e840d687a1073a3252412c64f0a16059420880490bfe50b423a8cd90e920e843d0821d073a4eac4e285a10b4635646cb83831bd6322c1078221021e331c52181010cae2962327c50b02ca20cc1358859104a21341ac836b074201243d0821d073a2714127879b042e193c6cb484d8742142c0b28825009221643d0821d106609ac1ce89c5049e1e6c10b8df506a636cc327c127290e0fb416a8023088e193a412c3a10f420874419826b073a142c0b289c5041e06b44268863195a2094149886987462a5a431c37106d633ea426c20f043a142c0b289c5074206b43d0883304d60e74426485987421e8410e883304d60e7428581650bfe27141078159284606b4426c65b251520ce285816510660dc41b58cfb10523562419c50b02ca35cc41488331a350596285811906e20da40b280711be90596285811906e20594419c3691be90596285811906ae0da4301826b074220c46cb86030f4208741ce824f0f4a1e6c10b86c127720d341a5800b07da4a6413382d70c420b24224816490631bac3608d968fdb1cc4a4f450b906621341d0821d0f4201c42fd87310fda142c418484d909a0e840bf484d87421e8410e826b073a) (ReplayFast.packedGroup 6 0xbf417d8f1b030239da419c10502023b6a203c84d080e20ca470c6252b85101e17188df156e1b5c03b82ad28ae21340068d6d065b101c19688d8880f1f14353825f06561514370863c865b0cb420348dd91ba0bf417d8f5291bf21341718a3100ee011442682e3055a4c1c2e385c90b96097c6088b031ada1a9c06f8cf10f1e1e3400880af07da0a041a793f1076a2e82426c07705c6213426ac5ff0562187426a80e491bb3d2417f915e91b3236c3efc2ff0fbd2336711837a91971464467484d80ee0b8c4658099109a044a465d305173a3cdc2e393db08a9213603b95970d5201dc1568099008a0b8c22a806b109a2c0c46680b301c608f49fc88ca91a3145c467c0f10b1d232e22a806b0c4e232a466c09908aa01dc156804505c601ac4268b030c4e1aa4983825f070a232e5d583b5192123163e187789183082c0f948b98f2e1e3439e48b183d6079408e4407880e2872455c407080a2d12454c517271d0cc617283311a6520168b083791fa10f862b88d6a868f0d1c26742f7900a471203bc3e100ee0b8c17b82e705fa410436b9085211e11cc226907890eb0ee42674685888e12ca251ca31088719646b643e190ea01dc65983e105c61aa444a8b1705ee0b9c17e9041182202c416c85d1039a110c16290388887351c1c5837b050208f4a6642f780ee0b8c835906505d640f423b82f685f339a404c903885ef1b5c83142e580aa1844154802d0bd60b9217ac5c705010b9678f8635063e34da03bc2f905ea0f8417182f708a6128c14182b50cb239a407f82e50dae46e476f91c3218200ac02a80770fc21f4caca91b1088621ea251c2f708a60be417a82e3146240e417286d72372352c8e194d5094630c2172c2f905ca0bd487d42f785f20b9417a83e105c60bdc43a886b058a225458b90fb1dbe470c8e780b10d0a0b648d881cd11430e2ca95489585c621ca448c0550c22351243ac2e310d60264439c6a91ad921ae354903885ef0bdc17c82f51ec1150e3a983ea8a23065c0d3811c87c3150c28883e120d60b8c36b906308ee41922a1c86b05c60f8436b85110a860be44398875059646e417c91c3089a21ee23991a690eb14442a183e110d60be417186d72072352c61891b90d52470c251c4a3088e46c2439c2f905c61b5c04c90390892352c61891b92362128c8e1486b906621ac439487186e241b2435c83310d60b8c1f088711066024c04482c3109a32ca438c83310e221ce43582ca90e320cc43588330112024c1f082e3058621c4426cc110162174442682d890e30bdc17c85111ec121ae32c8e6887c321ac28883e090df30fc1f6486b8a224a7a431c65b2b9121661108280909f105406f484d801a008c14081c106820732419c2e314611446208851105ea0bf482e48318baa0472413c1270045150e2888299051a0a9415390311d2e040c8344511a0a60be48af450f910621fc43588710a1e14443c382010a8520960b7851e9047071c2aa44ed802613b240fc78f0f3e1aaa40cc5d105c120261918a4c900f5384a9e480586f23f9a401c2690699155e2f085568f5707140cdc1c10045063e021818f033610543d580dd03c201723fec2d329651fe60b681348223158c08847ed841650123f4c40f02d204723edd1fb089e3c0a121d56504863e6a232c4650eaa53cc25d47d1828a0ed43e0840112dd1eae00684150086158406e47a580ce018c08e47a184264b9c93e869109711b2e09986cb1c3d1e6e18395628f2717a494b4769897e2efa395c5f527411c9e1548611193d1c462808fed09ea13ec8e38d4923951bb600c81548d8b0cec35dc1e102391ac66f983631b29193e01e85a089e3193c278902309f63fda278c4ef09e23ffa327cb47204d18b679b952b078e4aca311c0b902390196236846b0cd61552002c00500c9170e00294668b4f00143b445a5800a188a0dbc005036d168e00293d68b4300146c24551800a4fca2a0c005236d14c60028f2887c700141f1400f800a003a292c0051bf5142e002931c88eb00147154471800a34b220ac0051449104e00293bc8773001435d437b800a49721a8c005284d0cee002886e85a7001438842cd800a213a134c0050d8904b6002812c849700142a84249800a509202ec00500b9088e00288a88443001499d421d800a150210bc0050e4d083e002853083e3001439541d3800a14920bfc00524b5059600287aa823b0014111411984560fd4a2593828207017c15b93d4819720343eb8ccc8147172c32e409f860e4c2203cc7d716ed01c6359826880a7174c37540518bfe099c00393d4805f385c184400582fe01441698051000a05fc08e847519b200bc6458c7b19060dcc3608c77024e543c63986ed019500be04f805100e207c40bf8053005e2f64209402f80a20014017817f023a16842d283731bce1cd429a883102f2180405181031bb9014e0f8805100e20a5c0298005005e05fc08e85a10b4a348c69f833b00521cd429a949f02f2180403c8d2f02071f9c27b884b0835027e028800502fe047439985fb013e527c691409f80a217ec0bf8733023a20c4a4f837317b233ca028c00500a235346fa8373023a36cc68d812702fe11d466c81a52a1e4d04672873b01950146002817f0b4216940288d2b06f233ec04f873b28d1028e0158055051201e204fc0051a560de467d817f08ea)) (q (ReplayFast.packedGroup 6 0x6e03b801b0e3609b41db8b568e371aa432c801b04da01dc5ab808b12761aa431580a90482025c29793dd11fe23dc5a981fb15e225245a7470f8ac2238a356c6ad0e1e2e6a054c07701521c6a4a9c3b7076a2ad2309c6572a2a1f14aa394e50c2655fc111862086730c5419c471b8d5218ac258801b00ee19645498b590e362d5a49ccef90302405a382c70502c91f563e486128e1f09ac020805f162e1e92045c08b00ee02a6054878081171aa432c808b0756006c03b8b5916ae01dc00d852f16a61f742948b50875714cc045c6a90cb21f54354401b8506006c12089530d520eac4ab82870e1e18740458fa1127219249e7493984822542387c95307560a0c00d86a912ae0a1c258817900ee257c49c83810e1e0904acf93dd11fe28dc47b84150086209c1cb495f92b23a54147902e87571aa400d82830756257630e82412721022e12886a900360a0c9dd80070022004c04547d98f8a1df21d5c0770152257400d81690482254c58b86a90a5e0a0c0ac83a127ce01dc40f86ab073e1f14294844d0fb213a44af86d710de0eac5de90bd20ca0a2476d495f987e254c58b801b0a5e15642c692f312850eae36b886f177a0eaa4aec4b105060f3a4adc6bf0269255e47a92ef1afe255a4acc28505360a64753495780924dd24a9c097003502ee05d846a92a31e9413e494f8c96133a4a6c0cd01a6008a4a1c5951a760a6c485c90b1de2105c23b8ee28037207c354863f23ca28dc089801b081e2c5c3fe828304da09f45f643ab86460eac4a18b9e929724cc5e443ab9ad65542195c0770151006e136801b0f8a0cac355401b80360a0c201958c84db1f2403b865501521ab200dc07700360ef41d58aa6803701dc258832b0646006c3e68ba3154a2e4c35682311bf1006e258801b1ad60a0c2bb958c803701dc5588bdd175a006c1368b9e92931ee436d952926cd251e1dc9510928b3cdc22a4943897a15dc5e2494188061004587493fa3863d6c24b919e927b24f449f9069053e3b7249fc2a105563a5a49ed15d20a60a8c76444f98a0213e48d04937891212447ab4287808224dc149828718f124e61df83ab176124de0208c85051234920d6c1ad0d1235fa13dc26b04f608860208220926b214c79b8820926715c49a44931838e154a05fc211017e14320edc00d03b607ca497c40f0a1a008c08e812f073d057e0af813a925b3b3c8c782a320b124ae54e83ad16d924a622a8bab01ea4f2a493c91f124b15e42b88af6924311542d28baa923f2e142b68afa923b0ee4372491b801a18843bc49198f8a1a943cc9568922f157459e49158ba210fa488c4771ef5224614b8890921f171c9ce490da1aa3b9c865490b882e3bb2179c48908ee4672178c2f105e50c167df90e306ca442a178c30505e23cf2179cf5b05e643da072c46908d6172400480e492130edc55049079a3e01ea040c10d01012416482835906e23f1a482d01d06ae450a481c8010735240640093f091ff114c3f648fd90020e7a47dc20d043606b2475c8eb058123e616692da91ef020c9f648f58bfe4baa045c08b0ac64e62040c10b02fe0202479c145028e2a12478c5f50bf22ca485048ef8bfe508a476c19311c523ae30e837a8c93010c32448e98302406a472c7970ce22002471c41501c505de0088176821f083410f810e91bf50045468ada91bb171c1bd48d984420dea455c80102c90d463e18350912b05fc125486b89fa13c242dc4f10a024d72382c85b0e0a133a426c0451ac92116096933290673c4c78e84f51e2d20063838703099d1f7e283811c8e4b1324392472f8cd60592392c4cb14c91356392872f02c905de00c8176866305140c4432186c63d0217fc7290e72059217ec20d043e045a17dc0b501f90b9611d81ee85b735e481b8dec84c7064c0cf811c84bf530c7a7407784be01dc16d85ff05c6098a16dc86b04bf01dc171825f05b60bf42ff88010946508c17542db85ca0b6c03b82e3260e17fc17d884485fb0b9416d82c905f7026444a42f9a1d643a423990ec85cf3d8c29a42e580ee0b8c15d82b928ae0b94171807728ae0ae415d93070b92304417342eba79e31f2172c2db05f620cc26a833105fe473c17291a685cf0b6c17387df06420be417290f905d6473a173c2e705fa42948848ebd05ca440212fc2e304be128c171825f00ee0cb640085ff29690c8676f82eb1d710be687882eb234d097e03b800d05c6515c12f83210572526c55b82f90dae0cb2190c25f05c601dca2b82db01c20c82419cedf05fe39c233fc6af08f10cc67af82e51ead0cbe4198f5a84bf0b8c03b945705060b6c04c93e904be0c8655b86d711b20bee17e82fb1cee3e4479a8f6d05cb0cc419082e484bf0b8c03b804528ae558c98385c91822038c05980ad1a2a52cc12f85c71842314c22a948527ba045c21f95af048a234433f877f065e22aa33fc2db0fbe499442690fb1d723edc87c90fd0bde00a4172867f21e21104879484d85d60c548e78edf2bee474a3efd0a305d6430226acf2d05fe430216cc0b1039a0b6216dc07705c6135416d4407801a1f142ce877885b721341718a31080e237c426807705c60ab41578ab711ba35b436b9457092a0b6c3688ba111c61f7c47242db84d60104a1181e303d2171c2e4825f0f4a0a0416d95990d4e0f8c3c683ea91cb3fb40c08ede91c7) (q (ReplayFast.packedGroup 6 0x23c01d809d00be26244d0811489e705fc0aa44f18cae13c427f84f293cb2a6c5c08af70f7e1fda4f1c7a30f2a1cf24ecc5ed28420962335c077053a21f2333c72f08dd023e227808e842f199c33582171af9273e8388d991e4d24161bc920c9067500456d408f90664f04301803f26aa273c48483a10c7a11248f28115295228d42e585c925aa023c4ec913508da1064990801901ce054c1a68904939f20cc9e086030b924b5404789d923ca494c4698115226a33b499083d70e721936326859493872a344cac995202920ce8f289ce89871f0c39e408f889e20cc26188330892272451a808f23ca270ca548c171c0a2786264826e938720cc8f289c29067023c92944c38a5a2422047c44f13b20f3420783d70e521ce4397873523ca1124296852713c2272451a8083011e44d4a5484c3001e45a4a3c839f09d2305c4e084c9151a20cc24584911ff927861eb852d23ca272a4efcaab07711cbe333872e939b2f344e649dd8a8e139a4edd51b0996132451549d9889e11e24ebc2a7053242324eac35f06ea412a0c4c189046632624e9c5ed270924261d983b512110d461a883cc92ff25fc82b482b896a12cc1058219105519a6336866909a9274666084971ba522ae20788aa939f0c4c64949cd907e05924d6c9ad066a308a4b3c57112cd272e60b84d9066a12f45ff49c9a3ca045233fc67f061d20862c481f68e0f1c1c9ed46738a6a4acc3398820938f02f418749af938e26bc54f49c7877e2bba4e1c0ef077a13624dec9bd061d27068778eb2937b26f4a9e49bfa80e549ca9e49bdaa4e4c4a051c5d3014526ee1938b6887ef2dc41fb8b8293730cd463149b7841a07ba4dad1e5192526ce19a92de936314fc25c4339a2a645748ab90ad21ce258c3508338935f0f045c74409935a102460f8323172126b66118323163526ae26f85349353214c29a49a5900216aa4d1c9a306e60d6c7e549a3a23a0d847f549a1a9ca16aa3c5c1690f1513763d784dc8bb700342ed4513844e144a4a0c3ff12810cc61dd8330909b0c1c42644658d2211920b6c16d27c11db63e3876c933f1ee49b3499d8072534a25bc077096d01f63a8807c844309ac11044dd876213723c4c7b70f11266e1188c148383070495c451382c2144a0e7c3c1039d0f8e20783e293330a5c78f459984aa16624cbc01b14610dfe1bf913290b7216c2be8b40931b52dc42d8b3293170dcc1ba8fde93130024972497d81fa04724b8c9710912326a4b8d17b08e646121a3c1c1068d25b64b689708c2f54b4aa242f9948e0be22c5d1c5233e14047f342f9944e0c945af426da2ce3f5c28091868037006c13687cd048a53a44be858b0d521e0422692a5103e185c8f2811702262c5c51b80f50a5a14bc9f4955902a60f5c9c8839d11320be42a785451312256e360895a931325f44c1cc3f21ad25f6354826d048a53a400d86590c7e192c9918453022e044c58b80f301ae03542c995eb187e1a2c5e6855928e211644b4d35506150f7637a83dc92bb100c4be494386ea0d7c826426d8d52195413647e9876a0ecc54e426d928609b40b487e927d21aa440f895d073d250e136801b12d2035406787e9103e4fa41eb891f8736573c28649039312260a435c90304a20e5a3f4c4b10fd113ce279886b23f11fa69f486a91316006c12a807f001609b49aa8019025e567c0b48241024e1fa4085844d0026103c34c80d7103e4f541ce83a102660d1461f864b2a2215143c085950aaa01944a1891e931709b44c686a90036095406a93e90c7e192c133898b0686133c4c9c2d70615263e766829b20ad25b64b68487091a45ba4c5c26d13161aa4223942b0a6926364c5826d146a044c40f86a902060e724c5d3e907ad247e2c88073123e195a4c4c3bd21a1260e5c583c11539260682b887d22cd25fe14e918292fb10045a049798892044a2d5d5cf0b5525de1db83b515b919f695a867c92db46148b38493230109b69f4826c87df0b541f743f5876a0e8c562426d92da006c4b486a907ea113499580d5019e035c3e292a504da18fcaac8453088e1e0461f8a370d162f3413390c712be0be4267802300fa163c493897085f3094c17c4975a0a60a6c76443f587ea25b6258928c927711f48bc43f587ea1aa4995801b12d2035406780d704da1134437893b187e003400d863f2ab2114c2238b17146e431c1a3802290df457c8ab848922a10d1e006834707d90fd600d89690d5225b4183932b01ae09b42298b1712d621bc1fa42f98bba07fc97082f892e346448b58489230125b6354932b04da25b24b7c12f023925b6229895e92d73b2414790ac85f30be418a90b1216a12248574969a3ca044a4b3d1eb202e140491d491fa976247a4abc00d0ac505f602a861102f90fd61fa895692c742b4148915c929344b48c1493b929224ea1fac32308120fd45fd495786462c441fb8b1e929310241fa8b7292772bd457f48ff8e760f3a42dc57f0b06317a38dcb8d153a2dfc4b08afa8e1f1dfc326c64d0b1d09b69f4826c868f0b5c1a383ea8d5b00342e2873321ad02e605c82e084db09b41e74657a6ba216c9c084f084db14cc25883d481530a6c84b408b8f664cf42d8401b84da02a40458241003602547d08169081e25549cc811301e603d4021870e84db022c00d80a9012a1c6c12080771c361f2432b86ad0591) (ReplayFast.packedGroup 6 0x4c9c05c4b418a5a0f5a59ec02d006e39ea59dc0d101b2008a59cc38b2a752cde02195af2b3604941f34b31864e4432558c9df0dd504c65988ab102612cce16283c52a552ca61f88bf2963f3edc7f08feb1d0640dc7d5448f891e304a58dcc1b18dd20064008736962712d425980fb1d4125f6a958454871f1e941c7897c9623069466e4b0f834a2b9a497c92f1f8e0ddc8a1492f86ba0d7c80e47258e4a24ba585c3c5078e1bea074c0e916560fa427844fb89f63f82581cfef09fa46a237dc6fb0a69281e6578a0696030a041e3827c95eb33bc47e83d095e3084c10581ee95df0b141e3837a95d71bb40aa850d024e0e7a574d52d102e11ba532c35d1f3d298e7fa887d1f3d24be4978a63097e299253cc4ad08a91a5e53c84cd18dd03e607c86968e6f1cdc1e746b18d6234a2457c0170bea22ba417c8d5105d2b8e6de818d140e3ec256bc37306ea3ffa376c0090dd92b4e830911506c646a2364c6c929592b468cf887d20c92b3e286839e8827145c2094acd8e9a55ca562c0131ca52af62bf857d15fd2ade1f88c348d8f100c1f88c3882632cc409843e9aa5a2ee41f483e70d8e4cb255ad46f1fd12ac62b2857f167127560df8552935326a41ea45679682159c59c45a38e9e168a4a1cbb92a5a4b321c4c7a3071100ce0198f2691ab275446a47a39286426c1ad91488e0b1e5c3cf87a30e09229e27b908885ef0bdc453909106ee3e7a555c47f092e48a2553c56126712a960f3884e953707ac0f2855094ef0a7c1559096831b06348fa902109ea3fea173c5e10ab1062e17385330315293698590d68da32a6c3684a2d876e0e8c6124a2398fe313a50ec0550c22293250cd16709ea45fa4fcca3b018a2c2a0c5c18b0d51265e6868e6a92d70edc53b437192d60dc41ac8fc292d73fbc1ab91208493092450e89f8816b02d4131471f943228b21eec52b0ef1062e32c818a865f0e8c1db8c2c850f0cbc08281071ce1062e173818b050e4a320c5c2e703162a944cb82870c564d549b2800900164d3c47d86d10e3e006c4b58a2d141e0f74511496b987e207c38f801b12d64e9411190d7163a3002552ca1103170b9c1608287251a062c9294287903e4f7a0c5c2870036062a550c80127bd0a1e17382c11542003454d897112da14bc31f864b088e0a1a550c2c1132d2a6e06c80d10a0e4ce2311c0b50c4527e612489f885cf1aa432a86591212494c32c8a110582242417387cd0d564a9434592e112e10eb61d68c24952f54f418742e785ce1aa2549d19323321d948c8475b87ca1d6a173c65505cd2a2639792d292bf467c8d9847d23850b9e4af8a8905920b9a544c65912be0b9e1738898950b19644cb495f92be1aa2540c3151331291e5238ccc939b07b49f7495fa4a619644af863f0c96111c40f800d12da25c40598535050e1a1c28f888f0a8e1a2c3c0858c850f02cc40f801b01ba165402287c5050e4a944e6495fa4a6196447a895f00ee21bc53087c51a21298619586aa811715dc04540bf843202fa49dc3b512752976994952d017528ce1af83771f8124ee1db8aea86ff0dfc5198493127518a63cb862886ff45bc8c8847b22f50a1e00d821f050e3714976837e949f3a448c54a4da65e18d2523d465113928d606c80d10b5528ce8b5848122c9289620a80dc8827104c2724a1d85ae133a2d9c7b926d616ca50cc32516cd284e14c82a51d35284602293548cfb17c433e842c8317062c92981ed12d9062e4b8818b24a521a64d8846c87670ecc434480f901e09624b8c97122de49248b3475b8cda1d6a28ec51d1089282643e9150940b003434449fd897203ec9ea495992be256479149fb859a133a4fcd41b099d1c2e0b285a50e1527de5bd932a80eb00b403a49f582fe56ba4f9d1831d9a0a8c82b49f186ea455a434c3b510d127be3d293d4900b2014829496f92de0d3a48bc53f096505460a88573122d27ae24591a693cb0d8488a49cfa27e0d8484649c99a0a0c424dcd11706c23f9a4dad08909ee3e7a453c375114d0bde17b906491a7234c495cddb125524be2668c4892573e348fe84911ed123966b48c3c8c9f12fc2668a5c826304c45994503897e310a238c47106ea0d6c8944471a0f60d7c8234243a9b2090a19cc9a320d10bfe67589ce825b0844a92410da6064b0417f408388a6020a047c1c70ab1020e22789c9011e006c0068083025a279c2a780cf08920ce4296810b021a00ec28184710c9e53ec4f1863d12de52a44e591108c9f023c4f380d7003642cc327826f12560ed42648a972b662a02281c729125e0f32096c339011e00ec02f809d0a5a042c086825111ca153c227812d08e253d2096c08f0076017c04e810d021653dc128854f01ae01bc39a94f5074204b40bf801b071e140c2c784f113ca1dfc4dc48e5811e00ec02f89e701390ce622783388caf1e7c47243399392020c047801b01fe195c1e9890900ee112400689b501ae153c4f5864f013e0ce420089ac8c9f023c06b80c10c9e054c673464fa166023c06b810b021a006c327896f21ba2bf420084aa93d7195ca7a47078942394232bc9eb0cae020c04780cf02160434207803b07ae00342a7850d12de0e5c383839a93db395429a465787ae195a4f5c3d713ce195a19ad073066a0c8c55e49e9897a2f024f3c01b192526860b784490a3d25be095896e8caf)))) (q (q (ReplayFast.packedGroup 6 0xbd422682bb0ca6191c33c800d06161abc2ab813104063fe41b990748cf30bd432982bb089a0f140d288cd04824fe4299852f0b1e0034185807f0d5e01f439f86eb0cf10bd61e288cd012e090447b808d1852565c17a93ac98530f140d288cd012e090408988f727ba4fe4299852f01fe11545d5897d2a5617442e98053060e44d462a877f01d230a262ac58f0e7e549c629c01b01fe39146098c28989f45ac8d1835322492526954894896d72dfc57b95b316d5313626f80f09893406491f91ed0a022702623d14b20520d9492842f585ea0b12466c0971199310e7eb916709ee45fa586ce55256523ae47582ca919b14cc4f381130482233408b8e110fd923b602188ec9373355458648cd822623346b880c10482006c0d282bb19ce045c07b852f0ca601dc3b48c432a221ba4a4f85d913be44d43ba89b91a75310e07b801b12531da417b48cd822624a416582c9008a0904135804111c605a410888cc9253044c1208c4328ae4c1c2e393f91251310e16282410332044c1358041082a0f144be8f25022523c6ae08bca89eb23c497b407580ea45648b084f522a13106128806b004530f62e393ac94ef171c5d5494b84d601047d0934f06f524ce499894a925b29dc49640538b8e014a61dc74d28bd2cfe382851e91b7452c46d8f42965b2cb459f4c399b3a30e490185ef240130e62f38c38985330a48d34c398bd2481261ac35f1d8501d6764915122c217d403a4c319e1a0ddc7464c2d985a30ae6158ffc985f3c2414790da985b30b41bb8ffb1f723a140be8fac985b43349018eef02fa440a615c377240930a68d28ed7217205f487849e593ca4182555ceff1d360d8c760407580ea00b465249e9a07e0c5481a4625872e0e6c3129390934753448ca829d20b90ce64d18fa5067102ee2a680ba91b72aac24291e290f321e446d45a9876e16a22fbc5f718c91da63b489e917b529964dc904b14ca4192612d099204a0d848a34c23843204d407c4bdf8b3a4c2a238c82f0712121c23849eb8cb20f5a1c7c00d0a1a0e3c1cf42f1808a099a177c2f105dd24de49b89ea8c531de431483dc93d727ac7b041d19f0e406c0e891c296e72dcc15482911d612b8e249847d20192b4e03b9576909f03840f5884e88e311c456948159f62063440a8ae297433c9c7c483791e29200e5d08802926724cc2be8bde948301dc5204aa581c2010c5524c2180ca154a60fc1a10105284e05680fc82bb36f40ae818c811f247c3cb808e93af032c12c498f9426263a4bfc9d712fd306e021815489df46048b384ef22fd306629986e8982b1a8455f4c0188a6062a4c6d053053a4572393c5eb0e4d243e45583ce91a33b7414790be85cf243ca8b82e682a323440a8419b87ce205c0cd485b931a52dc42d4bff829608725eed3d503152efe0aa950717b92ec689589cc925f1c944974b939d063fac1518f9a93e744f48df835b21150aae4f982ab1df60a8474d42ab85560a7c8464a7794ee3c0c1508e9c96cb10e44d84a5d86822ec2423c15301d11ff69038ef92116211c91b417d851e05f224cc7fd09311c9e016872680070a440014963852a2efa48dd17d172523462bc8b64904f1abc52e42e9837e0ba23eac3ff177903ee07d94608baf175c3ea425584aa209a465c52111a11b1610888ca801f103c007417d8d3a05f20edc23d03b51a0e02186c48acf4adc4b142798f86246a0a8c27902a2159a340c6810d0622325fbc647099d1b4e3698be297eb2014acd926697e72014377926697db191c22a8627058925f64be82c4887710ec5d44be788921b225eec1230a3d1b2622382ca8693049c37786c906912f664be82c8817f02fc1cd4a39818a28e21a5ca3b066e2f6a052c029014a14049788016825f0d341a5812f265128f61e28fa0899b133426484cb1479133651d84cd17b52efe389879296f7174c3818b7a943326044c5ca19230d08761358041043921c61358e99058520164028bbf131621c47cd498b86d60da47d44805900a262c82f83771f312f3e22382c88e0b1e3c3824bcd9276132c50649f193e255bc1b5836f20c92f264a28e2e978f2af44c64bc5952a0f045b349f1aade27c482b4a099412414a5e0c44d089e0b2a5dfc36d06ce0dbc7f74bb782d612e21b8c3711bc92e6e1a6834706952db660e83bb14052d962c18b648f2312cc25a879116d92c4e1e38b9b058929c679b8b1294cf299c26684c11899299e53d84bf14cd297e52f84cd0982311a52fca71097e297a5d8d27300452eb622782c4961715cc962480190020f3a53ec00b09ff387c2e98e5289f713fc27d431b87a22c2c18d85348d2f1a5c26484cb14f92ea607c84b897473f841bc91a8974310341a44475838e0b9a0f7c47503dd2e7e07c85e309692e4e0068d0d0bc52e2e0d58082813302645bcc097010526ce3e394e6865326cc5b48b91065228ba428c85125c52dce781828f21b12dc683091a91dae42e42fb81070fd507d643e81f496db082c2dc464f8c9e29ac2608c4496cb15b4634473f8e7e0d2a415d53d1055230625c87a111812a463798a9096bf527c37d49b993720dcc1ad8fc696b33b441c58ea296af0dec162492f925e3f9c8e28365222d2d462b98f06969f0a441548eb696930aa414e8e9c968f1ee438c4435886a2b6a5a2c40f07991c9e393841a83eb11cc83140b983ea) (q (ReplayFast.packedGroup 6 0x2c5c138877f25e6070ca2b92990b920c120e1cb1725e61dfc03a83072b2e211c0e14271946e044c02282ad04e20bf4a2b92990bca172418280cd11620b7489a82eb003603fc0e382f503f630b420b83e9028a00b47d8818d1c6e2242175c2d301fe0bac0fd43059282304418242fd81ae0c1c2c995972a5a2cac0e1c075003603fc5638b1f151a070a138ca370226011415683a105fa515c94c85e50b92412413893d3048a238a138cb17265228dc18d81eb11621a6489a827107be006c07f807703f630b43b48417028a00b471b8faf1122406218dc01b091e0c1603a801b01fe0b4c2c59265151a2c7a17ec2ad2b5a2c5c089824f050601d406b825d060e4ca4acb82fd0f8e161431484130a5a0f441c083050036304c07f8c53166215ec71b8fb1031a140427b9037220d0c1607f8c53158e2c7c6ce881503850bf62ad8a37074201d400d864d0f1e1f0c1e88381073e250c247801b18a62b1c6ce88151db10bd600d80ff00ee071c0fd8bbd05d7051458f42d38036071a138c01b00ee07ec0e381451c6e0f845ed42698a322112120c2690eb605920fdc07700ea006c94741d989da10fa0e4c61104e1071e03b88f0838701d400d8832812f1cbc89a40958df60f442cc831a811f34dc31b407d8e6206b203ac07503460bf403e407580fa01d410a82e501ae279c03e821f0482025408b407d80fa006c0478533038e356a047c08f012e01d4acf80cd01a609043448aa70386166a0e3c08f012e01d4acf80cd01a609040068689154e07640e1c0f50d05023e04780750222567a047c1a50a6614bc03e809700ea567c06b824100360aec58b93f925e607040478c18838301dc49441ad8146544203ec09700f9059e58b8b5680fb01d4120807d029a052c0898a0512ae1a0a03ec1c100ea035c03e89e68223035c4f3407d80ea090403e8b27035a05340a581fb0222059c16980d70c9106b603a8241035901f61e280750482044c58b88f727f2034c06b81c32b2e01f49d641c39756388c4be41c185d601d20cdc7870e2d04be62284bd18b503ee3a780f18f8e1de2034c0690ee607c2074c00d266a20641ee408faa221dd44ef407d91ba0b1203ac09705fa533c04788cd2b3e01f406a8097001a033c2cd93a92b2e113403a85290a5e03a43bf80f1125a24f409894b7039229fa078c01b09b227c2074c8cd2b3e023c06a93ad0b924b8403e8097001a033c2cd85290b964cdc297858f162e03c2047d4cf00fa2334acf80d5012e0034067859b0a0e01d404780e90a6614bc120801b252a15bc097862509b24a342778b6a81d3003429788cd0482567c06780d50b1e141c07486990a9a03ec0e341999d1241c2097c097048215bc3128bc926562562074c8cd00ea01f4006959f011e14bc2c785950e9a035404b80cf0b3614a429982410036543c19d92cb252a070c2ac80e91afa44d2047c0d5012e033c2cd8241299e23dc04740e981d2003422a8bab271e171c2e8805315422fca074c5d301462eaa047d2fb26ca29da03ec07d0332069403a85290a66025c46695972b3e03549d685c9011d01f600d80750a6601f46be88cd0a5206640d280972b3e2844047cb1701aa033c0068241023a03d42b1830b05c207042cc83ce80fb025c58b809708aa233429785330a5201d403e800d003606640d28241023a1a640028bab1f76171c2e885d3226a567c2a7808f0f9e24744e589c112ce305a047c77f1876527c5da813480fb025c58b88cd2b3e0354297858f0b2a1d340cc8241118e006c03a85290a66047403e8d7d226a1564274933505c225a203ec1990482047407a86990a5e163c2ca874d118e069403a8529012e11545d58921271e17443048775226a1564274933505c205e400d80ff13964bd46248ef10552241c1828e4480eb01f403a807fab2e2f0203ac8cd27ba03cc04b824111ee01f44aa808d0fda15bc94a8b1727f20a0c29782e302f203fc074807511d60c2c357808f0b1e01fa03ac097119a09049fc88f700fa04bc32993dd12aa02343f6856f252a044c299801b060e0ac40cd80751832544455885d90eea44d4247820280eb025c51b83970a6614bc0bc801b01fe44441b1848f215a01d402a8ec881d3025c466824127f223dc03e812f088e4f74079808d0fda15bc58b82830a6614bc17182f501d223ac0c1951085eb025c466824127f223dc03e812f27ba28dc04687ed0ade4a5458b85330a5e006c12e82b1072e0bd460c9511156217643ba91350aa604c462742f585ea0d8c887917106be45421b1c5a9065d0bd68f8919f06be448a097cbd9175609d416440e9803603fc074812f1dca47c48ea907100ae17da097c3b7119103a6887917106c6415203ec241119a23dc9ee93f9012e0bd4215807d01d21abc89a830b0ba20aec5d540e98856233404b828305c605e407f807f034a233404b8241022623dc9fc853305760c1c5d580530efe03a4101407f8856105c69d807b1186109203ec2f5034a233404b8b1704824fe429485330a5e163c2ca800d00fe04bc15d865306161abc078807d09d21bac121412f88560f140d288cd012e090408988f727ba4fe4141853302f203fc22a8bab12fa54ac2e885d30c12014c1839135025e0c1620b807b0fce2274182848908fa2ddc90b430588562434623903706090bd60d288cd012e2c5c12093f90a5e) (ReplayFast.packedGroup 6 0x2e43bf81ed01ae4f4c0e9c72505ed02e622084b2803f02e43bf81d301ae56b410a801f27a6166c15d830b0b82173434287248b9b02e43bf81d303da08542cd82bb05ed166e2cd80b90efe074c0f6800d01b2034428384532671166e10a80b90efe074c0f685cd071e4b449e9861b001a166c121461b842a02e43bf81d303da035c2e6838f003e0ac415d8a3525163d443d48bc32b7a1d7a2cdcbb90b35173600687c30c8a19441ee41d381721dfc18785c1089a11e205cc1d30b9a49fc0fb9437042a0c3c32d861b05620aec1ce881b294a516405c461b83a60c4a30cd4590b01173610a81d3061e1624a0386cd10be074c23c4483959e0f420e9c483042a196c9e98535042a074ca1b800d0cb61a1c2fd86eb0d7e111c28f459b888e14d4343851e890717ec00682150c8e074ca1b80d101b2196c00f823b0136141c13f86eb28b254fc35f86c1294a120c2cd82b5043a252a2cdc0d725a6196c3808c9d06160aec4b884eba6863072241c14b18ad074e10a865b28b207b4060951d03a6339c185821503ca191c2fd800d099e0cec360845883a708540f681e50eea034406c80d70c8e196c2fd801f001a4f4c15882bb057a1baca2c81f90b361afc360848303a6308c45886870a0e14d2241c8fb25161ea467a43e391824b821c7c78f2ba5085610a80d7003e045210ac2150bfe0c4a10ac31308a64d940968af1003e085411d93390a6252f439d865d26c2028c30c878b079d08569b2801f001a4d540058215071e186c32e852b118908561f18215136d0f8e00f81ad0e4207dc3b98775001a0594166907f0c410e3e1c787c3001a17343bc438f825a208400f93d30cba028c30c84eb09050cee3ba8773077227ea13fc0d92759007e006859d21ae007ca8e8277ab2e0c4a00fc00d0b3a435c32586590caa09fca2c87c5001a007c13b890e84ff0cec006859d21ae192c31f86590caa0e3c26786c126aa28449e08007025a09fc9ea880084ff21ac13f818a871f1a2c3c0433b8f8a00342ce877d21ae19640f6833a84f7103ca89827b03150cee9d5831285872b5c19d41cd8576073213bc01f003600343cf87a724da56b4347868b0d1a18841e783d702d208ec18981e501b203444588a9b071e03f400286c12a22115200fc00d04ee1e9c936868f0d1a007c189801b03d6079406c80d112a2062c2d380fd0fbd007e00695ad0d161a34310926d0d1e006c18583130b7e0b840f581e5294a1b04a8882cb058603f41f1801e84ef1f14a19912f0c9644bc3e2800d0c7e14ac32b88ab04ed195e3e2800d225e18fc1ee873128b109de3e2800d07ba18844a3928d04ee30022c0c1f7062202e605c82e104761bb226dc5f3101d014e029860310e912a63bf877d00a6180c295445fa7862b8c7fc84811fe5047e1e8858107ad03b608f80290c1e1f4c42e8681111a397c26d845f01da12a21ffc40107fe09c2324c5cb0b8e2b1470f4421a5865384a494071884201c231bc32b29da35b2312c1ed13e9187e15a88e08c1305e4041427192ca006c13845f780ea4fac2f2c0830225175e03a8083022d16a611995f3030d168e8628f2f21950ef603a801b077a03ba2cdd5cf07321b042674559881e2262090c559064e04822c9ce3119be33422acc0750036358c5d745578dfa209228cd1ef23ba12048f5450d8926568a18ecddf1b89098604c93e684a71a9c34585d7261609e20fac2b3183d073615882bd0315059e0158d08816b05340a582530046175405a40fd80b603f2086c261185d025e46882a905223aa204ac1f50e76025428680970efe07b40894097822607d43948739012a14340f081ed01ae010c11e800d02ce0f1c00d8a37022e126434c8563063a025c09481cd126225f4086929882cf044c04a81f50a1a012c06b8747047a0f1c61e81668a1b025416cc07502a507d60fa811285a705941c8885883eb0b4c51b8b17056a0254006804300ea07d45838499047a03340f68255129a1a6416c812900ca194c1e884278cae0e7a169c00d012a010c03a81f5160e192411e80cd03da28dc08b84990d32158c12a8129039a30843bf801b00ee2ef43bf8ac717962f5c98b8be283eb02540e1c0750383035c0a9409583861cec089809503ea070c15d801b0656109c0e04095838607d4067800d01aa01d41e8850d05760c2c15a8447218e02520fac1c3048a07d447b86470ca6003415d85430a32034c4a693ad00ea01dc16983d104862f941a08133177a472228cc1c30ca6191c2a18245146e07d415d88e3008e14622a1c00d0f8e0f7228cc94105ee542c244833a83eb191c32982b505760a0c03a83d101aa2c5c12288f70a32035c1858c9d0cda03c4595848f0d5e0b8c0fa4519861600344c985990a86133a0fac075089a257c5b882f303ea1c448e944ef8db23172276c07726622f6a247c24527cd0f863e195ad0b46231217ecb6f0eee557a0e1c11305fa034c11e81c3091e059c2e383e0891f070c16284138716090a19dcba320c10bf6209833b038652cc68a82fd078e1ce458988028827070c162833b071602341ef83e1a75a25f21efc5c70b9635021b1c5c9181d0cee0e18242863705aca5442658c3e099217ec1c305f90c165d2832717c50bf6162807524e2090a17ac16f087a431a175c6a117a10b7607a80f7122a44d2138c0771371070e0898045055a))) (q (ReplayFast.packedGroup 6 0x8342eb421b8952103c10d81a507a1086e25483cb1b9206b4020826b04361e740a981ed05fa12e406b945708b512e63d3821f051612a41e581531b92110425c820d0f2a07b42dc81ad2b2e1c9441744a9889e0104135844d0591116e20687d50d610a2e3d387950d4e1964020826b081e114c22687ff031506b63d387950d5606b456f879b051606b422d8adf049e1e5439886e90952007c34acd0d2a1d116e0d68adf0f36116c7b581c30346103c40d8041081a1a543668d911ba2374c7018d768d9b103c8a24695881e45146da445b835a4eac020826b2a260b2213dc04104f60c546c48d751b0e1a74192845a84f7103c521804104f60cf46408dad1b56179c34e899884f710345228bf8835b1a5437e8115035a1a543ce8795275209ea0d6c1a30d9a1c0434a8b45035a37446928041190a0fdc97f4701881e1a541d946fd8d2a01d40e084b28d9b1a5404141ad8d2a1e743ca8453089a1cc413d81ac8d2b544c43880408d234f24a0e93d08d1b2a4c8b0915b0ec2457a1cfcacf073e03546bf43e787ce1d5c1a184cf04ea2a82345c0490c062b9c299949e8d13157c2b58b8c8d0b01d404a83d68cbb240c26489ae8ca30254165463581320b2c4f3461981322f3a2aecae510090ef61de84d88a1f24dc49f438d8f1e0e3440144d389a615742879388888b1f0c387443380ea067c0c98a24859f1404395428b80ea38840a941f58566020a07ec07705363192061c4bf15310006061905103ea42ac8a1866d229a0a2c30880011d8e00ac2524001a29e030c828861900623d1c01a8fcf007244a400082cf001a07d4855866d229a184414585ed228636c434d8635112e1f4c22291312b2a10cc89c84a10166528407e87a103ce225230cc1f5215619b48a686110186414414584a522850b3e04c82ce894b01dc4e984a4859f030c82880ff03ea42ac336914d1d8e015403b82ce896f01dc0838c6487ef184425b880d0fae202c94d85f9050a01dcac78d810fd507d6336914d0cba453c06190510cda453414e807707ee44c40fe8ec722864e4c01a8fcf03ea499a1fbc3f70c32450c08384451d8d0fde1fb91288c33194430c844f1d8d186606190510cda453403b92d70c311a0e02b945a8cdb114c763866d0186414414d80770bf2111c8a19131020e31c2340c19f11d907f62f682a3148d032e2f680cb03f919fe2f682a300ae059a33cc6ff098519b622691288187030c328c6512251030e30280c3222644841b493b31f9d197634e914e8caf0ac402840c38c263b1c8a780c30cf645342f3865122524c34aab9457050642ac34e861100aa26645bb8315113643943f283071a023d1a328d14f07ef12248a140c3a242184c763914f01860114322914d0bce0fdc894955728ae42ac183869d15024392322c2bb26a90fde0618fcf0c263b1c8a78db107ee006c03a80952612035c154869d10590fde8a785f10186184c76383f7055a42ac34e8999109a0c5487243f7808a0bc404f93090b920aa4249847d229244e4059951f15d24b4c06e88b312260fda061d14f01863d1a30dc547280d186622091308c270ae45c5459b85662e2a2c0c075003609ba29fc2b9012912ce4f38a3088c72d3c69a4393a7a607b43bf873508c6560c37d41ef855a0f5a05fc0b9017e0e4c0f7927a863b05940db945903f107be0f780bf017225b44b885890ee64b4c97494590d2206dc18e8b5a872702fc1c980b924a50e4e06b80b9017e007c4b686a903da1ea47ee4311922611ba0f7c53f01ae57bc29f80d725a24f4c00f838f098614d411e831109660e4c3ca877f03de16049619507268e52942cd458181ae14d44bc851e83df08640f78e488a7f4f4c00f838f098614d41c987c50f5a1dfc05f80b90a7e16022e6ca331c0e3f7a2cdc049139116062ad845500de280c53a87a9031107be00682110412086434381ee8a7f10dc39289f11ea2337488844b3a7a6007c1c784c30a6a0e4c3e292d1017e4acc5868437089211fc39289f119ba3d4223fc0d702250e4e3bc874b25a202fc05c839325a625c21c9c77f017e02e418785c11e990c46376935883771c9488840bf803e02fc94587c32baa02fc94586e10dc606ec2e8874b17361f0c3be83b30c2609bc05c801f06220c3c2e0887906a6236c34e91371e8a11fc89341bb817e4a2c1d9861303760c4606b9144837702fc94583b30c260e4c0dd86ed06210e4e05f928b061e0ecc30982e1294a06f440d831198fa45120bac449059102fe20780b927a602fc4848535256605d43848745062216244f68437025a19fa188c0bf12124f4c29a8f6304ea1c243a292b3001a1dfca2c86c1099e180c188943b12e61662188c77f001a02fc48493d30a6a3d8c13a92b30d825164267860312ee24ec05c942b2b06186421b936325c22f342b895a6817f007c00687c30dfe1cf437186e1017e1d3c3a587730a56039c13a83110dda56049d5891f01b21602073c6ff146a49fc073431183ee3274178830a817f007c3e186ff0e7a1b8437192d9081e02e4006877d02ca151429f8f7d09661a54a1d80bf19922b94009830f025b035c54d40bf872602fc06c80d1123d02fe00680bf0622012409644b38dfe28d407395dd025a1d240248d4306ce21e210ac2af062502e605c82770c0209fa05cd59706264b4413f85c925a6565cad6801f1232) (q (ReplayFast.packedGroup 6 0x4822b4c2bb0ad113ae2758075251517a6945807514b1023e02a802d0bd618440474569881e23fa038c8a3114a227c2f486b300e218bc36f44ff8ee61dd411044e38c3a27da102c0f9096900fe01f820487cb0bc4187415981ce01d406b955480a3012412781a50e6a0a2c0dd402585764c34508815916b601440128645001619ec2ff91a709fe1e6c1f284e289ff30ac8d344e386ba449a0acc9c502b219ec76f8c3102b2271402885ff09c50f961c68ae50e8207dc1f244e389c63b7a1f2c3e50fb226b2271c733293e0d7476241598bfe1cec0ac949f088e1914003800b0576056427f8bbb00a2284498684e323a63d843b390c10a020404147833e89c70aec508930d1c760ddc02841598c8a001c15d93d502b21cec15d807d103e1cda0acc2bb142201442718645000e4f540ac44e39e8a0d947ca4159888e2eec15d8a1102b20144986830f02021e0c2fa850106ca0cfc14790a880a30aec33d8a111e364c342b440258576284433d89c509c63a3478d81010cf6138c15d89c51d1a191401280511f66111c39d9005199e0e041e745699ffa122c80d453d851e394429e868289c7271415d8a110ad2191400384e30f2e1eb414793d50f391eb60a38a268f3b3ed4860479b8576284418781588f2f04040838f868ad34e5476f438d871a1b043a08b1d15ca1dd43b981650ad223e23c9c01b00ea2a7a3bbc5170eed1e0e4df84d6883f1aa45154297852e1e4a055c41f015651da3c0c045060e53223bdd5971b79185602b8615051e556a3bbc9dd0032529a27cc4f923911d9e2f785f5234d1d9690d9241090a3e2204ec09901390b6e16d80408eb71d9481247078e0e1aba3a4c2b901051c8698a9555024633220cdc78303351c5e295877c87b72ecc3b443d987b61c5c23e847723da1d2439085f304ae1c5c23b951d008e38f491f844f08823bec904805706f240640f6843307b21f8c95e475381ba16fc07047498e2e11dc24092368e431c5c23b847d0e4247b23a2c60315c11cfe2c48bb88e431c5c23b959721191c5e90b913b07b6123491187210e2e403a395d55d28a11c860f680471c5a10cc0a94717a2760f6ca8e922b2b2e0de484143db87b6124448843db87b63e12040c1ad01011a060d686808e2317ac666450d8912143221dc1ad1549005600a843a8a3b082428e401d8ae6007235dc7cd25490e363cf838c87df0f1c04141c5838a0fba17dc06305f5036e02180db03ce06b435d470182922bd237ecaef05951bbe1418bc88d9b2c4c16546c580762e7a124c00d0491190629086c48877001c21d43dd801a0f7228ec2190a39140e35495390c82133a00ec233003904be09784c90a0512f659684c9097a2cba35ac489090e11cc91246b18ca62fda34ac075012a0f320ecc51703b11a364dd8b908cdb100c2008afe869b49ac26782750699193604c810e8bcb0b141eb455987b20952271c0750bc9014615d80508973407481684b909123ffa25cc44d0972113c74744b98972041c80e44b9a05612e478e804700ee110480392d72b263ea225cd02d09224072254c0390bda01dc14e89d688b700ec840442786aa00021f3d15524ee12ec3cb94fe87b7121490b406784d601048be806300ce22c21c9c44d031509a635f8268839b07346b6438981ce23bc439434983da1dfa073c34901cd063e0d68043031e0b245ff843286ff45f49ea43498d5217fc32c82f083770f441eb82ad15d5039e0dd80e700862c3a073c1bb024e045412e8307001a06b402180e70326067c20a843303c20d241bf8387069d0c760d6818e81cf049c1839315017e07b41a4821d01ce2e9c5b6831c86ff0fb41f387530ddd0c763bf868d10a1098ea1b926d041d06ee10d81ad0086265c0f381bb09e6565c18395db022a09740218263055a0aec15c8393063904ee296813a863b280c021815510a20e8410c81e703c200340d680130aa21d7c22a84af086e109c92c8e1902c204ee09d8a7484c7086408a80432b2e034412e800d035a02fc428831d05161ba49dc8c1b123e1cb427191450cce0dfa0ddc99703c2045400681ad0086052c0d181a504c6087407c82c9003e14bc60c81ba863b1a3417ed14519922db2145c78f0f2e1e7c18e421b83da1a520d6c1ad0516086c17e83890f3a103407888510ebe2cac36e8df287130b6417ec20d04361e540f685b88437086c0f681ad0f2a193210dc1ad07b60bf410d80c108ba0e221edc795035a1e743bd828b07b6116c2768b1b01ae160c58c445b85161e540d6879d0ef615dc2b8957087b729d42bb885085fb030410d845d051606b43ce87950ef60bf453a88510aee395c6d3835f1bd10bf667e80c1043611740d6804104d603fc03a82fd08b60f6c1d089e32ba215621edcb5b00820f6c6d58d911aea40dc35a82b919010f6e5ad879d0f2a1dec25483db0eca1d9c73144a9808235e46f68db5206e1ad415c8c8887b70f6c1af8d8c87b7010420683da88b70bf467e80c1043611740d680410f3a10343ca867b0ef6116c6eb8db51aee36443b283db862a0f6c5fd445b99fa0104254838308b60c542088d78895319b41b58d9488b7103c5f8857717d50bf6060821b08ba2d6c14581ad1b4e0bf433d8dcd06a637a217ec04119fa360c18a807501fe103c7278d331942020c15c8e391b9a278c60a421b84360a2c08a821b043e) (ReplayFast.packedGroup 6 0x104166424b8082092a02ec04100b9088e02082228acf0104951420f8082083a0f8c04103e105fe020817e82cb01040b2411d80820472240d355261a001c5ee447b828e118e36d84b887f30fe4001445d8082188c170441f8012235a04fc0410476105404f43bd80360ef2207d18124761ff43899236881b0d741af84b8879b4e14319408181022de20eac7bb03a90ebe32d82ca875b010411d883084a71ab412941d5827e56dc3fb820100de4afc0ea429182c21f04adb428d80160d0448f41598a5e020a086c52909d101c61418071010606ac038844f02b20a441d6828d2192043424b8f32875b05640868cd28523465414690da821b01c485981590506020c03a8389021a0a347ed856729f60ddc8cb410d82b2432408690da82b30a0c0388083035601c414882a7216a113c857810d8912252204fc23b0bb5025e1418b8a80e304340388097092e3ad2038c0971da20a0c038810d02b20a4404f8e6d0a020114a7c846282b3043404b80711da20a0c73a804529f2118c03085011d1504361d680979da20a0c04b82a9051e4c3486440979da20a0c04b8291261a3aaa04bced105064c3477540719da20a0c1d6809700e2027c73a8e8b2756118c65481591869027e04b8ed105060a447368e7d1952039c04f810d003601d406b869d166e304a038c3ad00ee3b4414183af052239b4022809f05e20434a7c8ea50b921a7423e849308c6198ca1f8ead16e61d8c03880b3111e3aba1d7c3ad1da20a0c73a804529f20ddc23143ad85520a3c86d848921a50e7e35f846084d70694a83420d855a19241334051a33e0144345820c82bb1664139815c80a30104028420da2460d4c8b341dd92be066423c8373041a47bc8ee8ff5090207748f5420d820a0774804847d20350776093950e820b143490c847b247101860208043071201d4050815502a6079c0bf40278d1e27f2001c0031fd609ec2268fe080073fb47f3800309223c42001cfe7000618ac1cf8b931fda009c7f28e831f3600ac13d8fe103ba011c05980df05c64e4c106402788ee3fb2001c27b1fc209ac7f3862b03ba1aa408a802705723f441d68fab052218ac3548fed0d3a179c13d8fe10c0a01340068da9112e207494d800308ee3edc7f280bd0cde269413d8fe103ba515c1838f11020a0e8c52b4027875a3eac7f6869d0bce3a0c0838a8111223edc01380611e210eb63158fed0d3a179c13d8fe103ba0e7c74182a9020e107c1568fd108823f8c30783b5120d0e7e13d844f1fc10e0e6d4837b912e0c3640e929b00050b6e158936084f709ec7f641dd9fda07747f0827b89123f9a0eec1dd04d711347f541dd9fda07747f284771fcd07767f681dd1e2212447f341dd84d6033c06a81dd08da172421741dd9fda3f9c246951d1fda3f9c34d826b01ae030403a801b01323a0c24782a9159609ec57e8b8903ba1f0484f427b808218acacb865084d702640208fed1fce044c51b8b1708ee12247f28fe1112651f433a421fa5921c42106c4411fc507361b3835306d23e5a0e0c099091d06b63e585b88337066c3b5415d85ae0b544d241218b7e22ec189410f821e0114050824f0ac60864109895b08c1043e02080450c8a0284127856301ea042c07b8213012a4c24133930d01ae171c2e49135021e1154a4e843f189a232c09895a6821f010404a820b272203d407b801b08aa527421f84d90a2e057409740f384da071a050c0f3014201d40e08ade81e701040288041049e01142b18127021603cc1058075012a32a413385c727220f3434286ff073d01463018050814301d40e080410416093c0228563024e03d408580f70426515c98388ef0142171c1bd92b3263d02ae05583c1075e2b0a055c3ad15b902860859309260e17fc020853f0591023e33280aa8083043c047804104d604840508bac82431e9c10f8795041a175c3558114821f565c04740a1889a023e090862b0f4e1e5408780c1035a18bc22e8ce7039a184c353827b021e03040d68ce705b61e9c3ca81210c560734353861300820a445ad840d081e03fc03a80d707a21c340478ca70142322216dc7a70f2a0484315810f018206b467381cd0d4e184c22e804105222d6c2078d6d2ac603fc03a83d10e1a023c6408c7506ca32aa0e6c1cd021e03040d6845d024218ac3d38795081e1a9c52185f5008236d41c18d94839b043c06081ad08ba048400d80750bea103c6da8def0d3a09ba087c40d021e54f42c98b5a821f043c2b4830d0c9a35b2087c1cd021e02640e682db0ad2043c5ad840f013645144e84569824218acaa342db824218ac3d387950d4e0452087c1210c56010413582c90316043c08a41cd96b6073465c84971b1107360208315039a0c3c090862b16b612cc66282b91912040416d41cd80ee10341878dbe82432d6c0908cdb0242073406081ad08ba344c1ae8daa824304845ad840d0ad22a5c2c94569839a03040d6845d19ce15a40d685f4839b37b40e680c1035a117467c8ce71b2a15a41ab8db4839b2d6c66284971bdd048636f8ded0d0603040d68ce70ad207340908db48dbf010420686df018206b4a86845d19ce01dc3a08d871b7236aa3a0c569039a1d040908d768e8301042068411062a2e546c846df96b6336c341c64d094518be06081ad10ed17d62088cf506ba36420e6c1cd096504860fd8077081e))))) (q (q (q (ReplayFast.packedGroup 6 0x1744237845e84a7028400680e9017250dc0ee801f24da44bc08a825b28921b04370848283b3028405c801f24da44bc08a825b03b2077606889c70929076605c8307092a07dc3379507062107563e18623285e0b820ddd4591939063e04882c481eb03a4189830f0d16529417081d5061d03a607a81d901d202fc00f80a1001a07740c781ba83bb076400f8a4d01421d7c074838f0986307436d877f01720c3c2e084d68377026c36840e98efe077407482430e7e01dc12980a127a606ec26682f6837707740dd80e9014202e460e875f0db6239425c83732391094e3e280f5001a29342e7877883bb077407a82bb149907760ee80b928ad0776050875f01ea0ab415c82bb08aa077461c81bb01d20a0c12985290a2e0f440c6877b1f620e04308805503924a6c44b8da916ee391471b85012481094e9e980a1074206ec07a82b9057611540ee8c1d14ea2a4492c41dd886202849e98725086e4b4453a9259099613243af84d314e506ee39d81dd017206ea0eec0f5078e1f0c07480a1001a4f4c0dd860704a656b446283e107ba1d2c0ee82ad0c5210e449741dd9c96076e6078312837703d4050863681d30e3c1a480f5001a076405c801f0c0e0c4c187877f0092078c0d28b110dda06ec3e180e883b303d40508443014229346b64135829a0eb2085c00d17bd03d607a80a1146103d6050801f149a0452079c1690759034e04a89e6814317dc06980a110be035c4f380a10ed6042c92a95970bfa1942050c76b021603d410980d301ae0984006856313ce076c943858b0b8e172c329845503b204d432880a101e504d60ee80d713ce194c2e5876b27a6006c276943b0216086410980d30ece00342b187830c061dbc09a85390595076e066846b0b12308409481da8b17035c3b593d3003613b40ee943b021603d43b3800d0b161e0c0ed832b27a601d43ba877302ca19c42d687050a691e0eac181ed15be071c2b889f28b17035c4f3876b021603d43b380cd01a602540798255222103ce06b89e70ed6042c04a801b0ece071c07984110b1507763b580d30ece035c13095992a1a1abc2e494a5253249540ee476f82160b1408782c88ed708f404c811684c308f41304767847a09849e985f701ae08ca3a0c0a1071113ee27d8b028e5f2dec84a818a8e2328ec00d84ec8e171ef4a218b4a8dfb3e1434e8f868dcf17ec1dc84ce82e704a402180750d2600340f081e7129a158c0b9811c863b01d418e421d9a9201d44e6419d808604a49f7821d01bd064606e8191033a105231dc54725d21ddc1fe4631a766172c99b85290c7516962f380711b45168e03b829b04b1152e34e84a8825b07ac0f2805d0259139627293330b0e343228ac3b31992242225bc5a50b450be6226925285d33b4c76684911cdd09d602b84b6846701dc1ed41ff87b248f20eac011016902460068091010a0eb20cdd3d30dd104f617c802927d21d7a013c447089a009c60040ed8c5601c2014c02900362702045c02309be208a014c029011604f400d81c700ea2ae41188c09076a309c41d888709924ed4373876f162a03b4ab8413d8036071c03a8b290802100c58a9571047a035c9cb94a519ba0c4a076c2e91809022e2968c06805300a460380751572302c1e080ed003630240e390dd0132044c12288f7022e123c046813c8053066c04c80751572302c1e08231003630242648d9f1c52071c34e816b110622dc01480950d9e2d1c3788787011655c4594874f03aa059458a8775047a035c993402980ea2ae460583c102d6006c0e380ff130a261c60482830052300c6cf809901da07fc54182cb05922ca45f4825d04b609cc3d5827525662974124419b80ea2ae460583c101da26144c3801b18120a0c07f819b180e13246cf80291c52300c0b587890a9619dc1ec9571104e2ca20cdc09900ea2ae460583c101da006c6048245038e044c9fc811711ee02345fe84bf230604f604a885f08aa52740878bec81db03b409e865b00ea2ae41da801b1816075458a80bf038d04f603a809903fe0ad404a873328b217eca4f83d1146e23f2076c65b00ea2ae460694b1106e22b441c88b708060ed4315801b18121efc60595850cee066a014c23302c21bcc3db94170a2a5034441887f00ae22dc42b81610de608cc28a813d0f6e52fc49187b1281a1acc318802901da391a36fc23926d91a5634d81fc8b4b1694245849721a9169679a84891e6114ee10980bb0a7617644d842118422065c2d2404180821a521c6c041071909a602082688517010414544f3808213ca328c0410ca11a16020868484c701041314433808210ca312c0410c4904b6020812c80a70104029453f808214fa19dc04106750256020809487c301041f042d380820b4a05ac04101691aae0208ab0848301041204069808201a2353c041109d1a6602089508d07010437e467580822a22334c041128d199e02088b08a3b010428e4665808227ba326c0410e1518ce020896e8c5f010433342178082085a311c0410cd1184e020872e8beb01044ef45d78082238a288c0410a21170e02088d889ab010426a45a780821e9224cc0410931001602080048b4b01042e145a18082169a2ccc0410b4906de02081b68b2701042d04551808215422a0c0410a81149602085248a1701042854415808210521dcc041077115a60208698859b) (ReplayFast.packedGroup 6 0xb8c036844d110a011c42f865101ce11042418595081d039e039844d008e217cacb865100da14b403a8909110a01d400d84b3066a437406b8b8115fa25845c84073808e217c0279597048a28dc2eb925501f60d8a036c06d00e614b4023885f0d0902a603a83d680e7011c42f806d012a01cc05481110b2902a6036804701ce217c04a80750e9a56b41a84073808e217c3bf811f01ce011c42f806d012a4c3403a83a1089a0304220842b146e2c5c098869300e6216c5a480a90fb501ce00d8bc700e613642cb4073978e01d400d94750ad2115c112871b00e61f049d888810ff6215424d849d09920f8457e84092a6504c62aa85530f3202cca548064823f011c42f806d012a0442073c04710be01b404a80751682011c42f806d012a4c342268441023e013c21980410b1e04c4073411f80da011c42f80950222110403683fd008e217c04a801b24aa11342e3811f02a2136498685910866165a0a8c5c7008e217c0368095261a113403893910c9208f41c7411f832e0544038823d2721039e1fe80950036165c5ac84d880db565c023817701be03740b7844d00da039c08f885f088249542e385c90b96079418581632af2074c29a85311939074e185800d0a06013c3948739078e074c121801308421b3412041e583c2079c0d286830a6905de058830b089a21ca0b7c047089a01b4162885f0882149c29486a907a20e445df820481cf047c036800d008e1134220959724aa4abc16285c70b92019c0bb83e301ba037c011816f009e07ac0f2830b0b1a154426f83e70502039c4df43e3858a019c2df86a70d460a020bbc3e3003202bc05980ad2666233c333850b02ed0f8e162806701ba27340f58b01050228f429a411f80da0034023844d2b2e0b14296811f24aa4abc2db80670a4214bc2e384e5088607b40f283e300460a04231c38b0ff10f8e20a81778d4605da102c75f183a1ea4231411fab2e110c297806d001a011c2268441047e14842dc92552b2e1e342e485cb058a047c0f0933724be1fbc96987910aa208643518524823f058c0f9811f0ba9065e3448197170d01b6226806c83a7003499983e325a608140e943e38fde27543cc83e2898720bc58789f08867011c219815289772d3425f8b54890751ec5c6857d16fd11861b9837509710d461a883d6884f0dbc21340c381862a7a178c2f111cd110e02387528043008456a84c1141510e600187630eb50f3614e85ed079910c603b8a0087c32a8c33b8a9e87bb3c547fa8497203507f67eb83dd1fa611341ee81fd1fa50f762448fdc83fb07f42278e8083fb01dc7ed8fd70d4211047ea81fd2b2e3e62180c3e107ba565c7cc83011fa10f861ee95971f32113422784411fb63a047eb86951fa90f767e984891fad0eb636e84b8871f51e41214311828215d438542f187822b0216fc45d061d0b4e35482638caa196448442618ee61dd40b242538eb22024514422189d23d8c96141dd89fe36820ecc049277207560278156837f15549508da10bc106ee9d385fb0f8a1e120d0c0950581018e5ff8062832f15dc5c241958d8e157c2bb8ab683233a2c742866b1cf5063e02181911685062624984892115059e1b991a8827300ac5cc40db820a1462031c193033e1054006868101b6018c2b0412d866e285207ac0751cba17ec3718603013203a693885e481cf00641a082e081b30edc54740a7878e0b02050c22104f9027e847918506da406a042c00d0a89017e79b807080bb2f7c3ec404f80ba013c259405d80ba50d4050804f1ad90176195804f803e013c05f805d05be029a02ec04f017e03a4006805d275653ec368405d809e02fc00f84e1017203a4050800d00ba1f0c3ba81dd031e141c04886d128b20e2407a405d809e02fc11d80b901d2028400692d900ba04e436883890d160c3ca0384950ee6078c2e180f52716516202ec04f017e007c27080e90c0608ec00682c9010a17540d18197013e176c0f9802305161dcc4ad81650dd6167c096404f81d20174230805f009e03a43ba86e102d60ee202fc05d01d2180c02787730eea007c05094f905e2002418780d900be1baca4f83b9294a399206cc775001a174c2ef811480bb0174053c0a1003e01b6354811480bb0c2c074804f0ee61dd42ad83a1003e1b3c05093d300ba017c0b5912f02ca29d460e86f1168e22f4443938880bf188c13c405d8b7e003418980d9009e07940f5801f00be0b1402e8023061603a43b985c70ba2174c17094a506823484a4f812d0b3e135202fc04f062607ac0f280e90ee61dd400f80a109fe019c13e80a705a61a0c0b5404f81d201b407383130616013c02f9271294a06ea02fc0b900da03a4073830b03ba0752027c31301b20c2c00f80b91e020774936912f05c6028400693d302f208ec5ff850702c607cc1d681bf009e017c0359407097634ec39287e302ce3bc2073c603055a54c417881f680db02e40ee801f24da44bc1d080e90d9e0284006811501ce0f2c1e28c1d14861eec37a81891ed6096c283818f075a01b42188719117a21b49fa852924b1063e93a874102c5062616281950342058c0c740e78172077400f926d225e0e8407480a127a6045453a8a0301ce0c2c16281d500de30743dd875f0f5215c40c440e78172077400f926d225e03a4050800d0c06076418780e704a61f0c13192d90f52)) (q (ReplayFast.packedGroup 6 0x68e0d18270832b35ac0ca8cb68347013c5f141959ad6013c1ff419389b20dc2014c8f30051052e4af82f310f646e209ac135009e052a0adc063047607ca0a5c1350296120c0ad81930afa20441944193826a120c0ad88111381056e0ad8b830aca2e1a0adc57d0ad62df20a5c01b029615f44e0414d891e2dd20a5c01b0d1904d609a8abd15ee160c5c141358ab6249409a8927029628a41e183371711052e00d8c16826b04d42b6857f029e2df209acaf70aca2be4492814f15f504a61d082d3023b018c36840f98cb200342598313061603e4415845d0bb20d3c3198013142503e61a18993006503ce023845481a7201ca0340818806269a020c1ed00c60104040946d075614d2066d46d1d3e14d2040c04103da018c02180d30a6a02041c4804727a634645878470810301040318535001a07b40f380cd010206b434240d3801a1cd407980d7019a020406940f380821cd429683a100c60d2409b925914ea2144501875f0ae23162020c1eb001a010c58780f302e603340408095126a0102079c5210a4e03cc1d08077009e018c09b843b02b624cc21884cb0b522b4a079c0d70712018c02185210a4e2c3c18580f901e61c241e840f9809e035c1c481e703c2003406881ed00c604a40ce824b10a626fc22c83d50d2210a43e7854081e7149c06b838903ce07840068687023a034403180431342295428f82fb088e214c16283d2816f4fa498640b5a97e4da42d74063816e018c18580b4816f02dca9e80f300c602d429780f901a23274348804f0b921764992827f2b02080c0ca87a281f302d4031831281e7018c05a814b2a1e0c4a031c0b7016a018c0a6823b00ea099c1c485c903260b7a05bc1a5016a01d405b830f07120c2a05bc0b5037a018c0a5823b00ea003416a85610496169c08a83930d5102d62598063834a14cc03a804f016a018c37480b70ee229ba05bc3b7233102d627080751add018e05b80b5026a03e40d1804f0dd2138403180f303c614bc03a8c5d14d214a451140f3826a018c05b80b501f2068c02786e909c203cc3b187611ad5078e36e80f3a2ea3b548cb83031ea902de02784e100ea1aa442840b5816a01d402783b706f902d603a800d026a02d41398561029a03cc05b81a300c603e402786e9026e078c18f87c1065e10cc24b823916160e8c01444338dba56141d1c32514d90cbe36c800d04e615840a680f3016e018c2488764863f14bc18f807512d6013c0d180f9026a02d40318273001a15840a680f3016e078c3748101090a3bd218fc6dd076e31720f1c6e90a5e078c18f86dd09dd0c7e7bf84771f11078e37484e1050601d40bc87c103c60c7c36e8f731f2639e430785e70d3a241a18fc3b714d9078e3748137046e078c192802883c71b742b98f7f08fa4b1205ac1350346013c374852f00ea2964516832f074610cc031831f1c3608ec27281e30b4e02d418743a387460edc61944e58dba2d4207cc529026a064c0a5814d001a01ac07c938e826b068c27082c881f303e409a44e18cb6196429780750a52013c4288a75183a1f7492c44df8d52196447a40c98b960322218c1fb0861018e03a80628423082410841058d6a041201fc2b9007d13660b785cc84d3171c13444d796f2168226ac02b0b4504e601c8138851b006414642db8bfe0b6a00ac013002904f6361851c805300a409e434d84a20d32029c24f00a50bd600382f485cf548c17344d396660b2a252c29d09490cee2fd833a899701dc45a406980d25442134c5d316c9086610c826884eb0a6c13a40c98bb21b0448040c7818e28fc0648a1a8957111c9f2449d80ea2422100c20109390e963d983a48403006c38f41d7910622043fa87fb030e08040eb449d971e0c9c5b3449b8d6e0f242ac44578132246a057c099117602c40708257061502b65bc88bb131202b4057851084f70db41b3827a886b0edc53d4433876e2fba210c3b5151d0f2602483c887c319bc23c43cd8c220f320a1c04902860f260218312860b01dc1824143865612cc09b842108660694a3c804f086a050ca7683e082870cac25983c7028653b41e441438f6a01dc2018143133510d62188a4115a6013c03b831912f510ce21084b3009200f40218075279e02540a9823d009e368437487330d051086259803d00920b2c32c8d6d007a010c08940338c7e253a018c033007200c47b24033806641c220dc7ef0d6e208a207c6612a6910260a983ef809e4c921f3d3d51d421a921f1c6ff0b550f8603b8dcb15650d2e03b834a879301dc369438fa612558c29f43638ba6172c13e88fc86af0b8c1a8c6d71e150b4630789d885030f241f7426b800612ac1b6835720890906024826a83b304a435f81d8844b11343f141eb834a054c0278d1883cb055c0aa804f1831074e503841a832f02649a640c7818a031c13841778dd20eb20b7c36b06d212e20b1c8b90eaa1d4432141518a9e35fa098c131064e2b6a098c0290869047e4c88a6a822300e459e4035806e00d46fe40e7a5160f440fe406d808e113c0894047889e1134354806d089a011cacb82ca808f0454acb8075003601b4023885f089a194444280e7009e10cc08881fd21ba20b2088c9090cf20eca073c44d008e217c32884b300da1134442804710be194407380750036110406b811109b252a431e865d182e4374168411181ae) (q (ReplayFast.packedGroup 6 0x142c4d44131814601942ca877514c201f2083c0a300d21abc398858919de4b8418784b281f3028c034807d0d5e00cc0328453089a1cc4367862b0b1a163c23492e908d6007c11192cf05de004407286f105fe03e414f828924a6187c25b40f984022d4c2d98a1e819b013c2c74069814603349708b090bb201a2066c0a3019a1abc006830f01f20cac19d40f9814600cc18787750cb2156c03287310d9e18ac30986f106961b7c41a40cd80ca196439885fb0dca1f3c2fa40a38e62028c37440ab84c625b2051c00d014616743ec40a380ca00cc223844d0e6201f405180db2bea1c92051c44d00fa234c323800d088e1cc42fd80a30156133c96986bf2542084c5db40ab889a234c01984a3003e02cc06e80450cde0c2a051c0330946007c22688d30d5e00cc05980dd008a0c2c251406580660034223844d0a5e02ac03280a3092a1e4406693d30f8e343406d95af08be1b54010864f028226b2066c44d00ca028c24a80ab0a5e1484019800d08a6111c39885fb03b606f4372814919de0f54066941322fa08241b140a380ca02ac297803308a61134398807d08f21ba42da93d322fa0f9c0514065815614bc0068453088e113439885fb00ca16dc03e853b0c7e1a64051c3d703150196055852100660034223844d0e6217ec46980b301f24f4c3e38d0d0b720bb4103820b00ca4bb405140f981561cc40de8cef09564b82055c447089a1cc42fd80ab11a603e408381312a2e1b9467786bd25a61554103821327fa16e2098c0ab0c8e00342fd87c70e2d041e97492e1029e33ba07cc033094600cc0558731089a036c2978453121603e4083830b057628344b640f98cb200cc05584470f221cc422680db14ce148452f86f30a5e008435a84531216234c2fd86cf0c560c1c69d814b0f761c5445e886d29c609d42f9835b293e449a055c5b50e6205ac334408b87fa4ba2019c0330036114c39885fb091e1f2c355403388a6044c12884470e620c6c128864700ea111c39885fb011600cca2c92e104a6013c320800d167e1afc267408b8bf61cc4226844708a6094432381a9003601d413c80f90156036c357883f25c24ba42ee8173011647ac09880750afe15c4677804f1515022e22982910116405c249901a85234a0c77e408b889a036c059828300ea03fc229807b0fc21f9c94d884b05220db40c482b1008a14d417a808a8523111c9059239220a13f44ce908f0562185486a40ab8156036c41f92e125d217740b989390362124c4748efc83633b940c08ff482e701d429a804302e6106a055c0750156242c1298181009e357c2c7800d0d6e010c6a484748157030403a801b0d5e4b8497480bb0ce633bc2c48abf098e02ac9948a4b0f7a050417881b1155d09e607788c9078203e607c8970835306a4128c01b00f9076e229844d0e6217ec0de86e502921f3439783b8833f1224766406780ee1a7c0ca4029864e00a200ac2510c3a005429590d704a2187400a852b118a4d8200ac0150bfe17240ed40158bfe09442e485cb0d624f54189861d0e9e09e4ad685fd002a4b840338075093a0f5c4b840678bfe09442e485cb0d624f5418980670efd05fe0a9819f02fd07c600685c503e1017602e818a823f047c1018291013211fa18bc0f302250a4603a8adb062e314459a82910a5a0fcc6304291862e314459a807515b60a4462d4317966a01d456d852118b61f042bc8316807b03dc12280750c4a164c01e90ce865f054c46f81fc8653018c99c43219f120c8479341778eba05da18fc07d0bf639740c54319a5864b347b186168147028c6be886886071b743a183fb15b10b9e08a8b810f260b9c5c4852d04020c0c9e9831917210c0e3c982e7171214b410087bb15fa04d418b42e78f260ed417342f38282075a173c7930fa22ab457e804f17210b7e34e83f721a904b6096923085af49a45fc832514b50b5610683d8857f050c5874253a61e0b9c2c641a9888e0afc32d8659022602540d48cbb04a61f2c6b0866884a7196c15a82bf012a01d43298b5e835305aca5480f9a8b24b82019c7310a69002e005805d0cb227ac1e781a51832104c4f581a9088e19641e78169103e002c00d80f90e6d002e32c86450cae2844004800b150a0c3c32a800d0cb2207c1eb83cf0e6e092c01982d70f15092e2ec834305c1028602093ee80bb0174542801b009e0284189865906fd017654280a10626013c00d8d0d001a0174203864b0d5a196440f838d0e6d06ee36f82528143101c32280070f8a003432c85fb0e66207c61f81bb044602843608800841b1a74101c077032907b60f690a10132080c0cb90df089e114c224920524a2490490880710d42122c10f8f95062a2134885420388a6080c8cc809b0132494429792410d520a9c4ed4203810e07b485081f5813200fa0f6c1f5233206ac0f641f584ae01dc14c844f09ea4814212880d0fae114c92884492482355c90841ed889e481401c808303ea0afc86f92510c22129492041e381321a1209fc07500360cd409f89ac83970f6c20284bc837b1cc49cf40058026072c00240c98192129a0d6c12715da018c0ab41a3841a001c53e4195835a2f846b681fb046206545e986f307e6102c0d14195832a38920d6cd8b032b06b42998195076a2aca0d6cbe1032a35b41e081fa832b06540d6857904e106b6027857717c5) (ReplayFast.packedGroup 6 0x61e00680950e6a28dc03a825d03de043c380811701ea091437d40bb8bee026458b8a3700da033c06b80d500ea006c4aa80bb003e115416582c91882189c12e895b099e1d5c60988df000502ee04c8a3700da17dc06b80d500ea006c0c3865b065e047c13789c30dfe181c05d41878bee035c0368099162e033c03a801b030e2f9c1838e1312e225b4437824722ed061e03692f5050605dc0bec0750036384a0bbc05101fe45cc1368e0082bf01d45fa413d9656000a05cc075017e006c1978153005207f203ec01f012900ae028802b027a02e403e949700a104f605c82d88057014405180b70056012c0ea8747024e2352015c15f2a4200ac0bb813d22ae47048e186a9041a0c3c7098075071104f68ab91c32382113c3548ac7041a0b9c0d98287022610d2015d1c32a4247042278edb0056470c8e085e7089e3b6c30294572a622b1c85e813d00aa36a487b889b060e1f947ad828728b505dea9091c12386113c76d802b8056419203cc5e72502136a015c02b0bce01dc56384d500f2136a0afc44d2b2e41942278edb0e1a01dc8e091c3005627642de8ac709b502de02880a302be1104226875d009618c40d68403238246b48de91170bce107430786b9049a02dc30086e9085e1c3420791b2816f012c26191c5016e1b740b2cac7023d057e3ae804b238606b48a0835306be461468c924082bb1aa4189820c80f320342de807882932f04259413d8d3a179c1c140a38506014498680a281db03b415282a71df503b676682a92305028e028822500a21144050c09712fd014605184470d520144838919f01420d9c8b340a180a2467c83880a106e63fd2050c051027a16fc189815d014101468cf813d01da09740a4916700a23fd41bb835d23e2397489140518292459c02891f106be2c44891414986d60da48f880511fe903b60ae81148147052405191ed0d52391417382a9053a03b4772841920e1028e0a4815d022a028c39d814907ae028c00f91f1034a3fd40af837920e1028e229818b02924f54008800722ce0574006813d014617fc0bb83128147062c0a493d50022001c40f84e3265618748b3815d001a04f405184cf02ca05de09480dc82cb0f8418740a3829204f412580a282934fa40ae81490136280c3af87a901ca3fd20a4c455029241c422a919f003e0dd48f8415f803e47c433d8ff506ee467a0aec16502ba41c407f80991dca05dc0af82ca82ef026409e811301ae059403a801b012a007c722947911be3fd20b9c6272939057e0b9815e82cb0574838807501063b9414d801b05ce39140ae907102ca05ce2f991ee82cb0574838807501063b9407f815f81fa015c0af415d82ba04f404c811301aa3b9400d816522ce19148f68e4505520b9a0b2c01b054a0b9c5088e4482bb04f404c8113233e035c58b8a3700ea006c12e815d055a0ac48b38e450b02384c609827319921bfc3ab828d0699057609e80990226467c18390ff1dca47bc07f90c502fa47b415d841122cd04f609e84b300ee19640ca91ef0cee0574027830482bb057425982b7056a459c32c8d6d03f601d42fb8b070361057e22391d482bb12cc09e8659029235b40a7c099003e068209ec13d23dd052615d91670822467a09ed1ed0d52083209dc01b060904c603b8b9681f301d400d8aba81cb05e46b683c902a60554573804f0246214407c80e524b2058409d83a119924512072c0f902f2054c02788511ada0f2407286ed15ce00342ab85230c5a29d44298a43228a057a07cc23102f2054c0278851183a1ebc6b683c915ce051426e8b05148649649598853008207bc189407f828a05e407c8851009e04b4306807f183a2db436d813d05ae50c4098413d809e04b40a283f8826329d43dd8575133e4094962849703ad01fe07c8851009e04b40a2811502621cd403f857f1ff240942449016826303e43bf885081f3051436e84b902ee05e42be9025026229d421180f90f820c0c96284d105ae10ac24b87230e5a538422f86751e3104c60a28148820f041c53a85210261041e26887a90ebe280c07c810710a104c6274925909a21d7c501814f009e04c409686f1027a144c1d082fc829f35b407287a90ebe21440a4c52d02ed04c63af8115009e2b343e3812d02ca05ac2bf810714ea013c3068d6d01ca13443d4875f1406148c92c84e902c204c40c383a1228a33241048219032504c608a87f10fe6219c43086f70a0a290c36783c70325041e027812d0ebe1f4450140f98ae61b74a7e801c81cb0f24a8340d9828a0eb205dc00d0736250c0ae92cc81470f94185407d88860c4a034c0d907761082032c59f041d017615d83d6806b1dd43744033806a3e7200fc731088e003403280a3003e00cc02e85950b1e1dcc3ba854708ca0b34373868f02d601f202ec731009e1ba2019c447003e028c032800d0e6217ec1298917096a1afc109804f119d007e032801f0066028c2fd873104a61dd43554033814601942fd873104a61dcc3ba82cd0066113423c84530cb2013c8be827d00b9007e051806500d202ec07c81070b1a4ba400f80e506ae0f6a07cc0a300d201f403285950eea298405180650b2a1cc401980bb189601a403e86af0d9e18ac187855b25c2088c37881ba8177028c034807d0c7e1abc05d803300ca114c226873101f2041c098830f22fa284c13e818b063e)))) (q (q (ReplayFast.packedGroup 6 0x68c7a081851e62074c7c284471ee20b3c420929b051e0c220d1c3651f11063608d80310e1a180ca4f8f5b06ba3d020aac4471ee1025e7ad83751e4d023e35486fd05cd00c60478155003e00c47b580970e6a0634100403182aa007c7c2808f02f2012c7a78031032e3cc430882952636225c94d84491ee20e9c18441a18012004404e403180ee05540478f4f1e4e012c00f8f85054217ac215803104b220343eb9509030d05560478453011e05e40aa874901060636025842b00623c9c7c282b3150e3cc437e83cc82ab3e140258f89011e05e47a781551e4e065c798896306b2226c7a08849059e219478a418788923dc20aac36f1f11023e047811b9e4e016400f948b1f11016602c8f84811f012c739802d0856023c7c4811b1f0e05547c281871e2a09047c0871d0d6622bc3b18f5a830f012c167836510863d043eb82971e62061615681a282ab046c0478f890cf6057478a411b811e3d3c083cf8906d63d6a047c24f009639cc01681790856007c3018f850bd6041c7a781811e2a012456f81d902aa2b9c7c08cbd0dda054c204828b02363d04027891f049a1ae49dc8da10dd21af41a3852708aa06dc21f84ad2a560b847ba8f31011e3cf2083c04b003e3e142f58e73005a07ac78a8145085a210c3eb8f8505521bf42dd404b8096007c7c28185020e3c9a0c2d5971ec905761bb8f5a80973d9402595971e4d012e12b8f6502ba2e8402581ac82bb095c19041078c56095c02cc15d1f0d00fe13581cd03fa0dcc1ae9042803b1154293852d013214cc037808327d200fc3af8a0301ca108c3d49259140629d4721801c807f00fc299845501064fa404c8d6c807f14cc22a8107032e02640418089007e4fa4141816100b206140c387a92031061e1c48e08830b020c0cb809305060264386869d0b76225c24b8185030e0e241874187830e0c343d48fbc830f065c3d48fae830b0c1c23c8f4f017a0f8c13740598e1a482c91e818d230a435444b8059253607241c09144820f14cc22a808327d20a0c03b81610e1a041c0d08187241648f40c2908e830f11540418283013201dc24981a90d3a16ec08f889d102610940cc8ca303122ec418581870c36229a0d4c0830506423491b81ff1c1221f45d88187061613dc30d901e834314cc22a808327d2041c141809900ee058438681951aa6109440687d7031a125c10682d508b63e120c6d20b2a1248f20c3d0191f3e40040c2c03905a1041e22a8533013214b429381610e1a35b40838185030e062e2448f79090e0bfc84c81af1f4d061e299845501321ea20c2c45501060a0c04c807709121094243880d0fae061c8ca836d0309061e35085ba830b38248148bb12499041e03783a105021cd452184230f52280c3af9259020e039483b8e4311ca12a40c641618a66115404193e9030d00760b0801d0309061e29684550132391403785270846280c53a925902c200740c38184803b280c08f87f511060074428804f0fa204b20c3c53308aa026404193e90f51053e4e7901881db0b241c782c481771cec005409f89f2000a03dcf6309d2523c9994069829e0b1202fc07505c602642fb80d7019e017c77e8b1700d23a6c1838edb1d76198c03d8ef700da01444858291048e0fb4595875d013e3bfc05d81531d0d02ee77e803709ee19f400f857a813f01d41af8ec12aaa0ddc743407b8132017c2fb80691d3601ecacb805080f7026420b863b052101a603485f700be033c06a807b013e217c028409f80be02640348257082e0a4430d830a80f7026477f804700a20a441bc821d1d0d01a604c805f0bee035c034807a8117011c028407b9dfe095c03a83791d0e22fc55540698132017c77b85f700be0264023801f00a23bec33584f703863a1a02fc5f701ae01d40a980bb00d2017c2fb806d019e0b8c04f807b003e014400d84470e7635f4045829b211e0664447818881174bd407f8135011603b4a8f819918e22412076c0ff211631c4903408b9abe223c80b407b813e02ec034805f0bee01b4028809905c6263c09a801f25ea01ec2238177127206046af85470115027e034805f013201b41718187131e007c028809f0be203fc50c807b0302111c076418780d21cec05480bb83420264034807d0506017c036805101fe0b8c05d92f5088e05dc03d818101db3e7c638900080f703fc03d933f0fce3e7c848884b059d02ee00f806980be01b404c80690ca20b2c0f5818a80d301b402880bb00be354c78082e301fe1fac0348099128901a616f90d280bf02ec03685f700d203b40c3805f158e035c06a8075030e53e41eb8b41088a19b20c3c187158d03b62fb80bb00d22b1c07682ad030f104486e40ed8132061c16440698bee0c1c04c8a3700da014406780d701aa01d42ff864501da099c158865b035201a49458387072e126c18c8977028e1bac4ca41a980ea03fc8c290ed216217c418a8055067e23cc0a9830081db17dc06a828326a902ee2fb80d50132006c05d82e70352263c9aa80ec8353068400d80bb05ce01b402885f701320a6c02f87e31f3e06648478217003e062496990912a3e14dc167908910822174720405f81aa0264322805f08a902ee05d81a1838617da05dc06d0176062e2fb809900fa115406780d5030e0b141858c4100fa0b1404a8735162e01d41e880e908c605ac4df83851151) (q (ReplayFast.packedGroup 6 0x1b402280230166565c0a581cb00f7025c1c2406d81320ebc01e4065946e2c5c03b856907b500f625980158052003c03a801b002a17dc06a80d7019e00f41838065065e13244ae8d5c80cb00a40078075003601944f083f480cb00a4046817d01322c5c51b807507c61c84664806500da0ff403d8c41068204f2046c00f00ea006c1da80ee80f7216c00780750036195c17588de80db093ca9692cd255a15541a293b902c501960148594807b17dc01e80d70052003c04c8075003628dc0be88630fd21454264849b05ce0a9414c813f1cf500f603685f701ae0054014859512d9005605c80750036384c03a87c30052003c01e83b3077a1bfcae780ab01ee09a453886130c42005439e403d8a4e01d405f80290132196c1648955022603cc1658627271e0974222872300c900a604c811300da14b401e8099003600a416d845500d6123c0b94029807a0264122806d00f6115408b8741008a093c2b185ff003e0cb413380d70c8e150c2968075003602340b680290279023603a801b01ce00a601488de80f700f402282450132148430c82670b8e123c47b843e807b00f404c82cb089a01ec03b852d014901ee01e80990bee0234165801f01ae057a01ec03d048a026458b8f370cca026418b403d807a02dc007809900360b042478077097500f62968099022601d405b80ed149200f444c8099019e123c02380fd12e100f600d800f00ea02ac3c7879f0e061bfca73807b040217dc06b80cf007a07041e080c2807b003c00d82e70bee011c4b880fd007a52a422380a281fb006c173800f08da35f494240abab9e02aa076c01b023e02dc0078099097e0b040a640b781322562055c09907320e740b8812b02a1023e3e485de80d304b43af82d7028e0fe2033c04900bf15bc0318ae680ab015476b8edb09123b7a02acedf1db6011c02a405786c2000a02ac4911ce1012e4c1801f0d51010e3bf926d003e44ba01fc09901e500ae033916e801f00ac007803f0132012c03e8d53001e017c04c838f022500ae02a85f30bee00ac12b800f007e017c04c801b01fe010c034857b041a03f402b92091142053a034c25700be026403484b280ab17dc021901b06e6470a021c00f00820b62015c05f001e026403e84b2801f012c007808f0cb601dc02a805f0155003e02f84b30132044c0228107049e02dc0158055007e017c04c8075162e28dc076849900ee1154a958043030238dc3a0800f01565554664410780aa017c08380770cb602aa083c5ff00be2e7205bc05f03f500ae226802a811f017c31a402b8056015401f805f013215ec71b818103f500ae215805f016e023c015813a811f017c56f814880ab02640898055230a17bc2f39187003e460a02ac10700960a0c04c8ecd007e015486e8741003e111c226817680ab0304083804b05060264766803f00be006c07f811b23060ac408b90b100ee08f4122805504e207ec2768311067e023a08dc03f0c564372083d057020e17b42fc808f2305041e04c8ecd20ae012c14180ff00ee319402b9173088e437401f40ab80ea254a052c07512a60264122801b032a17dc4b68971022e123c89a813125d243740e385d9097e1db42a393a71315028e527869b2311025eab1863c8097017c259404381323b6c021805f065a3a6c259807d06ce3b32021c57b007f006c02f8202806300c422780428063473c76e804b20d217cc01f91c104ea00c2025d5970087473c01fd1c109124692018c441235d00be2ae803e804b1aa400f86a9005e0bdc018804b0d52006c04b8051004a086c28680b30085009600d8025043648e2021c0430036037403180410155025e22686a8804b02942ad86a900624fa400d800d026a028c2158105092602cc04b908f004a01144b680dd02520b4c0ad844b0f41025e9f481350146124c2ad8096814b00c4025c04b0625025e35493e9247204d414d84531df9023e226805080b30c740f381e109ad012e01786a880632a14354402f8caa002c016c4530cb2120200bc02d1f12005c04b402d9f0e00b42298f85030e012c00b854b1e4d00b603b801f1f0a39cc00b8f27005e19fc7b88017088e016200bc08f002e00bc025842b0d5211e422a811304ca00b42998a02805b00c40478e73002e3e14017804b08560a0c01685eb0dfa287479882ad1e9e234c0838035806a014ea2c8052811f1124025801708560074018809b05723d3c9f48e128063005c7c2808f054e0aa40388f4f0b3639ca00bc0170cf63c5400f815d1f11005e05282b10c3a4f6c00f8f89002e3c547a7804b1ce60a9401840a5814a007c7c440a59e6202942298e72814b012c7a780171e2a0a4c018c0a502a9005e7a7804b0856007c7c480170e3a20a41ac82211e81005e414804b1e9e114c739802d005e3cc4149805519c6114c025801f1f1239cc0168016805f046c018802f03d63e245888f4106be3d6a018c03107763d3a017cf15005e012c21588d2805f046c0258185034600bc0c6839f09ee3e02017c1850346007c7c2811b0c060a0c018870d02f2012c7a783b1030239cc0cb8f3108923dc4017863909ee14247c08bb50a6a545c2a48547254d068e08d803100963e24280818d1e9e097c0c082bd1ce5063602582b905760ab47398f850e4e3cc20c2c11b00621c340bc804b0c1239cc0c08f4f07a60e040c68f890a02) (ReplayFast.packedGroup 6 0x1b603680a582120c4c060406d8212113400f84f5088e01b40588041021e04b4069812105820292096cd3b01b6041409f848d028d01b60a1844d025a043c06d80b3061601b2096c10f089a007c27a8447025a05040a38149090e3c120a4c275090e483a0a3ceed04ea47620a0c44d026e04d483c412d889a04b4226801f09ea1224223844d091a04fe774827523ad04b6244848d20e900061ad800080a70ee4029800d2771042e36d840d000104269f4800a820702cc032402b8206013401580cb92e245b4028916f20aa0a742488f4b0d3a01dc4b680cf03fa032c22491628057040c026916f005643a400582af057a42bc8b68611021100ae0289253060e137c015410986f6010a081c44f009b0134765804705d101360cf8ed2804f03e401383da801b013c00487c30a5a1c3a004c01f0012040c39a82cb01750026acb800d0f861df439a86e30206002413384550cbe05d2004c7c3001a002402680450e461df43a6862f0929040ea82801f0892007203fc07f012902161aa9146801b1b84371800d01760214081804f0cb614cc0a98003158e2a32042c6e10dc60424042804f0802044a084c773036d040e08181b70dc21b8c0428098801b02140f8800c8207013c3a781030f32007c897816482070fc42008b24816b1ee405a4025804a0292020c0410259040603182e4818b07b4786404b82d6002a021c62b0b4900f6080853c805b14cc0058029009e007c29783c50576196432986470f9e00b40dc808f02d60922016c52f0f9e018c0b58803048500a625993e90181008e11682290e21003e1158239001d006e27d8ab4802b1af445c401180ca0114185400b814a1aa40058015014a010c02580110176080400f8c86802b0c8c05d8023014a00a400a80c5077e00f4016804b0036100c4ba905302060a14856403d8052029406280bb002a008c01e804b003500f61df8403190e00f4a7d898c81d702ec1eb400b8176002c05240c58176029400580438d520292014c333004704fc5b18029014a05040118011005204fc5b18237017608041d2888b107a27fa011c04f0046029405d8201027e2d8c3dc8029004e010c0858b5d0ab6435c07584c50d9e042406281470a5208bc5b04147805208dc10087b90b622a545e281cf02f6075a09fc029014a1aec09f8b5c828313140138b5c827f1304012402395e60c94011401196d20c9400840bb89620292013c6a90cb202ec013409d8076027203cc2a31592507c03c413da0de066209cc139027a41641b49066827b0dcc1b6915a82733fe47d1827b03f9045e0a38002801f08d40074111822e00fa019c111027200ca09dc35b1f89023e09880f100fa0ea40514069a9562ce2006c00d011d00160028068826b00140c540e5800a0392098c00505ad01fe002807e8193003406440c7800a031a097c005040904b6002818e825700340df4129801a2cea090c00503390476006811c823700141084119800a27e2010c0050041045e0028120822b00341454113800a04b2087c0050435041e002845a81ff001451c40fd800a451207dc0050d4d03e600284cc81ef001417d40f5800a2f32079c0050c9d03c6002885081df00345d440ed801a1b12073c0050d2d038e0068aa081c3001439240df801a269206ec00513b5035e00284a281ab00143d440cf800a06ba061c00527dd03060028d6c8173003430540b7801a178a055c00d0ba902a60028cf0814b001408a40a3800a290a04cc0050ebd025e0029258812b0014501408d800a29d203ec005183901ee0028d0c80eb0014a514073801a07e2038c00d0a0d01b600280de80cb001406e403f800a0382014c0051441008e0028a0e803700145294015800a2942008c005145d003e50b8005802217dc002800f0132006c06b848f00ee065425f8130802302640898005047a035c0114005800a00a4032800d001e006c03a80150132004404a807d0bee547403d87350a6a10dc25e812f0afe00fc0a088c9087a0e844b087bb1112046463783db186e03d406a87ab266901960078005003601d400a80990022025403e85f72a3a01ec39a8535086e12f4097857f119200fc06087b703bd00fe00280f90053005404c801100fa02542fb80c1000a0e8400780750036547403d87350a6a10dc25e80ef119204bc113899f0aea0bca008c075002a0f5c00a873b002217dc0388f37007d008e007809900c9004609a800f00360b9c264801b000a17dc17380c100ea2a7457d87bf03bd001604c811300461db44d987c7048a005404c807300da025403e877300f6166401481c1293a00440024029804626cc04c801500da02543b980f5005101ee04c845480db008c25980150132091408b810f146e10540368735015101b607d80f1283a0c2a01ec055055200c2014cb1707d5008e29680150dd2078a00ac015003617dc011804500f601b43c080e3016652143cc8d0700522c8c01e4029802a17dc011804500da1e0403d80e3290a1e6468380b30052003c2648b21007b011c0a54023811a01ec01e80230635023601e80990d9101ee00a80290466003a036c23d007a0054014800f003601dc9fc8768804700f404c865b0596026401e8023047a17dc32d80f30a4e01b416e811680db565c0148971011a00f432d85f7002a01ea011c03d0cb617dc00680150052003c00d8d152966))) (q (ReplayFast.packedGroup 6 0x4eacb801110521154414806700260184008814300ee1104035862711a611e400c806303d2444427984af01ee006c1ed40198882054c0ab8bab095e05fa009c603022a0764030814303ca0064092801302564ecc24a862f08de1cb4a2c401380ce050c0f58603022a07940918013003e00449d582c903ba159a01ac0b101ca0252017c1f7261e0402015c0110595009e1b68002804b2394230809e80430044164401d8022013200dc08f061d005e03f80b08023113c2298011002e006c00e82b91c121a8418980f8803b005c0088449089e114c01092531c1224ac012801d009601d401a87131c75009617f83670a1d0086010852d0036026c03640218022113c929401b80362e2c008844f08a6382415392528037005c0ac80c0802f0094014809301360044224844f08a6005c23c821506260974187866f017a007406f928b24a5005e044801103ea0c4a008c0110052001400b81110082013c68c82f6802f00440128029000a044401482e3089e00440288005004e0a0c43e809b017e005c087801b04da25c462186bf0a8e1cac2c6401b802e043c227801100520014013827b00a1005e227801100520014068808901b6005c05c80d30615005e22780110052001406d84530892026c0448129007602ac0f9823f0616007406989ab280d004601b809b0022114c037801700560114008845300de005c015803701361124227816101e9005e0148005006e0044224844f08a60444027804102c20c2c00b8d19003612e40b3907a802f113c229844902c2026caae8017280e3914afa810b004200bc06c4037815a016400880370076020c04381a7015607ca01bc03b0236113c22980fb0072001429981ab0a5e01d406583bf0181004601d84890022046c01b80fb000a00f201bc011090e12242248453020a483c9268457020e183c02c8005204a426401b84a4807b00ec08d8453007206ac29789a3018100e601d81a1013a019402d866680231224224844f08a601bc141809b011200f41718005007200fc021906f20d60ddc1b480c520ba004468c404380de0de443e8373018a13dc05783ef0296547c8e3403f826e121c2448105184a426405b887d0266562201cc0051e020b8c2438473091200ec09a803f0072096440687d70086043c8958255008202144b640458a5a01b2021cd57200900fe814924d019e48a201ec4730912112401f80a9020e03b408280d5021e161c29080d72022139c27b921e805f14b40cd4027804e00bc00f80a0804f00bc013801f1aa6040a013c027005e007c2248047003a026c846908f027a03f422b80bf0dd1009e023805108920a0c017801f211a41f4307859b211e354c81a8043043e225c4f480270fa61c1a017c03d08a6354c017403d811606d40c4908e805f022c17b842b007a357c01783dc807b10ac08585011c7649040028107010100be0028106804f10ac23c80f9000a04f425481fe8047114c01e4017809e0122008c04f003e005ca8e845708aa007c051804f002e0114a8e800928b24b8422b80cf0a8e15340088117095e0984027807b007e146c29a850b004600bc99481b30dde0302011c2e30556008c5318ad106d22602011c051188609ec4da4017803e028c00494590eea013c00887730d9e02cc23680cd00a60cac13083b900e61804011801706a2009a00bc6f10ab62a1c00b80f3018e02643db8883086e22dc326871909660e84931839508920b1a011c55b0dae0d5ca96802704e2005c07f8023018e0264441888108aa1fd43fd806f06624dec259809b1551014eacb80532afa29e2066c0090eea0c4c02580528167006423380bd1c2a107c57280d505de0c3c00b827103a22994acb849700a1028e0668011805200442c280a280231614a0393d3007e02cc008407f821201fa08bc10904c9039608480e482270424098410b8212047a081c10905cd03f6084820c81f3042410140f382120652078c109025d0086084802081df042416d40e78212044a070c10909d5037608480fc81af042407940d582120382060c10901b902d608480d4812f042404b409582120252046c109011901f6084807c80eb042403a40a3a80e0c3a022c04502050046008830e81330424138819501f21be408c408f800a0c2a024c10901e1006e08480e70db201d2002c307008a018400d8603000a034413f800b009e1d14aed93b90d7e01241c3810901e204c404c80a307f60cf4001911509ee4462024c1090dd20f2c078813101aa0fec001400d8aea02d2002c01b060e011403080650092023c00681090009023e3a288171655012602281032b2e052a006c00d0c060122036c1091c25006e030801b016201b40848061011e0034097408f8a66006c03080718212044c04c847b00f9006e02280d1003602ec04780710796026c194408f8212013c030809901aa0eb4078401b8212018400d852f025d020623e921a80370424040823b2b2e013c18380610016026c00d8a3d0b1a54b4047408182120184097406d82122f5408b8112803702c4036877f060e0184278801b12860fa408580808163042404c406d8212018429980d502121dfc25c843901e1012698886ea807b035c226806d00c2012423c8067007a019c03089bc807b04243228447003e128400582b10cb6012c077948f09d6026403e804d0db63d5485b803d22e9) (q (ReplayFast.packedGroup 5 0xc2298003000200640048005000e01b417c40098006000401b40078006000400c8009000a17fc077801b000e004c00c844d003e05bc14383e101c617a2003c0030002004c226801f000e02c2004c001023a000c01f80428003004c001800b005a0034001800b005a007c226801b0b7e1cec12183d707a2191c32980090001003615d80bb00b9002e001801f0016196c038400984964d42001c013001a007405d8003000a00aa001c00d002e002405d800f003a008400880b50162025402481fd0006037412d93b90e8a09cc2968183002a02340e28303022500760068735002f0034007852d002e013c22240178162025406c80488023011c13b400f8a660036009800d00da00341d0800b01361fb4165825d01c2032401c8070801b004c007800d016a07f2007c013001a0f5c007825d002e012c07880230dd1003e009800d07ae0f4400880e9058a090c00b804b07220984374400d8a5214bc00e804f001e009436780e700fa0234058800d012d009600e804f002601c200ec0130a5e00740028c19005e01c2011c26128b201ca00ec031003a00440118027093e0b2c01240318016026c162803109a61152018c04724ad0006000813c804f000482d402380024172003c193021a3832001c001028a3e9c78784971f390006005825700220004165801f000e109c01e80228003001c12b80030002007c00982428003001c12b8339006207ac0004003850600d4026804100ee001c00882572aca000c0138033008a109401d880d0d3a1f5c03c85bb0eba5502026c2570626004c02280fd007500d60238034808b0d6c02b403b800e447c1b98fcc806b095c008862b058a495c0144027800e004402a837306b639fa000c00706ea0002003c007008e095c05240258d3a040a003c00b004e095c01d8007057e095c00882c5003e00d40538044800f1b2c1c583df1cba0094093805f000e01a2022c3c501e100ee0098283008a01dc00f887d0075011612b8011006601dc1418027058a3c044508259101a21f43eb804506e606447f88ffd1d7e3fea022c01100aa00c48d38ebf2335010e00f8804804f01dc0098257004e00de00f8036807f0c4c2df80c2804f0044013804d03fa0dcc8a8803104ae24f4504814509ee13f433f915902723a4c3bb9152807b0de4ab3400384ae000a01dc2570585009e1b380268007000c1b989e4800704ec001403980c608ec0b480911f4100de0098804806b090c96180248047004c0fe40198cb602ea009c0290032002c009801100460b2a00cc01300820c4a009c0130a5e00d2009c0130032008c010c021001500660d280348027004c0d282ad01d5) (ReplayFast.packedGroup 0 0x52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37406 : (runProg 6 (evenMask 217) (s37406,get4 s37406 0) p37406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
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
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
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
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h87 h88 h90 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37406 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R Z7138 u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z731 15),Z4735,(R Z7766 u118 118),(R u15 Z731 15)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z5486 u87 87),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 Z2575 113),Z6548,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z173,Z3759,Z7268,Z173⟩,⟨(R Z969 u87 87),Z4904,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u38 Z1932 38),Z5978,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2808 63),Z6736,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u24 Z365 24),Z4056,(R Z7451 u118 118),(R u24 Z365 24)⟩,⟨Z1094,(R Z5073 u87 87),Z1094,Z1094⟩,⟨Z2156,Z6134,Z2156,Z2156⟩,⟨(R u127 Z3056 127),Z6873,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z579,(R Z4324 u87 87),(R Z7669 u104 104),Z579⟩,⟨Z1341,(R Z5295 u106 106),Z1341,Z1341⟩,⟨Z2367,Z6318,Z2367,Z2367⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7016 u104 104),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,Z7160,(R u65 Z32 65)⟩,⟨(R u79 Z755 79),(R Z4769 u87 87),Z7807,(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5508 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6596 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3813,(R Z7292 u118 118),(R u1 Z200 1)⟩,⟨Z985,Z4935,Z985,Z985⟩,⟨Z1977,Z6014,Z1977,Z1977⟩,⟨(R u24 Z2878 24),(R Z6762 u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u1 Z426 1),Z4126,(R Z7587 u94 94),(R u1 Z426 1)⟩,⟨(R u24 Z1186 24),Z5124,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6182,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3099,(R Z6906 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z605,Z4452,(R Z7691 u94 94),Z605⟩,⟨Z1394,(R Z5324 u87 87),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6418,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3258 127),Z7047,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R Z7200 u118 118),(R u65 Z65 65)⟩,⟨(R u79 Z789 79),Z4798,(R (R Z7832 u104 104) u118 118),(R u79 Z789 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5818 u106 106),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2680,(R Z6650 u104 104),Z2680,Z2680⟩⟩,⟨⟨Z247,Z3866,(R (R Z7351 u94 94) u118 118),Z247⟩,⟨(R Z1017 u88 88),Z4979,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u38 Z2034 38),Z6054,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2947 113),(R Z6811 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z472,Z4208,(R (R Z7616 u104 104) u118 118),Z472⟩,⟨Z1273,Z5189,Z1273,Z1273⟩,⟨Z2317,Z6218,Z2317,Z2317⟩,⟨(R u63 Z3127 63),(R Z6964 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4508,(R (R Z7715 u94 94) u104 104),(R u79 Z656 79)⟩,⟨(R u32 Z1413 32),Z5394,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2516 49),Z6462,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7095,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R Z7238 u94 94),(R u65 Z118 65)⟩,⟨(R Z911 u90 90),Z4878,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1887,(R Z5850 u106 106),Z1887,Z1887⟩,⟨(R u49 Z2706 49),Z6708,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3978,(R Z7412 u94 94),(R Z297 u102 102)⟩,⟨(R Z1075 u87 87),Z5044,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2125,(R Z6096 u118 118),Z2125,Z2125⟩,⟨Z2992,(R Z6838 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z519 15),(R Z4286 u106 106),(R Z7642 u94 94),(R u15 Z519 15)⟩,⟨(R u26 Z1296 26),(R Z5216 u87 87),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2351,Z6264,Z2351,Z2351⟩,⟨Z3194,(R (R Z6990 u94 94) u118 118),Z3194,Z3194⟩⟩,⟨⟨Z702,Z4676,Z7744,Z702⟩,⟨(R Z1471 u31 31),Z5415,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2538 113),(R Z6500 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3351,(R Z7118 u94 94),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R Z7145 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z743 79),Z4747,(R Z7779 u104 104),(R u79 Z743 79)⟩,⟨(R u32 Z1516 32),(R (R Z5491 u87 87) u106 106),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2594,(R Z6562 u118 118),Z2594,Z2594⟩⟩,⟨⟨(R u100 Z177 100),Z3763,(R Z7272 u104 104),(R u100 Z177 100)⟩,⟨Z973,Z4916,Z973,Z973⟩,⟨(R u38 Z1936 38),(R Z5986 u94 94),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z2826 63),Z6742,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z375,Z4072,(R Z7486 u118 118),Z375⟩,⟨(R (R Z1123 u88 88) u94 94),Z5082,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2189,(R Z6142 u104 104),Z2189,Z2189⟩,⟨(R u127 Z3063 127),(R Z6881 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4344 u87 87) u106 106),Z7675,(R Z589 u44 44)⟩,⟨(R Z1366 u31 31),Z5307,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2384,(R Z6342 u118 118),Z2384,Z2384⟩,⟨(R u63 Z3241 63),(R Z7021 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R Z7170 u118 118),(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z4780,(R Z7815 u118 118),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5640,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,Z6608,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z212 1),Z3830,(R Z7330 u118 118),(R u1 Z212 1)⟩,⟨(R u24 Z989 24),Z4940,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2001,(R Z6024 u118 118),Z2001,Z2001⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z6768 u94 94),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),Z4142,Z7596,(R u65 Z441 65)⟩,⟨(R u24 Z1192 24),Z5135,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6190 u94 94),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u108 Z3107 108),(R Z6915 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z610 108),Z4468,(R Z7696 u94 94),(R u108 Z610 108)⟩,⟨(R u26 Z1398 26),Z5346,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2454,Z6436,Z2454,Z2454⟩,⟨(R u127 Z3262 127),Z7052,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,Z7219,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4807 u87 87),Z7841,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5832,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2684,(R Z6668 u118 118),Z2684,Z2684⟩⟩,⟨⟨(R u38 Z267 38),Z3875,Z7359,(R u38 Z267 38)⟩,⟨(R Z1021 u88 88),Z4989,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z2044 38),Z6062,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2956 113),(R Z6818 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z481,Z4232,Z7629,Z481⟩,⟨(R Z1282 u90 90),Z5195,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2328,(R Z6228 u118 118),Z2328,Z2328⟩,⟨(R u127 Z3151 127),(R Z6971 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4628,(R Z7722 u94 94),(R u79 Z660 79)⟩,⟨Z1430,(R Z5399 u106 106),Z1430,Z1430⟩,⟨(R u113 Z2526 113),Z6470,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),Z7101,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,(R Z7245 u94 94),(R u65 Z129 65)⟩,⟨(R Z915 u90 90),(R Z4885 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1918 u102 102),Z5865,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2739 113),Z6713,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3992 u87 87),Z7424,(R u15 Z308 15)⟩,⟨(R u24 Z1079 24),Z5051,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2133 u106 106),Z6104,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6844,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z544 79),Z4294,Z7646,(R u79 Z544 79)⟩,⟨(R u26 Z1300 26),(R Z5221 u87 87),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2355,Z6280,Z2355,Z2355⟩,⟨Z3198,Z6997,Z3198,Z3198⟩⟩,⟨⟨Z710,Z4692,(R Z7748 u104 104),Z710⟩,⟨(R Z1495 u94 94),(R (R Z5436 u87 87) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2543 49),(R Z6518 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,(R Z7124 u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R Z7150 u118 118),(R u65 Z24 65)⟩,⟨(R u79 Z747 79),Z4752,(R Z7796 u118 118),(R u79 Z747 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5500 u87 87),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u49 Z2598 49),Z6570,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z181,Z3771,(R Z7277 u104 104),Z181⟩,⟨(R u24 Z977 24),Z4920,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z1940 38),Z5994,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2846 127),Z6748,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4098,(R Z7571 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5090 u87 87),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2211 u44 44),Z6156,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3082,(R Z6890 u94 94),Z3082,Z3082⟩⟩,⟨⟨Z594,(R Z4358 u87 87),(R Z7683 u118 118),Z594⟩,⟨Z1376,Z5311,Z1376,Z1376⟩,⟨(R Z2398 u102 102),Z6402,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3250 127),(R Z7034 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R Z7177 u94 94),(R u1 Z41 1)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4784 u87 87),(R Z7820 u104 104),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1765,Z5651,Z1765,Z1765⟩,⟨Z2658,(R Z6622 u118 118),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R Z7336 u104 104),(R u65 Z226 65)⟩,⟨Z1000,Z4948,Z1000,Z1000⟩,⟨Z2019,Z6032,Z2019,Z2019⟩,⟨Z2912,Z6775,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z450 65),Z4168,Z7604,(R u65 Z450 65)⟩,⟨(R u24 Z1198 24),(R Z5173 u106 106),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u108 Z2287 108),Z6198,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3111 108),(R Z6925 u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4488 u106 106),(R (R Z7703 u94 94) u118 118),(R u15 Z621 15)⟩,⟨Z1404,Z5350,Z1404,Z1404⟩,⟨Z2478,Z6446,Z2478,Z2478⟩,⟨(R u63 Z3266 63),Z7062,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,Z7226,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4811 u87 87),(R Z7852 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1860 100),(R Z5840 u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2688,Z6692,Z2688,Z2688⟩⟩,⟨⟨Z281,Z3880,(R Z7375 u118 118),Z281⟩,⟨Z1046,Z5031,Z1046,Z1046⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨Z2966,Z6826,Z2966,Z2966⟩⟩,⟨⟨(R Z507 u106 106),Z4252,(R Z7633 u94 94),(R Z507 u106 106)⟩,⟨Z1287,Z5202,Z1287,Z1287⟩,⟨Z2342,Z6242,Z2342,Z2342⟩,⟨(R u127 Z3162 127),Z6979,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z688,Z4644,(R Z7731 u94 94),Z688⟩,⟨(R (R Z1443 u90 90) u96 96),Z5404,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2530 113),Z6482,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R Z7107 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z149,Z3733,(R Z7250 u104 104),Z149⟩,⟨Z941,Z4891,Z941,Z941⟩,⟨Z1923,Z5872,Z1923,Z1923⟩,⟨(R Z2750 u118 118),(R Z6720 u94 94),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4024 u106 106),(R Z7434 u94 94),(R u15 Z320 15)⟩,⟨Z1085,Z5057,Z1085,Z1085⟩,⟨Z2142,Z6118,Z2142,Z2142⟩,⟨Z3018,(R Z6856 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),Z4302,Z7651,(R u79 Z555 79)⟩,⟨(R u26 Z1304 26),(R Z5251 u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u38 Z2359 38),Z6290,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3203,(R Z7002 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z719,Z4708,(R Z7753 u104 104),Z719⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z5442 u87 87),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u49 Z2547 49),(R (R Z6528 u94 94) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3432,Z7128,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3505,(R Z7155 u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z751 79),Z4765,(R (R Z7801 u104 104) u118 118),(R u79 Z751 79)⟩,⟨Z1659,(R Z5504 u87 87),Z1659,Z1659⟩,⟨(R u113 Z2622 113),Z6580,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3794,(R Z7288 u118 118),(R u100 Z186 100)⟩,⟨(R u24 Z981 24),Z4929,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1944 38),(R Z6002 u104 104),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2870,Z6754,Z2870,Z2870⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4112,(R Z7582 u94 94),(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 Z1135 24),(R Z5098 u87 87),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u108 Z2219 108),Z6166,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3094 u44 44),Z6897,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4368 u87 87),(R Z7687 u118 118),(R u108 Z601 108)⟩,⟨Z1389,(R (R Z5320 u87 87) u106 106),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6410,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),Z7041,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R Z7186 u118 118),(R u1 Z45 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4792 u106 106),(R (R Z7828 u104 104) u118 118),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u100 Z1797 100),Z5704,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2672 u36 36),(R Z6638 u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R Z7343 u94 94),(R u65 Z237 65)⟩,⟨Z1010,(R (R Z4959 u87 87) u106 106),Z1010,Z1010⟩,⟨(R Z2028 u104 104),Z6042,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2932 49),(R Z6782 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u26 Z462 26),Z4188,Z7611,(R u26 Z462 26)⟩,⟨(R u24 Z1205 24),Z5183,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2300,(R Z6206 u104 104),Z2300,Z2300⟩,⟨(R u108 Z3116 108),(R Z6935 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4498,(R (R Z7710 u94 94) u118 118),(R u79 Z645 79)⟩,⟨(R u26 Z1408 26),Z5359,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2504 u104 104),Z6454,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3270 63),Z7072,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,Z7234,(R u1 Z104 1)⟩,⟨Z887,Z4836,Z887,Z887⟩,⟨(R u38 Z1873 38),(R Z5846 u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u100 Z2692 100),Z6700,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨Z290,Z3885,Z7392,Z290⟩,⟨(R Z1070 u87 87),(R Z5038 u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2107,Z6088,Z2107,Z2107⟩,⟨(R u26 Z2978 26),(R Z6831 u94 94),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4264,(R Z7637 u94 94),(R (R Z511 u90 90) u106 106)⟩,⟨(R u26 Z1292 26),Z5207,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2347,(R Z6252 u94 94),Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R Z6984 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,(R Z4660 u106 106),(R Z7739 u118 118),Z694⟩,⟨Z1447,Z5411,Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z6492,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,Z7112,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3739,(R Z7255 u118 118),(R Z165 u36 36)⟩,⟨(R Z964 u87 87),Z4900,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u38 Z1928 38),Z5962,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u38 Z2769 38),Z6730,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u79 Z341 79),Z4038,(R Z7441 u94 94),(R u79 Z341 79)⟩,⟨(R u24 Z1089 24),Z5068,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2146,(R Z6126 u94 94),Z2146,Z2146⟩,⟨(R u127 Z3045 127),(R Z6865 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z565,Z4310,Z7663,Z565⟩,⟨(R u26 Z1308 26),Z5289,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u38 Z2363 38),(R Z6306 u94 94),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R (R Z3225 u94 94) u118 118),Z7012,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R Z723 u94 94),Z4724,Z7758,(R Z723 u94 94)⟩,⟨(R u26 Z1506 26),(R Z5451 u87 87),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2551 49),Z6536,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,Z7133,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3462,Z7139,(R u1 Z8 1)⟩,⟨(R u15 Z735 15),(R Z4736 u87 87),Z7767,(R u15 Z735 15)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R (R Z5488 u87 87) u106 106),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u113 Z2576 113),Z6556,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3760,Z7269,(R u100 Z174 100)⟩,⟨Z970,Z4905,Z970,Z970⟩,⟨(R u38 Z1933 38),Z5980,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2811 63),(R Z6737 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z366,Z4058,Z7452,Z366⟩,⟨Z1095,Z5075,Z1095,Z1095⟩,⟨(R Z2157 u44 44),Z6136,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3057 127),Z6878,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z586,(R Z4340 u87 87),(R Z7670 u104 104),Z586⟩,⟨Z1343,(R Z5297 u106 106),Z1343,Z1343⟩,⟨(R u38 Z2368 38),Z6334,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3232 63),(R Z7018 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,Z7162,(R u65 Z34 65)⟩,⟨(R u79 Z757 79),Z4771,Z7812,(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5596,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z6598,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3814,(R Z7296 u94 94),(R u1 Z201 1)⟩,⟨Z986,Z4936,Z986,Z986⟩,⟨Z1978,Z6016,Z1978,Z1978⟩,⟨Z2880,Z6763,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z434 65),Z4128,(R Z7590 u104 104),(R u65 Z434 65)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5125,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u108 Z2274 108),Z6184,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3100 108),Z6907,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 Z606 108),Z4456,(R Z7693 u94 94),(R u108 Z606 108)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z5325 u87 87),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6426,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),Z7049,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,Z7215,(R u65 Z66 65)⟩,⟨(R u79 Z791 79),(R Z4800 u87 87),(R Z7838 u118 118),(R u79 Z791 79)⟩,⟨(R u100 Z1847 100),(R Z5819 u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2681 100),Z6660,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u38 Z251 38),Z3868,(R Z7352 u94 94),(R u38 Z251 38)⟩,⟨(R Z1018 u88 88),(R Z4984 u106 106),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2038,Z6056,Z2038,Z2038⟩,⟨(R u113 Z2952 113),Z6815,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z474,Z4224,(R Z7617 u104 104),Z474⟩,⟨Z1274,Z5190,Z1274,Z1274⟩,⟨Z2318,Z6220,Z2318,Z2318⟩,⟨(R u63 Z3128 63),Z6968,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4512,(R (R (R Z7716 u94 94) u104 104) u118 118),(R u79 Z657 79)⟩,⟨Z1414,Z5395,Z1414,Z1414⟩,⟨(R u49 Z2517 49),Z6464,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3291 127),(R Z7096 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R Z7240 u94 94),(R u65 Z126 65)⟩,⟨(R Z912 u90 90),Z4879,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1891,(R Z5851 u106 106),Z1891,Z1891⟩,⟨(R u49 Z2707 49),(R Z6710 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3980,(R Z7421 u118 118),(R Z298 u102 102)⟩,⟨Z1076,Z5047,Z1076,Z1076⟩,⟨Z2128,Z6098,Z2128,Z2128⟩,⟨Z3002,Z6840,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z531 15),(R Z4288 u106 106),Z7643,(R u15 Z531 15)⟩,⟨(R u26 Z1297 26),(R Z5218 u87 87),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2352,(R Z6266 u104 104),Z2352,Z2352⟩,⟨Z3195,Z6993,Z3195,Z3195⟩⟩,⟨⟨Z704,Z4680,Z7745,Z704⟩,⟨Z1490,Z5416,Z1490,Z1490⟩,⟨(R u113 Z2540 113),(R Z6504 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,(R Z7119 u94 94),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,Z7146,(R u65 Z21 65)⟩,⟨(R u79 Z744 79),Z4748,(R (R Z7780 u104 104) u118 118),(R u79 Z744 79)⟩,⟨(R u26 Z1519 26),(R (R Z5492 u87 87) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2595 49),(R Z6564 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z178,Z3764,(R Z7274 u104 104),Z178⟩,⟨Z974,Z4917,Z974,Z974⟩,⟨(R u38 Z1937 38),(R Z5988 u94 94),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2834 127),Z6745,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z380,Z4076,(R Z7488 u118 118),Z380⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z5084,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2203,(R Z6144 u104 104),Z2203,Z2203⟩,⟨Z3068,Z6882,Z3068,Z3068⟩⟩,⟨⟨(R Z590 u44 44),(R Z4348 u87 87),(R Z7676 u118 118),(R Z590 u44 44)⟩,⟨Z1369,Z5308,Z1369,Z1369⟩,⟨Z2390,(R Z6344 u118 118),Z2390,Z2390⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7023,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,Z7171,(R u1 Z38 1)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4781,Z7816,(R u32 (R u15 Z761 15) 32)⟩,⟨Z1712,Z5647,Z1712,Z1712⟩,⟨Z2647,Z6616,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z213 1),Z3842,Z7331,(R u1 Z213 1)⟩,⟨Z990,Z4944,Z990,Z990⟩,⟨Z2002,Z6026,Z2002,Z2002⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6769,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),Z4144,Z7597,(R u65 Z446 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5137,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R u108 Z2278 108),(R Z6192 u94 94),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3108,Z6916,Z3108,Z3108⟩⟩,⟨⟨(R u108 Z611 108),Z4482,(R Z7697 u94 94),(R u108 Z611 108)⟩,⟨(R u32 Z1399 32),Z5347,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2475 u44 44),Z6438,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3263 127),(R Z7057 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R Z7220 u104 104),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4808 u87 87),(R Z7842 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1854 100),Z5833,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2685 100),Z6670,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z268,Z3876,(R Z7360 u118 118),Z268⟩,⟨(R Z1022 u88 88),Z5000,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u38 Z2045 38),Z6064,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2958 113),Z6819,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z486,Z4236,(R Z7630 u118 118),Z486⟩,⟨(R Z1283 u90 90),Z5196,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2329,Z6230,Z2329,Z2329⟩,⟨(R u127 Z3152 127),Z6972,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,Z4632,(R (R Z7728 u94 94) u118 118),Z669⟩,⟨Z1440,(R Z5400 u106 106),Z1440,Z1440⟩,⟨(R u113 Z2527 113),Z6472,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),Z7104,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R (R Z7246 u94 94) u118 118),(R u65 Z130 65)⟩,⟨Z917,(R Z4886 u106 106),Z917,Z917⟩,⟨(R Z1919 u102 102),Z5867,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2743 113),Z6714,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4000,Z7426,(R u15 Z309 15)⟩,⟨(R u24 Z1080 24),Z5052,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2134 u106 106),Z6106,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6845,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z545 79),Z4298,Z7648,(R u79 Z545 79)⟩,⟨(R u26 Z1301 26),(R Z5240 u106 106),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u38 Z2356 38),Z6284,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3199,Z6998,Z3199,Z3199⟩⟩,⟨⟨Z712,Z4696,(R Z7750 u104 104),Z712⟩,⟨(R Z1496 u94 94),(R Z5439 u87 87),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2544 49),(R Z6520 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3378,(R Z7125 u94 94),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,Z7151,(R u65 Z25 65)⟩,⟨(R u79 Z748 79),(R Z4753 u87 87),(R Z7797 u104 104),(R u79 Z748 79)⟩,⟨(R u32 (R u24 Z1620 24) 32),(R Z5501 u87 87),(R u32 (R u24 Z1620 24) 32),(R u32 (R u24 Z1620 24) 32)⟩,⟨(R u49 Z2606 49),Z6572,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3773,Z7279,(R u100 Z183 100)⟩,⟨Z978,Z4921,Z978,Z978⟩,⟨(R u38 Z1941 38),Z5996,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2849 127),Z6751,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4100,Z7577,(R (R Z402 u88 88) u104 104)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z5094 u87 87),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R Z2212 u44 44),Z6158,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3086,Z6891,Z3086,Z3086⟩⟩,⟨⟨(R u108 Z595 108),(R Z4360 u87 87),Z7684,(R u108 Z595 108)⟩,⟨Z1381,(R Z5314 u87 87),Z1381,Z1381⟩,⟨(R (R Z2399 u102 102) u106 106),Z6404,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3251 127),Z7035,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,Z7178,(R u1 Z42 1)⟩,⟨(R u15 Z765 15),Z4786,(R (R Z7821 u104 104) u118 118),(R u15 Z765 15)⟩,⟨(R Z1788 u36 36),Z5652,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2669,(R Z6624 u118 118),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z227 65),Z3858,Z7340,(R u65 Z227 65)⟩,⟨Z1004,Z4949,Z1004,Z1004⟩,⟨(R Z2024 u104 104),Z6034,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2920 49),Z6776,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4176,(R Z7605 u104 104),(R u65 Z452 65)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5174 u106 106),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6200,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3112,Z6929,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z622 15),Z4492,(R (R Z7705 u94 94) u104 104),(R u15 Z622 15)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5355,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R Z2479 u44 44),Z6448,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3267 63),(R Z7066 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R Z7227 u94 94),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4812 u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5841 u106 106),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u100 Z2689 100),(R Z6694 u118 118),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z284,Z3881,(R Z7380 u104 104),Z284⟩,⟨Z1048,Z5032,Z1048,Z1048⟩,⟨Z2084,Z6072,Z2084,Z2084⟩,⟨(R u26 Z2972 26),(R Z6827 u118 118),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4254 u87 87),(R Z7634 u94 94),(R (R Z508 u90 90) u106 106)⟩,⟨(R u26 Z1289 26),Z5204,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2343,Z6244,Z2343,Z2343⟩,⟨(R u127 Z3163 127),(R Z6980 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z689,Z4648,(R (R Z7732 u94 94) u118 118),Z689⟩,⟨(R Z1444 u90 90),Z5405,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u113 Z2531 113),(R Z6486 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,Z7108,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z158,Z3735,Z7251,Z158⟩,⟨Z951,Z4895,Z951,Z951⟩,⟨(R u38 Z1925 38),Z5956,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u38 Z2756 38),(R Z6724 u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u79 Z328 79),Z4028,(R Z7435 u94 94),(R u79 Z328 79)⟩,⟨Z1086,(R Z5058 u87 87),Z1086,Z1086⟩,⟨Z2143,Z6120,Z2143,Z2143⟩,⟨(R u63 Z3024 63),(R Z6861 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4303,(R Z7653 u104 104),(R u79 Z556 79)⟩,⟨(R u26 Z1305 26),Z5257,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2360,Z6292,Z2360,Z2360⟩,⟨Z3209,Z7008,Z3209,Z3209⟩⟩,⟨⟨(R Z720 u94 94),Z4712,Z7755,(R Z720 u94 94)⟩,⟨(R u32 Z1502 32),(R (R Z5447 u87 87) u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2548 49),(R Z6530 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3433,Z7129,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3506,(R (R Z7156 u104 104) u118 118),(R u65 Z29 65)⟩,⟨(R u79 Z752 79),Z4766,(R Z7802 u104 104),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5505 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),Z6588,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3799,Z7289,(R u100 Z187 100)⟩,⟨(R u24 Z982 24),(R Z4930 u106 106),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u38 Z1946 38),(R Z6004 u104 104),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2871,(R Z6757 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z406,Z4116,(R Z7584 u94 94),Z406⟩,⟨(R Z1155 u31 31),(R Z5099 u87 87),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u108 Z2223 108),Z6168,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3095 u44 44),(R Z6899 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z602,Z4440,(R Z7688 u94 94),Z602⟩,⟨Z1390,(R Z5321 u87 87),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6412,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7042 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,Z7187,(R u65 Z62 65)⟩,⟨(R u79 Z785 79),Z4795,(R Z7829 u104 104),(R u79 Z785 79)⟩,⟨(R u100 Z1798 100),Z5706,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2673 u36 36),(R Z6640 u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3862,(R Z7345 u94 94),(R u65 Z238 65)⟩,⟨Z1011,(R Z4962 u87 87),Z1011,Z1011⟩,⟨Z2029,Z6044,Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R Z6786 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z463,Z4190,(R Z7612 u104 104),Z463⟩,⟨Z1235,Z5184,Z1235,Z1235⟩,⟨Z2312,(R Z6208 u104 104),Z2312,Z2312⟩,⟨(R u108 Z3117 108),Z6936,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4500,(R Z7711 u94 94),(R u79 Z646 79)⟩,⟨(R u26 Z1410 26),Z5360,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2509 49),Z6456,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7074,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,Z7235,(R u65 Z115 65)⟩,⟨Z902,Z4846,Z902,Z902⟩,⟨(R u38 Z1874 38),(R Z5847 u106 106),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u100 Z2693 100),(R Z6702 u118 118),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z294,Z3886,(R Z7395 u118 118),Z294⟩,⟨(R Z1071 u87 87),(R Z5039 u106 106),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2108,Z6090,Z2108,Z2108⟩,⟨(R u26 Z2981 26),(R (R Z6832 u94 94) u104 104),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z512,Z4266,(R Z7639 u94 94),Z512⟩,⟨(R u26 Z1293 26),(R Z5210 u87 87),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2348,Z6254,Z2348,Z2348⟩,⟨Z3175,(R (R Z6985 u94 94) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z695,(R Z4664 u106 106),Z7740,Z695⟩,⟨Z1452,Z5412,Z1452,Z1452⟩,⟨(R u113 Z2535 113),(R Z6494 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,Z7115,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3741,Z7256,(R Z166 u36 36)⟩,⟨(R Z965 u87 87),Z4901,(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R u38 Z1929 38),Z5964,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2773 38),Z6731,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u79 Z344 79),Z4040,(R (R Z7442 u94 94) u118 118),(R u79 Z344 79)⟩,⟨(R u24 Z1090 24),Z5069,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2153,(R Z6128 u94 94),Z2153,Z2153⟩,⟨(R u127 Z3049 127),(R Z6866 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z567,Z4312,(R Z7665 u118 118),Z567⟩,⟨(R u26 Z1310 26),(R Z5292 u106 106),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2364,(R Z6308 u94 94),Z2364,Z2364⟩,⟨(R Z3226 u94 94),Z7013,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),Z4728,Z7763,(R u15 Z726 15)⟩,⟨(R u26 Z1507 26),(R Z5453 u87 87),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2569 113),Z6538,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,Z7134,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R Z7143 u118 118),(R u1 Z18 1)⟩,⟨(R (R u15 Z741 15) u31 31),Z4743,(R Z7768 u118 118),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 Z1514 32),(R (R Z5489 u87 87) u106 106),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2577 113),Z6558,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z175,Z3761,(R Z7270 u118 118),Z175⟩,⟨(R u24 Z971 24),(R Z4906 u87 87),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u38 Z1934 38),Z5982,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2814 63),Z6738,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u24 Z369 24),Z4060,(R (R Z7472 u104 104) u118 118),(R u24 Z369 24)⟩,⟨Z1096,Z5076,Z1096,Z1096⟩,⟨(R Z2159 u44 44),Z6138,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3061 127),(R Z6879 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4341 u87 87) u106 106),(R (R Z7671 u104 104) u118 118),(R Z587 u44 44)⟩,⟨Z1355,Z5303,Z1355,Z1355⟩,⟨Z2377,Z6336,Z2377,Z2377⟩,⟨(R u63 Z3233 63),(R Z7019 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R Z7168 u118 118),Z35⟩,⟨Z758,Z4776,(R Z7813 u118 118),Z758⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5636 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z6600,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R Z7305 u118 118),(R u1 Z206 1)⟩,⟨(R u24 Z987 24),(R Z4937 u87 87),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1989,Z6018,Z1989,Z1989⟩,⟨(R (R Z2906 u104 104) u118 118),Z6764,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4132 u87 87),Z7593,(R u65 Z437 65)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z5131 u106 106),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R u108 Z2275 108),Z6186,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3101,Z6909,Z3101,Z3101⟩⟩,⟨⟨(R u108 Z607 108),Z4460,(R Z7694 u94 94),(R u108 Z607 108)⟩,⟨(R u26 Z1396 26),(R Z5326 u87 87),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6428,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),Z7050,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R Z7216 u94 94),(R u65 Z67 65)⟩,⟨(R u79 Z793 79),(R Z4801 u87 87),Z7839,(R u79 Z793 79)⟩,⟨(R u100 Z1848 100),(R Z5820 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2682,Z6662,Z2682,Z2682⟩⟩,⟨⟨(R u38 Z262 38),Z3873,(R Z7355 u104 104),(R u38 Z262 38)⟩,⟨(R Z1019 u88 88),Z4987,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2039,(R Z6058 u94 94),Z2039,Z2039⟩,⟨(R u113 Z2953 113),(R Z6816 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4225 u106 106),Z7622,(R u26 Z475 26)⟩,⟨Z1277,Z5191,Z1277,Z1277⟩,⟨Z2319,Z6222,Z2319,Z2319⟩,⟨(R u63 Z3138 63),(R Z6969 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4621 u106 106),(R (R Z7717 u94 94) u104 104),(R u79 Z658 79)⟩,⟨Z1428,Z5396,Z1428,Z1428⟩,⟨(R u49 Z2524 49),(R Z6466 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),Z7097,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,(R (R Z7241 u94 94) u104 104),(R u65 Z127 65)⟩,⟨Z913,Z4880,Z913,Z913⟩,⟨Z1911,Z5857,Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R Z6711 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3986,Z7422,(R Z299 u102 102)⟩,⟨(R u24 Z1077 24),Z5048,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2130 u106 106),Z6100,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3012 u106 106),(R Z6841 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z539 79),Z4290,Z7644,(R u79 Z539 79)⟩,⟨(R u26 Z1298 26),(R Z5219 u87 87),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u38 Z2353 38),(R Z6268 u104 104),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3196,(R Z6994 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z706,Z4684,(R Z7746 u118 118),Z706⟩,⟨Z1491,Z5417,Z1491,Z1491⟩,⟨Z2541,(R (R Z6508 u94 94) u104 104),Z2541,Z2541⟩,⟨Z3357,(R Z7120 u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,Z7148,(R u65 Z22 65)⟩,⟨(R u79 Z745 79),Z4749,(R Z7781 u104 104),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5493 u87 87) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),Z6566,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z179,Z3765,(R Z7275 u104 104),Z179⟩,⟨(R u24 Z975 24),Z4918,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u38 Z1938 38),Z5990,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2837 127),(R Z6746 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z390,Z4092,(R Z7567 u94 94),Z390⟩,⟨(R (R Z1125 u88 88) u118 118),Z5085,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2204,Z6146,Z2204,Z2204⟩,⟨Z3071,(R Z6883 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z591 u44 44),(R Z4352 u87 87),Z7677,(R Z591 u44 44)⟩,⟨Z1371,Z5309,Z1371,Z1371⟩,⟨(R (R Z2395 u102 102) u106 106),Z6346,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),(R Z7032 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R Z7172 u118 118),(R u1 Z39 1)⟩,⟨(R u15 Z762 15),Z4782,(R Z7817 u118 118),(R u15 Z762 15)⟩,⟨(R Z1736 u36 36),Z5648,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2654,Z6618,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z221 65),Z3847,(R Z7332 u94 94),(R u65 Z221 65)⟩,⟨Z998,(R Z4945 u106 106),Z998,Z998⟩,⟨Z2015,Z6028,Z2015,Z2015⟩,⟨(R (R Z2910 u88 88) u104 104),Z6771,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4160,(R Z7598 u104 104),(R u65 Z447 65)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5168,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6194,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u108 Z3109 108),(R Z6921 u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z612,Z4484,(R (R Z7698 u94 94) u104 104),Z612⟩,⟨(R u32 Z1400 32),Z5348,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2476 u44 44),(R Z6442 u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3264,Z7058,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,Z7223,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4809 u87 87),(R Z7849 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5835,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2686,Z6672,Z2686,Z2686⟩⟩,⟨⟨Z275,Z3878,Z7361,Z275⟩,⟨Z1023,(R Z5029 u106 106),Z1023,Z1023⟩,⟨(R u38 Z2046 38),Z6066,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2961,(R Z6822 u104 104),Z2961,Z2961⟩⟩,⟨⟨Z496,Z4240,Z7631,Z496⟩,⟨(R Z1285 u90 90),Z5200,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2330,Z6232,Z2330,Z2330⟩,⟨(R u127 Z3153 127),Z6974,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,Z4636,(R Z7729 u94 94),Z671⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5401 u106 106),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u113 Z2528 113),Z6478,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),(R Z7105 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z139,Z3722,(R Z7247 u94 94),Z139⟩,⟨Z922,(R Z4887 u106 106),Z922,Z922⟩,⟨(R Z1920 u102 102),Z5869,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2744 113),Z6715,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4002,(R Z7427 u104 104),(R u15 Z315 15)⟩,⟨Z1083,Z5053,Z1083,Z1083⟩,⟨Z2135,Z6108,Z2135,Z2135⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6846 u118 118),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z550 79),Z4300,Z7649,(R u79 Z550 79)⟩,⟨(R u26 Z1302 26),Z5243,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u38 Z2357 38),(R Z6286 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3200,(R Z6999 u118 118),Z3200,Z3200⟩⟩,⟨⟨Z715,Z4700,(R Z7751 u104 104),Z715⟩,⟨(R Z1497 u94 94),(R Z5440 u87 87),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2545 49),(R Z6522 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3395,(R (R Z7126 u94 94) u118 118),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,(R Z7152 u104 104),(R u65 Z26 65)⟩,⟨(R u79 Z749 79),(R Z4761 u106 106),(R Z7799 u104 104),(R u79 Z749 79)⟩,⟨(R u32 (R u24 Z1621 24) 32),(R Z5502 u87 87),(R u32 (R u24 Z1621 24) 32),(R u32 (R u24 Z1621 24) 32)⟩,⟨(R u49 Z2610 49),(R Z6574 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z184,Z3774,Z7282,Z184⟩,⟨Z979,(R Z4922 u87 87),Z979,Z979⟩,⟨(R u38 Z1942 38),Z5998,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2855 u87 87),Z6752,(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4104,(R Z7578 u94 94),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1130 24),(R (R Z5095 u87 87) u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2214 u44 44),(R Z6162 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3092 u44 44),(R Z6894 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z599,(R Z4364 u87 87),(R Z7685 u118 118),Z599⟩,⟨Z1382,(R Z5315 u87 87),Z1382,Z1382⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6406 u94 94),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3252 127),(R Z7036 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R Z7181 u104 104),(R u1 Z43 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4787,(R Z7822 u104 104),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1789 u36 36),Z5701,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2670 u36 36),Z6628,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R Z7341 u118 118),(R u65 Z232 65)⟩,⟨Z1005,Z4950,Z1005,Z1005⟩,⟨(R Z2025 u104 104),Z6036,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6777 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,Z4180,Z7609,Z455⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5175 u106 106),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6202,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u108 Z3113 108),(R Z6930 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z633 15),Z4494,(R Z7706 u94 94),(R u15 Z633 15)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R Z5356 u106 106),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u108 Z2492 108),(R Z6450 u94 94),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7067,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,Z7228,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4832,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5843 u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u100 Z2690 100),(R Z6696 u118 118),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z285,Z3882,(R (R Z7381 u104 104) u118 118),Z285⟩,⟨Z1057,Z5033,Z1057,Z1057⟩,⟨Z2086,(R Z6076 u104 104),Z2086,Z2086⟩,⟨Z2976,Z6828,Z2976,Z2976⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4256 u87 87),(R Z7635 u94 94),(R (R Z509 u90 90) u106 106)⟩,⟨(R u26 Z1290 26),Z5205,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2344,Z6248,Z2344,Z2344⟩,⟨(R u127 Z3164 127),Z6981,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z692,(R Z4652 u106 106),(R Z7734 u104 104),Z692⟩,⟨(R Z1445 u96 96),Z5408,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u113 Z2532 113),(R Z6488 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,Z7109,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3737,Z7253,(R Z163 u36 36)⟩,⟨Z952,Z4898,Z952,Z952⟩,⟨(R u38 Z1926 38),Z5958,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u38 Z2761 38),Z6728,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u79 Z331 79),Z4032,(R Z7436 u94 94),(R u79 Z331 79)⟩,⟨(R u24 Z1087 24),Z5061,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2144,Z6122,Z2144,Z2144⟩,⟨(R u63 Z3025 63),Z6862,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4306,Z7659,(R u79 Z557 79)⟩,⟨(R u26 Z1306 26),(R Z5285 u106 106),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2361,Z6298,Z2361,Z2361⟩,⟨Z3215,(R Z7009 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R Z721 u94 94),Z4716,Z7756,(R Z721 u94 94)⟩,⟨(R u32 Z1503 32),(R Z5449 u87 87),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2549 49),(R Z6532 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3434,(R Z7130 u104 104),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3517,(R Z7157 u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z753 79),Z4767,Z7804,(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5506 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),Z6590,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z188,Z3800,(R Z7290 u118 118),Z188⟩,⟨(R u24 Z983 24),Z4933,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u38 Z1949 38),Z6006,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u24 Z2872 24),Z6760,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u1 Z414 1),Z4120,(R Z7585 u94 94),(R u1 Z414 1)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5100 u87 87),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2231,Z6172,Z2231,Z2231⟩,⟨(R Z3096 u44 44),Z6900,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z603,(R Z4444 u106 106),(R Z7689 u94 94),Z603⟩,⟨Z1392,(R Z5322 u87 87),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6414,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),Z7043,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R Z7191 u94 94),(R u65 Z63 65)⟩,⟨(R u79 Z786 79),Z4796,(R (R Z7830 u104 104) u118 118),(R u79 Z786 79)⟩,⟨(R u100 Z1800 100),Z5707,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2678,(R Z6642 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R (R Z7346 u94 94) u104 104),(R u65 Z239 65)⟩,⟨Z1012,(R Z4963 u87 87),Z1012,Z1012⟩,⟨(R u38 Z2032 38),Z6050,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2943 113),(R Z6791 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4196 u87 87),(R Z7614 u104 104),(R u26 Z469 26)⟩,⟨(R u26 Z1236 26),Z5186,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2313,Z6210,Z2313,Z2313⟩,⟨Z3119,(R Z6939 u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z647 79),Z4502,(R (R Z7712 u94 94) u104 104),(R u79 Z647 79)⟩,⟨(R u32 Z1411 32),Z5362,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 Z2514 49),Z6458,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),(R Z7075 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3697,(R Z7236 u118 118),(R u65 Z116 65)⟩,⟨Z903,(R Z4876 u106 106),Z903,Z903⟩,⟨(R u38 Z1875 38),(R Z5848 u106 106),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2695,(R Z6704 u118 118),Z2695,Z2695⟩⟩,⟨⟨(R Z295 u102 102),(R Z3946 u106 106),Z7396,(R Z295 u102 102)⟩,⟨(R Z1072 u87 87),(R Z5040 u106 106),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2121,Z6092,Z2121,Z2121⟩,⟨(R u26 Z2984 26),(R Z6836 u94 94),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z517 15),Z4268,(R Z7640 u94 94),(R u15 Z517 15)⟩,⟨(R u26 Z1294 26),(R Z5214 u87 87),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2349,Z6256,Z2349,Z2349⟩,⟨Z3177,(R Z6986 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z696,(R Z4668 u106 106),(R Z7741 u104 104),Z696⟩,⟨Z1465,Z5413,Z1465,Z1465⟩,⟨(R u113 Z2536 113),(R Z6496 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3327,(R Z7116 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3756,(R Z7258 u104 104),(R Z167 u36 36)⟩,⟨(R Z966 u87 87),Z4902,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u38 Z1930 38),Z5968,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2775,Z6732,Z2775,Z2775⟩⟩,⟨⟨(R Z349 u87 87),Z4044,(R Z7443 u94 94),(R Z349 u87 87)⟩,⟨(R u24 Z1091 24),Z5070,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2154,Z6130,Z2154,Z2154⟩,⟨(R u127 Z3050 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z568,(R Z4320 u87 87),Z7666,Z568⟩,⟨(R u26 Z1312 26),(R Z5293 u106 106),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u38 Z2365 38),Z6310,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7014 u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z727 15),Z4732,(R Z7764 u118 118),(R u15 Z727 15)⟩,⟨Z1510,(R (R Z5481 u87 87) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2570 113),Z6540,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3456,(R Z7135 u118 118),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3465,Z7144,(R u65 Z19 65)⟩,⟨(R u79 Z742 79),(R Z4744 u106 106),(R Z7778 u104 104),(R u79 Z742 79)⟩,⟨(R u32 Z1515 32),(R (R Z5490 u87 87) u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2593 u118 118),Z6560,(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u100 Z176 100),Z3762,Z7271,(R u100 Z176 100)⟩,⟨Z972,Z4908,Z972,Z972⟩,⟨(R u38 Z1935 38),Z5984,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 Z2815 63),(R Z6741 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4064 u87 87),Z7478,(R u24 Z372 24)⟩,⟨Z1108,(R Z5081 u106 106),Z1108,Z1108⟩,⟨(R Z2162 u44 44),Z6140,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3062 127),Z6880,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4343 u87 87) u106 106),(R Z7672 u104 104),(R Z588 u44 44)⟩,⟨(R Z1364 u31 31),Z5306,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2378,Z6338,Z2378,Z2378⟩,⟨(R u63 Z3237 63),(R (R Z7020 u104 104) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,Z7169,(R u1 Z36 1)⟩,⟨(R u15 Z759 15),(R Z4777 u106 106),Z7814,(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5639,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6604 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3829,(R Z7321 u94 94),(R u1 Z207 1)⟩,⟨(R u24 Z988 24),Z4939,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1990,(R Z6022 u118 118),Z1990,Z1990⟩,⟨(R (R Z2907 u88 88) u118 118),Z6767,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z440 65),Z4140,(R Z7595 u118 118),(R u65 Z440 65)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5134,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6188,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3106,(R Z6910 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u108 Z609 108),Z4464,(R (R Z7695 u94 94) u118 118),(R u108 Z609 108)⟩,⟨(R u26 Z1397 26),Z5344,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6434,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3261 127),(R Z7051 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,Z7217,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4806 u87 87) u106 106),(R Z7840 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5825,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u100 Z2683 100),Z6664,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u38 Z263 38),Z3874,Z7356,(R u38 Z263 38)⟩,⟨Z1020,Z4988,Z1020,Z1020⟩,⟨Z2040,(R Z6060 u94 94),Z2040,Z2040⟩,⟨(R u113 Z2955 113),Z6817,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4228 u106 106),(R Z7628 u118 118),(R u26 Z478 26)⟩,⟨Z1280,(R Z5193 u87 87),Z1280,Z1280⟩,⟨Z2326,(R Z6226 u118 118),Z2326,Z2326⟩,⟨(R u63 Z3140 63),Z6970,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4624 u106 106),(R (R Z7721 u94 94) u118 118),(R u79 Z659 79)⟩,⟨Z1429,(R Z5398 u106 106),Z1429,Z1429⟩,⟨(R u113 Z2525 113),(R Z6468 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),(R Z7100 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,(R Z7244 u94 94),(R u65 Z128 65)⟩,⟨(R Z914 u90 90),Z4881,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1912,Z5863,Z1912,Z1912⟩,⟨(R u113 Z2738 113),(R Z6712 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z300,(R Z3990 u87 87),(R Z7423 u94 94),Z300⟩,⟨(R u24 Z1078 24),Z5050,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2131 u106 106),Z6102,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3013 u90 90),Z6842,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z543 79),Z4292,(R Z7645 u104 104),(R u79 Z543 79)⟩,⟨(R u26 Z1299 26),(R Z5220 u87 87),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2354,Z6272,Z2354,Z2354⟩,⟨Z3197,Z6995,Z3197,Z3197⟩⟩,⟨⟨Z708,Z4688,Z7747,Z708⟩,⟨(R Z1494 u94 94),(R Z5431 u87 87),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2542 49),(R Z6512 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3359,(R (R Z7121 u94 94) u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,Z7149,(R u65 Z23 65)⟩,⟨(R u79 Z746 79),Z4751,(R Z7792 u118 118),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5496 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6568,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3767,(R (R Z7276 u104 104) u118 118),(R u100 Z180 100)⟩,⟨(R u24 Z976 24),Z4919,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u38 Z1939 38),Z5992,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2840 127),Z6747,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4096 u106 106),Z7568,(R Z400 u88 88)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z5087,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R Z2210 u44 44),Z6148,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3073,Z6884,Z3073,Z3073⟩⟩,⟨⟨Z593,(R Z4356 u87 87),Z7682,Z593⟩,⟨Z1375,Z5310,Z1375,Z1375⟩,⟨(R (R Z2396 u102 102) u106 106),Z6348,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3249 127),Z7033,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,Z7176,(R u1 Z40 1)⟩,⟨(R u15 Z763 15),Z4783,(R Z7819 u104 104),(R u15 Z763 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5650,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2656,Z6620,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z225 65),Z3848,Z7333,(R u65 Z225 65)⟩,⟨Z999,Z4947,Z999,Z999⟩,⟨Z2016,Z6030,Z2016,Z2016⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6773,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4164 u106 106),Z7601,(R u65 Z449 65)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5169,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6196,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3110,Z6922,Z3110,Z3110⟩⟩,⟨⟨Z618,(R Z4486 u106 106),(R Z7702 u94 94),Z618⟩,⟨(R u32 Z1401 32),Z5349,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2477 u44 44),(R Z6444 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3265 63),(R Z7061 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z7224,Z88⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4810 u87 87),(R Z7851 u118 118),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5839 u106 106),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u100 Z2687 100),Z6690,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z276,Z3879,(R Z7368 u118 118),Z276⟩,⟨Z1025,Z5030,Z1025,Z1025⟩,⟨Z2050,Z6068,Z2050,Z2050⟩,⟨Z2965,Z6825,Z2965,Z2965⟩⟩,⟨⟨(R Z506 u90 90),Z4244,(R Z7632 u118 118),(R Z506 u90 90)⟩,⟨(R Z1286 u90 90),(R Z5201 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2331,Z6236,Z2331,Z2331⟩,⟨(R u127 Z3154 127),(R Z6975 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z677,Z4640,(R (R Z7730 u94 94) u118 118),Z677⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5402 u106 106),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2529 113),Z6480,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3316 u96 96),Z7106,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨Z141,Z3724,Z7249,Z141⟩,⟨Z940,(R Z4888 u106 106),Z940,Z940⟩,⟨(R Z1922 u102 102),Z5870,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2745 113),Z6719,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4020,(R Z7432 u118 118),(R u15 Z318 15)⟩,⟨Z1084,Z5054,Z1084,Z1084⟩,⟨Z2141,Z6110,Z2141,Z2141⟩,⟨(R (R Z3017 u90 90) u106 106),Z6847,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4301,(R Z7650 u118 118),(R u79 Z551 79)⟩,⟨(R u26 Z1303 26),Z5245,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2358,(R Z6288 u118 118),Z2358,Z2358⟩,⟨Z3201,Z7000,Z3201,Z3201⟩⟩,⟨⟨(R Z718 u94 94),Z4704,(R (R Z7752 u104 104) u118 118),(R Z718 u94 94)⟩,⟨Z1499,(R Z5441 u87 87),Z1499,Z1499⟩,⟨(R u49 Z2546 49),(R (R Z6526 u94 94) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,(R Z7127 u94 94),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R Z7154 u104 104),(R u65 Z27 65)⟩,⟨(R u79 Z750 79),Z4764,(R Z7800 u104 104),(R u79 Z750 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5503 u87 87),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2621 113),(R Z6576 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3793,Z7287,(R u100 Z185 100)⟩,⟨Z980,Z4924,Z980,Z980⟩,⟨(R u38 Z1943 38),Z6000,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2859,(R Z6753 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4108,(R (R Z7581 u94 94) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1133 24),(R Z5097 u87 87),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u108 Z2217 108),(R Z6164 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3093,Z6895,Z3093,Z3093⟩⟩,⟨⟨(R u108 Z600 108),(R Z4366 u87 87),Z7686,(R u108 Z600 108)⟩,⟨Z1388,(R Z5319 u87 87),Z1388,Z1388⟩,⟨Z2401,(R Z6408 u94 94),Z2401,Z2401⟩,⟨(R u127 Z3253 127),Z7040,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,Z7185,(R u1 Z44 1)⟩,⟨(R u15 Z767 15),Z4791,(R Z7827 u104 104),(R u15 Z767 15)⟩,⟨(R u100 Z1796 100),Z5702,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2671 u36 36),(R Z6632 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,Z7342,(R u65 Z233 65)⟩,⟨Z1006,Z4951,Z1006,Z1006⟩,⟨(R Z2027 u104 104),Z6040,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2929 49),Z6778,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z459,Z4184,(R Z7610 u118 118),Z459⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5177 u106 106),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2295,Z6204,Z2295,Z2295⟩,⟨Z3115,Z6931,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z634 15),Z4496,(R Z7708 u94 94),(R u15 Z634 15)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5358,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u108 Z2493 108),(R Z6452 u94 94),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3269 63),(R Z7071 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R Z7231 u104 104),(R u1 Z92 1)⟩,⟨Z864,Z4835,Z864,Z864⟩,⟨Z1871,(R Z5845 u106 106),Z1871,Z1871⟩,⟨Z2691,Z6698,Z2691,Z2691⟩⟩,⟨⟨Z287,Z3883,Z7387,Z287⟩,⟨Z1058,(R Z5037 u106 106),Z1058,Z1058⟩,⟨Z2095,Z6080,Z2095,Z2095⟩,⟨Z2977,(R Z6829 u94 94),Z2977,Z2977⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4262,(R (R Z7636 u94 94) u104 104),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1291 26),Z5206,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2345,(R Z6250 u94 94),Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R Z6982 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z693,(R Z4656 u106 106),Z7737,Z693⟩,⟨(R (R Z1446 u90 90) u96 96),Z5409,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u113 Z2533 113),Z6490,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,(R Z7111 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3738,Z7254,(R Z164 u36 36)⟩,⟨Z953,Z4899,Z953,Z953⟩,⟨(R u38 Z1927 38),Z5960,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u38 Z2767 38),(R Z6729 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u79 Z335 79),Z4036,(R (R Z7437 u94 94) u104 104),(R u79 Z335 79)⟩,⟨(R u24 Z1088 24),(R Z5066 u106 106),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2145,Z6124,Z2145,Z2145⟩,⟨(R u63 Z3037 63),(R Z6863 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z562,Z4308,(R Z7660 u104 104),Z562⟩,⟨(R u26 Z1307 26),Z5288,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u38 Z2362 38),Z6302,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3224 u118 118),Z7010,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z722 u94 94),Z4720,(R Z7757 u118 118),(R Z722 u94 94)⟩,⟨(R u32 Z1504 32),(R Z5450 u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2550 49),Z6534,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3437,Z7131,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3536,Z7159,(R u65 Z31 65)⟩,⟨(R u79 Z754 79),Z4768,(R Z7806 u118 118),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5507 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6594 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z194,Z3810,Z7291,Z194⟩,⟨Z984,Z4934,Z984,Z984⟩,⟨(R u38 Z1950 38),Z6008,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u24 Z2875 24),Z6761,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u1 Z415 1),Z4124,(R (R Z7586 u94 94) u118 118),(R u1 Z415 1)⟩,⟨(R u24 Z1185 24),(R Z5101 u87 87),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2241,Z6174,Z2241,Z2241⟩,⟨(R Z3097 u44 44),Z6902,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 Z604 108),Z4448,(R (R Z7690 u94 94) u104 104),(R u108 Z604 108)⟩,⟨Z1393,(R Z5323 u87 87),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6416,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7046 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R Z7195 u104 104),(R u65 Z64 65)⟩,⟨(R u79 Z788 79),Z4797,(R Z7831 u104 104),(R u79 Z788 79)⟩,⟨Z1817,(R Z5817 u106 106),Z1817,Z1817⟩,⟨(R u100 Z2679 100),(R (R Z6648 u104 104) u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z244,Z3864,(R Z7350 u94 94),Z244⟩,⟨Z1016,(R Z4964 u87 87),Z1016,Z1016⟩,⟨(R u38 Z2033 38),Z6052,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2946 113),(R Z6807 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u26 Z471 26),Z4204,(R Z7615 u104 104),(R u26 Z471 26)⟩,⟨Z1254,Z5187,Z1254,Z1254⟩,⟨Z2314,Z6212,Z2314,Z2314⟩,⟨Z3124,(R Z6944 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),Z4504,(R (R Z7714 u94 94) u104 104),(R u79 Z648 79)⟩,⟨(R u32 Z1412 32),Z5393,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2515 49),Z6460,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7080 u118 118),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,Z7237,(R u65 Z117 65)⟩,⟨Z906,Z4877,Z906,Z906⟩,⟨Z1885,(R Z5849 u106 106),Z1885,Z1885⟩,⟨Z2700,Z6706,Z2700,Z2700⟩⟩,⟨⟨(R Z296 u102 102),Z3976,(R Z7397 u118 118),(R Z296 u102 102)⟩,⟨Z1074,Z5043,Z1074,Z1074⟩,⟨Z2122,(R Z6094 u118 118),Z2122,Z2122⟩,⟨Z2986,(R (R Z6837 u94 94) u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z518 15),Z4282,(R (R Z7641 u94 94) u118 118),(R u15 Z518 15)⟩,⟨(R u26 Z1295 26),(R (R Z5215 u87 87) u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u38 Z2350 38),Z6260,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3187,(R Z6989 u94 94),Z3187,Z3187⟩⟩,⟨⟨Z697,(R Z4672 u106 106),Z7742,Z697⟩,⟨(R Z1470 u31 31),Z5414,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2537 113),(R Z6498 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3328,Z7117,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z172,Z3758,(R Z7265 u104 104),Z172⟩,⟨Z967,Z4903,Z967,Z967⟩,⟨(R u38 Z1931 38),Z5970,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2806,Z6735,Z2806,Z2806⟩⟩,⟨⟨Z353,Z4052,(R Z7446 u104 104),Z353⟩,⟨(R u24 Z1092 24),Z5072,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2155,Z6132,Z2155,Z2155⟩,⟨(R u127 Z3051 127),(R Z6868 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z576,(R Z4322 u87 87),(R Z7667 u104 104),Z576⟩,⟨(R u26 Z1314 26),(R Z5294 u106 106),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u38 Z2366 38),Z6314,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R (R Z3228 u94 94) u118 118),Z7015,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z728 15),Z4733,Z7765,(R u15 Z728 15)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z5485 u87 87),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u113 Z2571 113),(R Z6544 u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3458,Z7136,Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37406 ok37406)
