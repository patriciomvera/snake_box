import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s26477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16644595832) (lf 57349) (lf 57349)) (node (lf 1053937981793255562) (lf 12482936890) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 65426915254343) (lf 9150503904843137646664) (lf 65426915254343) (lf 65426915254343)) (lf 8255135803)) (node (node (lf 5033271307) (lf 1008906383028650038) (lf 5033271307) (lf 5033271307)) (node (lf 65424633159703) (lf 810733700471226396) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398294557) (lf 7305577262904345001996) (lf 51133398294557) (lf 51133398294557)) (lf 3178761)) (node (node (lf 1543675923) (lf 1117015863829921888) (lf 1543675923) (lf 1543675923)) (node (lf 98531217821732469624815622) (lf 1080969471201902636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843815) (lf 8707754996888236507156) (lf 843815) (lf 843815)) (lf 3227975)) (node (node (lf 121506572230805) (lf 1116971880478834704) (lf 121506572230805) (lf 121506572230805)) (node (lf 121509793849541) (lf 8855301945472603127860) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852679219) (lf 108864805060676) (lf 7852679219) (lf 7852679219)) (lf 3277173))) (node (node (node (lf 1597579) (lf 1008895937198424092) (lf 1597579) (lf 1597579)) (node (lf 16040452263) (lf 117661166649416) (lf 16040452263) (lf 16040452263)) (node (lf 972895731106496662) (lf 8855446073854818779212) (lf 972895731106496662) (lf 972895731106496662)) (lf 17248985325)) (node (node (lf 24740957921293) (lf 1080971125435793466) (lf 24740957921293) (lf 24740957921293)) (node (lf 171531867521076) (lf 7527172387765978988572) (lf 171531867521076) (lf 171531867521076)) (node (lf 14832738461) (lf 6272640659568023879692) (lf 14832738461) (lf 14832738461)) (lf 3293461)) (node (node (lf 46731190509587) (lf 136349106503696) (lf 46731190509587) (lf 46731190509587)) (node (lf 40136939708425) (lf 981897974504865836) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621361844068057160) (lf 108863060230186) (lf 1621361844068057160) (lf 1621361844068057160)) (lf 3227987)) (node (node (lf 270351) (lf 10469670940) (lf 270351) (lf 270351)) (node (lf 1504262753983447054) (lf 8043618185729653817398) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 9224480056519836713138) (lf 9002983993249698086980) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 734172510832263184))) (node (node (node (lf 13221666949) (lf 119857706909740) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 16107044948) (lf 1466419) (lf 1466419)) (node (lf 123709622509769) (lf 8707493781512778776584) (lf 123709622509769) (lf 123709622509769)) (lf 2105583)) (node (node (lf 918813498284261508) (lf 927853686511222860) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1581213) (lf 8855401011470265925660) (lf 1581213) (lf 1581213)) (node (lf 876647) (lf 7969903243938975268876) (lf 876647) (lf 876647)) (lf 3375405)) (node (node (lf 12282159239) (lf 6862999522521609830416) (lf 12282159239) (lf 12282159239)) (node (lf 118760746303624) (lf 7600878309163263246382) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129722466349) (lf 129755526299716) (lf 62129722466349) (lf 62129722466349)) (lf 3440993)) (node (node (lf 6510092321) (lf 15033172012) (lf 6510092321) (lf 6510092321)) (node (lf 102158438020455122562727954) (lf 8855446063959214129210) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 8707854105766852788298) (lf 8121147479) (lf 8121147479)) (lf 1008895936393117712))) (node (node (node (lf 7305658333200028598407) (lf 837768497676632116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929061901273685835922) (lf 927827290380140572) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439179) (lf 7305793433487435923464) (lf 121510733439179) (lf 121510733439179)) (lf 17249018081)) (node (node (lf 7600842263877932630150) (lf 1080977173353726030) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1613893) (lf 1008905279020367916) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 97866467393556) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 14698111115) (lf 864770298930003984) (lf 14698111115) (lf 14698111115)) (node (lf 8634058124478226456770) (lf 8855446057362144362542) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194343) (lf 129756868477016) (lf 16175194343) (lf 16175194343)) (lf 3342697)) (node (node (lf 12282355879) (lf 12080283700) (lf 12282355879) (lf 12282355879)) (node (lf 51132995624981) (lf 8855365002464456196160) (lf 51132995624981) (lf 51132995624981)) (lf 8121131097) (lf 13087752250)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819744752848519196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 164929764409356) (lf 109964048269376) (lf 164929764409356) (lf 164929764409356)) (node (lf 12618104419557713690646) (lf 1080973869248577608) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 2056379)) (node (node (lf 10403029131) (lf 864793393975787578) (lf 10403029131) (lf 10403029131)) (node (lf 135801968320663) (lf 8264961085922410414108) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555702301) (lf 8117234002149041668108) (lf 53332555702301) (lf 53332555702301)) (lf 3326217)) (node (node (lf 10134659219) (lf 85771570872336) (lf 10134659219) (lf 10134659219)) (node (lf 127008023060679) (lf 109956800512044) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 120956211920916) (lf 16040911015) (lf 16040911015)) (lf 3195211)) (node (node (lf 88521223348365) (lf 8855446040869469945872) (lf 88521223348365) (lf 88521223348365)) (node (lf 130305886871693) (lf 918833285667848244) (lf 130305886871693) (lf 130305886871693)) (node (lf 8255332403) (lf 7969903274725300846660) (lf 8255332403) (lf 8255332403)) (lf 3449251))) (node (node (node (lf 1089541) (lf 1116982328255512604) (lf 1089541) (lf 1089541)) (node (lf 131403384971407) (lf 136352864600136) (lf 131403384971407) (lf 131403384971407)) (node (lf 1777753) (lf 8855419053356566134862) (lf 1777753) (lf 1777753)) (lf 2105565)) (node (node (lf 81000833945388945089052676) (lf 918841539252813888) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824107) (lf 9150485866255372320796) (lf 12550824107) (lf 12550824107)) (node (lf 1585320401323098144) (lf 7305793435686459179020) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3473693)) (node (node (lf 10182981059645083369476) (lf 7600761199080276983824) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 5973286981) (lf 123151745450028) (lf 5973286981) (lf 5973286981)) (node (lf 7181262891) (lf 120957688315946) (lf 7181262891) (lf 7181262891)) (lf 3277145)) (node (node (lf 1319063) (lf 131951865233436) (lf 1319063) (lf 1319063)) (node (lf 131405532684431) (lf 864793388674187322) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724918087124272185396) (lf 8707773038774536716358) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 878301992559493136))) (node (node (node (lf 2617319431) (lf 131952334995500) (lf 2617319431) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 131955757547606) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1117015867454570696) (lf 81372987424776) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 140754267586798)) (node (node (lf 1171471) (lf 981896882039767116) (lf 1171471) (lf 1171471)) (node (lf 175930450911264) (lf 8855446047466539712540) (lf 175930450911264) (lf 175930450911264)) (node (lf 1892581) (lf 118756651761676) (lf 1892581) (lf 1892581)) (lf 3359023)) (node (node (lf 1269787) (lf 7600869285471334072336) (lf 1269787) (lf 1269787)) (node (lf 58829979639883) (lf 864786791604420654) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177963) (lf 1654858) (lf 16175177963) (lf 16175177963)) (lf 3539297)) (node (node (lf 15100813457) (lf 100067235512366) (lf 15100813457) (lf 15100813457)) (node (lf 133605361344659) (lf 900825484228100160) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130803) (lf 134154512400466) (lf 16712130803) (lf 16712130803)) (lf 13087506460))) (node (node (node (lf 9740205138888510980100) (lf 981891933230809140) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64324987412501) (lf 1080949679992438812) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410684874907) (lf 7969885227341442498568) (lf 120410684874907) (lf 120410684874907)) (lf 17248821441)) (node (node (lf 1224988445433233416) (lf 123156241842260) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 97926681115941660810297348) (lf 1008906378532012076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893029) (lf 115458653700116) (lf 893029) (lf 893029)) (lf 3473729)) (node (node (lf 15944730714125) (lf 7527172381168909221904) (lf 15944730714125) (lf 15944730714125)) (node (lf 8634058124478159274122) (lf 7084387492795500675124) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 134156257230956) (lf 16040943791) (lf 16040943791)) (lf 3260781)) (node (node (lf 15503646887) (lf 136351522422836) (lf 15503646887) (lf 15503646887)) (node (lf 51133264076869) (lf 1116998268757901376) (lf 51133264076869) (lf 51133264076869)) (lf 136905775554777) (lf 13691543628)))) (node (node (node (node (lf 1335429) (lf 918823944650850332) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (node (lf 135804250415303) (lf 8265123239698251857992) (lf 135804250415303) (lf 135804250415303)) (lf 16846250171)) (node (node (lf 13624270987) (lf 927848738104918074) (lf 13624270987) (lf 13624270987)) (node (lf 135252212498582) (lf 8855274910680699322396) (lf 135252212498582) (lf 135252212498582)) (node (lf 15101305051) (lf 107761535320076) (lf 15101305051) (lf 15101305051)) (lf 3293453)) (node (node (lf 12013723795) (lf 100065222246416) (lf 12013723795) (lf 12013723795)) (node (lf 8486466157489772093634) (lf 1080973869248479276) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1108016365720617126) (lf 8117513229723985657876) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342667)) (node (node (lf 14832378013) (lf 95667980976156) (lf 14832378013) (lf 14832378013)) (node (lf 1062970472097464516) (lf 927840484922605620) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846332147) (lf 120959433146436) (lf 16846332147) (lf 16846332147)) (lf 3359103))) (node (node (node (lf 1409392645) (lf 105564055535660) (lf 1409392645) (lf 1409392645)) (node (lf 1974447) (lf 119860458373196) (lf 1974447) (lf 1974447)) (node (lf 53332287348809) (lf 1080987063388209236) (lf 53332287348809) (lf 53332287348809)) (lf 1941725)) (node (node (lf 112709673787531) (lf 1008911880586788928) (lf 112709673787531) (lf 112709673787531)) (node (lf 16845856939) (lf 9150503880653881835548) (lf 16845856939) (lf 16845856939)) (node (lf 123709890961569) (lf 7969876222341210996748) (lf 123709890961569) (lf 123709890961569)) (lf 3473695)) (node (node (lf 98966516703378) (lf 9150287701274697891856) (lf 98966516703378) (lf 98966516703378)) (node (lf 119310502125765) (lf 1080987063388209196) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726059) (lf 118759201898546) (lf 15906726059) (lf 15906726059)) (lf 3490139)) (node (node (lf 1237135) (lf 12214255660) (lf 1237135) (lf 1237135)) (node (lf 130855776862350) (lf 900822185693216826) (lf 130855776862350) (lf 130855776862350)) (node (lf 16712114419) (lf 8707836089169320017990) (lf 16712114419) (lf 16712114419)) (lf 918823943845543952))) (node (node (node (lf 10134560903) (lf 918841538044854318) (lf 10134560903) (lf 10134560903)) (node (lf 102816619585683) (lf 136354072559706) (lf 102816619585683) (lf 102816619585683)) (node (lf 1117015867454570696) (lf 107761266884616) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 8657969249)) (node (node (lf 5301985295) (lf 113260637093966) (lf 5301985295) (lf 5301985295)) (node (lf 565315) (lf 900815587817930796) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 7969939272735994298380) (lf 1876131) (lf 1876131)) (lf 3522863)) (node (node (lf 3959644179) (lf 8855247882485865283600) (lf 3959644179) (lf 3959644179)) (node (lf 120410416455883) (lf 7527172397661583638574) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 1769560) (lf 15906676941) (lf 15906676941)) (lf 3260771)) (node (node (lf 319523) (lf 11677630510) (lf 319523) (lf 319523)) (node (lf 1089990970752647314) (lf 918839882737614912) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 134155183489116) (lf 16577880279) (lf 16577880279)) (lf 1597484))) (node (node (node (lf 9731907719) (lf 864791194952532022) (lf 9731907719) (lf 9731907719)) (node (lf 134702322573461) (lf 7379481341585722294300) (lf 134702322573461) (lf 134702322573461)) (node (lf 1126020867820241050) (lf 115457848393736) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3219847)) (node (node (lf 9731956877) (lf 1008923977362178134) (lf 9731956877) (lf 9731956877)) (node (lf 125907840311429) (lf 1080966172666970156) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693637) (lf 134150351650836) (lf 7315693637) (lf 7315693637)) (lf 3178821)) (node (node (lf 51129237020685) (lf 9150485859658302554128) (lf 51129237020685) (lf 51129237020685)) (node (lf 42336231399437) (lf 8264979113515059462196) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855513644349823500462) (lf 108863060230186) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375473)) (node (node (lf 1400875) (lf 113261912113206) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 8855419045659984740416) (lf 48933972254741) (lf 48933972254741)) (lf 1153058410315284696) (lf 14362632278)))) (node (node (node (node (lf 1335431) (lf 89620667334684) (lf 1335431) (lf 1335431)) (node (lf 11745452199) (lf 136352327729216) (lf 11745452199) (lf 11745452199)) (node (lf 118211661586583) (lf 981896874993287244) (lf 118211661586583) (lf 118211661586583)) (lf 2056437)) (node (node (lf 7453250302387237781643) (lf 981886984287633466) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8120705079) (lf 8043645193033766928412) (lf 8120705079) (lf 8120705079)) (node (lf 14832853149) (lf 118756651761676) (lf 14832853149) (lf 14832853149)) (lf 3457297)) (node (node (lf 14161436819) (lf 9664364560) (lf 14161436819) (lf 14161436819)) (node (lf 8486466157489704943750) (lf 981896874993221676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361844068073572) (lf 9003001981259928535060) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3457359)) (node (node (lf 14832345229) (lf 105563585773596) (lf 14832345229) (lf 14832345229)) (node (lf 8707854107422429315212) (lf 1008905279020630068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 8117513256112264724548) (lf 16577880243) (lf 16577880243)) (lf 3539327))) (node (node (node (lf 10000343173) (lf 112163272884268) (lf 10000343173) (lf 10000343173)) (node (lf 1974465) (lf 117661569302606) (lf 1974465) (lf 1974465)) (node (lf 66526963769429) (lf 76974940848136) (lf 66526963769429) (lf 66526963769429)) (lf 1007727)) (node (node (lf 112710479126669) (lf 963880284506996808) (lf 112710479126669) (lf 112710479126669)) (node (lf 1532085) (lf 1008892084881096732) (lf 1532085) (lf 1532085)) (node (lf 140752589652128) (lf 108861046964236) (lf 140752589652128) (lf 140752589652128)) (lf 3309863)) (node (node (lf 1237015) (lf 79170474704912) (lf 1237015) (lf 1237015)) (node (lf 118760746303684) (lf 7600869301964008489006) (lf 118760746303684) (lf 118760746303684)) (node (lf 16846250155) (lf 1605700) (lf 16846250155) (lf 16846250155)) (lf 3277149)) (node (node (lf 4362346525) (lf 13825065004) (lf 4362346525) (lf 4362346525)) (node (lf 47834460741651) (lf 8265069188806141919290) (lf 47834460741651) (lf 47834460741651)) (node (lf 136905641205941) (lf 129755928952906) (lf 136905641205941) (lf 136905641205941)) (lf 107212048072720))) (node (node (node (lf 13355835527) (lf 981891932828155950) (lf 13355835527) (lf 13355835527)) (node (lf 6863008549520194945170) (lf 837755296490553372) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 67626206978123) (lf 8707610875103090622472) (lf 67626206978123) (lf 67626206978123)) (lf 2105585)) (node (node (lf 11745222795) (lf 981897981551394894) (lf 11745222795) (lf 11745222795)) (node (lf 1614019) (lf 837768490630152236) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 8707836057283482812428) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 10537361547) (lf 8264979093723850162192) (lf 10537361547) (lf 10537361547)) (node (lf 120410282221707) (lf 8265060175009817395246) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211023) (lf 118761349382226) (lf 7584211023) (lf 7584211023)) (lf 3211625)) (node (node (lf 1400995) (lf 100067638165556) (lf 1400995) (lf 1400995)) (node (lf 64327403610195) (lf 9150503900445091135552) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577650871) (lf 8707854110164899299410) (lf 16577650871) (lf 16577650871)) (lf 13087703092))) (node (node (node (lf 13490069641) (lf 100066497560630) (lf 13490069641) (lf 13490069641)) (node (lf 3691405351) (lf 6862999529118679597084) (lf 3691405351) (lf 3691405351)) (node (lf 53332555817045) (lf 134149546344456) (lf 53332555817045) (lf 53332555817045)) (lf 3326211)) (node (node (lf 10805715085) (lf 1080983770423492698) (lf 10805715085) (lf 10805715085)) (node (lf 1026930679425286276) (lf 105558753935404) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 7969876226739257507860) (lf 16443547845) (lf 16443547845)) (lf 3293509)) (node (node (lf 10478164982626875817996) (lf 9150503874056812068880) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 59929625468997) (lf 864790090139303988) (lf 59929625468997) (lf 59929625468997)) (node (lf 17248952557) (lf 8117540263416377835562) (lf 17248952557) (lf 17248952557)) (lf 3539313)) (node (node (lf 102816082649227) (lf 136351656640566) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045589) (lf 9150666030031676768320) (lf 64327672045589) (lf 64327672045589)) (lf 2056315) (lf 15033983072))))) (node (node (node (node (node (lf 90117) (lf 89620667007004) (lf 90117) (lf 90117)) (node (lf 1053944578863022218) (lf 123157785346106) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48934106488855) (lf 963880277192114248) (lf 48934106488855) (lf 48934106488855)) (lf 2056435)) (node (node (lf 2885902347) (lf 1008913531129298998) (lf 2885902347) (lf 2885902347)) (node (lf 100617327796375) (lf 8043591149838238384156) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398229021) (lf 81373255860236) (lf 51133398229021) (lf 51133398229021)) (lf 3211529)) (node (node (lf 3422724115) (lf 1117015865977405536) (lf 3422724115) (lf 3422724115)) (node (lf 118211393167559) (lf 1116998268757737516) (lf 118211393167559) (lf 118211393167559)) (node (lf 7986798631) (lf 111060607123476) (lf 7986798631) (lf 7986798631)) (lf 3293511)) (node (node (lf 10537361549) (lf 8265105194513416765456) (lf 10537361549) (lf 10537361549)) (node (lf 130305886871749) (lf 7600959377255090946100) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986896979) (lf 7969885260326791331908) (lf 7986896979) (lf 7986896979)) (lf 3309941))) (node (node (node (lf 1335443) (lf 1008913529384468508) (lf 1335443) (lf 1335443)) (node (lf 16040452239) (lf 119860189937736) (lf 16040452239) (lf 16040452239)) (node (lf 1108004270019068054) (lf 9150593979034708475980) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 17248985309)) (node (node (lf 42333143965709) (lf 1116994973108994106) (lf 42333143965709) (lf 42333143965709)) (node (lf 1531963) (lf 7600959364060951412764) (lf 1531963) (lf 1531963)) (node (lf 1008927827197264028) (lf 6567806579146423091212) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3326229)) (node (node (lf 46732801187861) (lf 6641530507245635469328) (lf 46732801187861) (lf 46732801187861)) (node (lf 5973286983) (lf 1008919572671741996) (lf 5973286983) (lf 5973286983)) (node (lf 1925227) (lf 1392682) (lf 1925227) (lf 1925227)) (lf 3277139)) (node (node (lf 221199) (lf 117658213859356) (lf 221199) (lf 221199)) (node (lf 131405532717255) (lf 8264979114614571089974) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 8707854102468317904964) (lf 2007157) (lf 2007157)) (lf 89619861700624))) (node (node (node (lf 882786900221427845) (lf 119859854393388) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 32439284441139) (lf 16643981396) (lf 32439284441139) (lf 32439284441139)) (node (lf 136904298930391) (lf 81372987424776) (lf 136904298930391) (lf 136904298930391)) (lf 2056439)) (node (node (lf 918820095555379338) (lf 112163272949836) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1482909) (lf 8265123215508996046876) (lf 1482909) (lf 1482909)) (node (lf 942183) (lf 8117477196528920117260) (lf 942183) (lf 942183)) (lf 3391789)) (node (node (lf 14429642887) (lf 7084360451406527102992) (lf 14429642887) (lf 14429642887)) (node (lf 118760746287240) (lf 7527109347266800336942) (lf 118760746287240) (lf 118760746287240)) (node (lf 13429734148749317144652) (lf 134153572876356) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3473761)) (node (node (lf 10805813393) (lf 16107044908) (lf 10805813393) (lf 10805813393)) (node (lf 133605361377491) (lf 9150593969139103825978) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 118761349382226) (lf 8121147447) (lf 8121147447)) (lf 1008913528579162128))) (node (node (node (lf 1122313) (lf 864790095440904244) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 963856087935975452) (lf 1482805) (lf 1482805)) (node (lf 121510733439131) (lf 107761266884616) (lf 121510733439131) (lf 121510733439131)) (lf 17249018049)) (node (node (lf 1187857) (lf 117660831105108) (lf 1187857) (lf 1187857)) (node (lf 46734412161093) (lf 1080962874132037676) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 107762072190996) (lf 1990819) (lf 1990819)) (lf 3375425)) (node (node (lf 14698373275) (lf 8265006115321614434320) (lf 14698373275) (lf 14698373275)) (node (lf 8043708269824413548682) (lf 9150593962542034059310) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194319) (lf 134154915053656) (lf 16175194319) (lf 16175194319)) (lf 3178861)) (node (node (lf 11745419399) (lf 117659824472116) (lf 11745419399) (lf 11745419399)) (node (lf 64327135158341) (lf 9150512907644345892928) (lf 64327135158341) (lf 64327135158341)) (lf 991349) (lf 12886237248)))) (node (node (node (node (lf 1106053) (lf 837759151358033948) (lf 1106053) (lf 1106053)) (node (lf 164933992292394) (lf 112163071557696) (lf 164933992292394) (lf 164933992292394)) (node (lf 119311441748167) (lf 1117002666804412488) (lf 119311441748167) (lf 119311441748167)) (lf 16846315739)) (node (node (lf 11476770955) (lf 900822190994817082) (lf 11476770955) (lf 11476770955)) (node (lf 100617260679318) (lf 7084387479601361141788) (lf 100617260679318) (lf 100617260679318)) (node (lf 51132995575837) (lf 8707529812508821061644) (lf 51132995575837) (lf 51132995575837)) (lf 3178765)) (node (node (lf 10403094675) (lf 9664036880) (lf 10403094675) (lf 10403094675)) (node (lf 118210990497927) (lf 963880277192015916) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 129752305074196) (lf 16577781959) (lf 16577781959)) (lf 3244363)) (node (node (lf 10805813397) (lf 9150593946049359642640) (lf 10805813397) (lf 10805813397)) (node (lf 130306960629957) (lf 8043699249423435006004) (lf 130306960629957) (lf 130306960629957)) (node (lf 7718199347) (lf 8117477227315245695044) (lf 7718199347) (lf 7718199347)) (lf 3187075))) (node (node (node (lf 872488965) (lf 98966985670700) (lf 872488965) (lf 872488965)) (node (lf 1071952929991475342) (lf 113263388508236) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332287348821) (lf 8855446074954330406990) (lf 53332287348821) (lf 53332287348821)) (lf 16443613405)) (node (node (lf 81000834017446539126980612) (lf 927847087293972544) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824091) (lf 918820091528314908) (lf 12550824091) (lf 12550824091)) (node (lf 12987084341976316444704) (lf 7453367388276404027404) (lf 12987084341976316444704) (lf 12987084341976316444704)) (lf 3490077)) (node (node (lf 99516339626131) (lf 702640712344371216) (lf 99516339626131) (lf 99516339626131)) (node (lf 48933166948361) (lf 136347495596076) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 134151828045866) (lf 16040960235) (lf 16040960235)) (lf 3359067)) (node (node (lf 1319055) (lf 136349911810076) (lf 1319055) (lf 1319055)) (node (lf 130855776895174) (lf 8855301948771138011194) (lf 130855776895174) (lf 130855776895174)) (node (lf 112434528969722038816768052) (lf 115462009143366) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 837759150552727568))) (node (node (node (lf 4764803079) (lf 136350381572140) (lf 4764803079) (lf 4764803079)) (node (lf 102816619602099) (lf 136353804124246) (lf 102816619602099) (lf 102816619602099)) (node (lf 123159866687688) (lf 7969660047360073564168) (lf 123159866687688) (lf 123159866687688)) (lf 8658034801)) (node (node (lf 3154255887) (lf 1008918477656555596) (lf 3154255887) (lf 3154255887)) (node (lf 1581217) (lf 9150593952646429409308) (lf 1581217) (lf 1581217)) (node (lf 1925349) (lf 120955675049996) (lf 1925349) (lf 1925349)) (lf 3408175)) (node (node (lf 1946378259) (lf 810727103401459728) (lf 1946378259) (lf 1946378259)) (node (lf 50033081278475) (lf 8265006131814288850990) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726093) (lf 120959835799626) (lf 15906726093) (lf 15906726093)) (lf 3162467)) (node (node (lf 15101075617) (lf 105564793733166) (lf 15101075617) (lf 15101075617)) (node (lf 1089990970954113218) (lf 8265042170506912530496) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130791) (lf 120960775323736) (lf 16712130791) (lf 16712130791)) (lf 360483))) (node (node (node (lf 1188989884648439812) (lf 1008905283517022260) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7852171285) (lf 1116978477548273692) (lf 7852171285) (lf 7852171285)) (node (lf 138003407855771) (lf 8707754990291166740488) (lf 138003407855771) (lf 138003407855771)) (lf 3162371)) (node (node (lf 1224996691971784716) (lf 123158389325908) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 97926681115943859833552900) (lf 1116992771199516716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 958565) (lf 118757188632596) (lf 958565) (lf 958565)) (lf 3506497)) (node (node (lf 51129237069845) (lf 7600959357463881646096) (lf 51129237069845) (lf 51129237069845)) (node (lf 1679437) (lf 7379535397975390371892) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 7305793449980110340134) (lf 16040911055) (lf 16040911055)) (lf 3309933)) (node (node (lf 8486322024707295297670) (lf 105565330604086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327672078421) (lf 8855401031261475225664) (lf 64327672078421) (lf 64327672078421)) (lf 141303956283609) (lf 13691805772)))) (node (node (node (node (lf 1597573) (lf 918841536836894748) (lf 1597573) (lf 1597573)) (node (lf 1360147563759878182) (lf 119859653066816) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 119311441649815) (lf 9150566955237920948296) (lf 119311441649815) (lf 119311441649815)) (lf 16846119099)) (node (node (lf 11476885643) (lf 107214866645050) (lf 11476885643) (lf 11476885643)) (node (lf 1107986125593821334) (lf 7379562406379015110684) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709890977949) (lf 108861046964236) (lf 123709890977949) (lf 123709890977949)) (lf 3326221)) (node (node (lf 14161207443) (lf 105562780467216) (lf 14161207443) (lf 14161207443)) (node (lf 7896134315035445444742) (lf 1117002666804314156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121098343) (lf 9002956945263654748180) (lf 8121098343) (lf 8121098343)) (lf 3359055)) (node (node (lf 10537312397) (lf 98966515908636) (lf 10537312397) (lf 10537312397)) (node (lf 990904631520952460) (lf 8043708256622689763380) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662547) (lf 129755526299716) (lf 16443662547) (lf 16443662547)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 109962102112300) (lf 4630618117) (lf 4630618117)) (node (lf 12953444497) (lf 123158993305676) (lf 12953444497) (lf 12953444497)) (node (lf 66526963769431) (lf 1117015860944044116) (lf 66526963769431) (lf 66526963769431)) (lf 1153058959936815324)) (node (node (lf 112710479093899) (lf 1080969474624847936) (lf 112710479093899) (lf 112710479093899)) (node (lf 1126002723126591642) (lf 927827290783072284) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140752589652184) (lf 8117450174931155845132) (lf 140752589652184) (lf 140752589652184)) (lf 3490079)) (node (node (lf 98966046916740) (lf 810727101253910544) (lf 98966046916740) (lf 98966046916740)) (node (lf 110514274869385) (lf 1117015860944044076) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 120958225186866) (lf 16040943819) (lf 16040943819)) (lf 3539291)) (node (node (lf 87971266216078) (lf 12885426220) (lf 87971266216078) (lf 87971266216078)) (node (lf 1071970524325265550) (lf 8265042167208377647162) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16443662517) (lf 115462277578826) (lf 16443662517) (lf 16443662517)) (lf 918841536031588368))) (node (node (node (lf 11208302727) (lf 927848737299611694) (lf 11208302727) (lf 11208302727)) (node (lf 133603213631667) (lf 131956428636256) (lf 133603213631667) (lf 133603213631667)) (node (lf 136354476007624) (lf 1114120) (lf 136354476007624) (lf 136354476007624)) (lf 8657969217)) (node (node (lf 9731956875) (lf 113262784577614) (lf 9731956875) (lf 9731956875)) (node (lf 581699) (lf 927837185984806956) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 8117513225325939146764) (lf 1925351) (lf 1925351)) (lf 3162419)) (node (node (lf 6107127827) (lf 8264961079325340647440) (lf 6107127827) (lf 6107127827)) (node (lf 129206509478091) (lf 900815588623450158) (lf 129206509478091) (lf 129206509478091)) (node (lf 1080994218402152652) (lf 1802332) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3309923)) (node (node (lf 352291) (lf 123156980039726) (lf 352291) (lf 352291)) (node (lf 8929206034056095482002) (lf 8043699256020504772672) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 134156257230956) (lf 16577880247) (lf 16577880247)) (lf 11678277678))) (node (node (node (lf 13490004103) (lf 900827140072210486) (lf 13490004103) (lf 13490004103)) (node (lf 16443154581) (lf 8264925057125391384604) (lf 16443154581) (lf 16443154581)) (node (lf 1126020867820175514) (lf 118756383326216) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3285391)) (node (node (lf 9731956873) (lf 1080981571400237142) (lf 9731956873) (lf 9731956873)) (node (lf 1026932878649893058) (lf 900825483422728236) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564549) (lf 7305793440084505690132) (lf 7852564549) (lf 7852564549)) (lf 3195205)) (node (node (lf 10477894764999764770828) (lf 7600977371862391160848) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 59929625469003) (lf 8855274923874838855732) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974385) (lf 8707755008982864412714) (lf 1974385) (lf 1974385)) (lf 3457393)) (node (node (lf 32438747504683) (lf 12214501430) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327403610133) (lf 9150566950839874437184) (lf 64327403610133) (lf 64327403610133)) (lf 136905708437720) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 107212853379100) (lf 1597575) (lf 1597575)) (node (lf 11745452175) (lf 112163608428616) (lf 11745452175) (lf 11745452175)) (node (lf 135804116164759) (lf 1008918473160163404) (lf 135804116164759) (lf 135804116164759)) (lf 16846266589)) (node (node (lf 1155085) (lf 981891933633462330) (lf 1155085) (lf 1155085)) (node (lf 8120705077) (lf 8265006121918684200988) (lf 8120705077) (lf 8120705077)) (node (lf 15101305037) (lf 120955675049996) (lf 15101305037) (lf 15101305037)) (lf 3490065)) (node (node (lf 7748434236364146507923) (lf 119856431841296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1646665) (lf 1008918473160097836) (lf 1646665) (lf 1646665)) (node (lf 1621357445350457416) (lf 1359910) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3490127)) (node (node (lf 8117288054694580748428) (lf 109961632350236) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1062970472097415308) (lf 1080962874132299828) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16846315731) (lf 9002956971651933814852) (lf 16846315731) (lf 16846315731)) (lf 119859854393379))) (node (node (node (lf 13221568645) (lf 113260637044780) (lf 13221568645) (lf 13221568645)) (node (lf 1974417) (lf 136353267253326) (lf 1974417) (lf 1974417)) (node (lf 66526426865737) (lf 7305541231908302716936) (lf 66526426865737) (lf 66526426865737)) (lf 1720445434587955310)) (node (node (lf 112710479093893) (lf 1080973872671359048) (lf 112710479093893) (lf 112710479093893)) (node (lf 1532061) (lf 1080949679992766492) (lf 1532061) (lf 1532061)) (node (lf 140752589619360) (lf 8707754992490189996044) (lf 140752589619360) (lf 140752589619360)) (lf 3326247)) (node (node (lf 5838921751) (lf 1116971880478507024) (lf 5838921751) (lf 5838921751)) (node (lf 972888033719779464) (lf 8043591159733843034158) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15772246187) (lf 115461874925636) (lf 15772246187) (lf 15772246187)) (lf 3318163)) (node (node (lf 6509830173) (lf 688172) (lf 6509830173) (lf 6509830173)) (node (lf 63227757748243) (lf 1008908577555513402) (lf 63227757748243) (lf 63227757748243)) (node (lf 16443547829) (lf 134153975529546) (lf 16443547829) (lf 16443547829)) (lf 963877532305375248))) (node (node (node (lf 11208417415) (lf 1008913530592428078) (lf 11208417415) (lf 11208417415)) (node (lf 8929061901273753084066) (lf 864776894657429532) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133398212635) (lf 93467615510536) (lf 51133398212635) (lf 51133398212635)) (lf 2105569)) (node (node (lf 13892706443) (lf 1008919577168183374) (lf 13892706443) (lf 13892706443)) (node (lf 1630403) (lf 864790088797028396) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 9002983962463372509196) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 14698127515) (lf 9150422809263519252496) (lf 14698127515) (lf 14698127515)) (node (lf 129206375243915) (lf 7896134300734210031662) (lf 129206375243915) (lf 129206375243915)) (node (lf 7584210991) (lf 120960372670546) (lf 7584210991) (lf 7584210991)) (lf 3228009)) (node (node (lf 1466531) (lf 105565196386356) (lf 1466531) (lf 1466531)) (node (lf 48933972369429) (lf 927847081992372288) (lf 48933972369429) (lf 48933972369429)) (node (lf 9150697582724241866934) (lf 9003002015344788996178) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 12215148598))) (node (node (node (lf 900799099506311300) (lf 107214598209590) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3691405335) (lf 7084360458003596869660) (lf 3691405335) (lf 3691405335)) (node (lf 53332555817037) (lf 8707836055084459556872) (lf 53332555817037) (lf 53332555817037)) (lf 3350935)) (node (node (lf 10805715081) (lf 1117012565295038554) (lf 10805715081) (lf 10805715081)) (node (lf 1026932878448541828) (lf 963875879145439276) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134156258156740) (lf 8117450179329202356244) (lf 134156258156740) (lf 134156258156740)) (lf 3342661)) (node (node (lf 10478164980977407000588) (lf 927820693713305616) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 51132458639373) (lf 7896071253637961613364) (lf 51132458639373) (lf 51132458639373)) (node (lf 140753663541484) (lf 120958225186866) (lf 140753663541484) (lf 140753663541484)) (lf 3539315)) (node (node (lf 129204361715851) (lf 105565599039546) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327135043605) (lf 8043699260418551283784) (lf 64327135043605) (lf 64327135043605)) (lf 8255332443) (lf 16107462768))))) (node (node (node (node (node (lf 155655) (lf 107212853051420) (lf 155655) (lf 155655)) (node (lf 8633913991695749628042) (lf 131953878499386) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104419557713788998) (lf 981894675970031688) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2056427)) (node (node (lf 5033517067) (lf 1080971125167358006) (lf 5033517067) (lf 5033517067)) (node (lf 135801968418983) (lf 8264952078723155656732) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767885) (lf 7748299120674179547148) (lf 53332555767885) (lf 53332555767885)) (lf 3227913)) (node (node (lf 5570207763) (lf 1117024659922944112) (lf 5570207763) (lf 5570207763)) (node (lf 127007486189767) (lf 918844280247222316) (lf 127007486189767) (lf 127007486189767)) (node (lf 6912794663) (lf 115458653700116) (lf 6912794663) (lf 6912794663)) (lf 3342663)) (node (node (lf 121506572230797) (lf 8265123208911926280208) (lf 121506572230797) (lf 121506572230797)) (node (lf 112713566560397) (lf 8265042163909842763828) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986896947) (lf 111063828348996) (lf 7986896947) (lf 7986896947)) (lf 3342709))) (node (node (node (lf 1597587) (lf 1080953531236483100) (lf 1597587) (lf 1597587)) (node (lf 96218744414351) (lf 123158724870216) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108004270018969750) (lf 9150666036628746534988) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2105589)) (node (node (lf 42334217707533) (lf 900825489529700416) (lf 42334217707533) (lf 42334217707533)) (node (lf 1414197357163462682) (lf 900805693018800156) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1843297) (lf 93467883945996) (lf 1843297) (lf 1843297)) (lf 3375389)) (node (node (lf 10182836931262867980292) (lf 7084252365015470014480) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 48933166964745) (lf 1117005965339246636) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742795) (lf 115460130095146) (lf 7315742795) (lf 7315742795)) (lf 3408215)) (node (node (lf 1288047087359016974) (lf 119857237147676) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 113813078204559) (lf 900819986669961270) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 9003002007648207601732) (lf 66528305913909) (lf 66528305913909)) (lf 107212047745040))) (node (node (node (lf 1006706695) (lf 123156241842220) (lf 1006706695) (lf 1006706695)) (node (lf 63225878454323) (lf 119861129461846) (lf 63225878454323) (lf 63225878454323)) (node (lf 136903762043081) (lf 7231790284410349322248) (lf 136903762043081) (lf 136903762043081)) (lf 2056431)) (node (node (lf 918820095354028164) (lf 963882483530252364) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105565599989916) (lf 8855419025868775440412) (lf 105565599989916) (lf 105565599989916)) (node (lf 942187) (lf 8707773006888699510796) (lf 942187) (lf 942187)) (lf 3457325)) (node (node (lf 14429905047) (lf 7379508356586416799760) (lf 14429905047) (lf 14429905047)) (node (lf 1663051) (lf 7600896323561772761134) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 1622086) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3490145)) (node (node (lf 15100813469) (lf 16643981356) (lf 15100813469) (lf 15100813469)) (node (lf 120410953375891) (lf 9150666026733141884986) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896983) (lf 120960372670546) (lf 7986896983) (lf 7986896983)) (lf 1080953530431176720))) (node (node (node (lf 40133315338247) (lf 918833290969448500) (lf 40133315338247) (lf 40133315338247)) (node (lf 3557187605) (lf 981870486713892892) (lf 3557187605) (lf 3557187605)) (node (lf 138003542139083) (lf 7969876220142187741192) (lf 138003542139083) (lf 138003542139083)) (lf 17248952545)) (node (node (lf 9346855575561) (lf 119857706909780) (lf 9346855575561) (lf 9346855575561)) (node (lf 97926681115943860034904130) (lf 864791188308672556) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 111060607123476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193)) (node (node (lf 8043618171440365453450) (lf 8855301925681393827856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8634004080183119200394) (lf 9150666020136072118318) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194287) (lf 129757136912476) (lf 16175194287) (lf 16175194287)) (lf 3195245)) (node (node (lf 15503581351) (lf 123157382692916) (lf 15503581351) (lf 15503581351)) (node (lf 46734814781461) (lf 981890277923520576) (lf 46734814781461) (lf 46734814781461)) (lf 1056889) (lf 13087801408)))) (node (node (node (node (lf 1138821) (lf 864780749122306076) (lf 1138821) (lf 1138821)) (node (lf 1351139264859291660) (lf 113262583201856) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 135804250415315) (lf 8265105225299742343240) (lf 135804250415315) (lf 135804250415315)) (lf 16846315707)) (node (node (lf 13624254603) (lf 918836589504331834) (lf 13624254603) (lf 13624254603)) (node (lf 135252212596902) (lf 7379535384781250838556) (lf 135252212596902) (lf 135252212596902)) (node (lf 12839352759550854397980) (lf 9002677717688710758412) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 3195149)) (node (node (lf 12013707411) (lf 95667175669776) (lf 12013707411) (lf 12013707411)) (node (lf 127008023109831) (lf 981894675969933356) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 134150351650836) (lf 16577781927) (lf 16577781927)) (lf 3260747)) (node (node (lf 121506840682645) (lf 9150666003643397701648) (lf 121506840682645) (lf 121506840682645)) (node (lf 121509793800333) (lf 8265060178308352278580) (lf 121509793800333) (lf 121509793800333)) (node (lf 111830139851395719213236274) (lf 8707773037675025088580) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3219847))) (node (node (node (lf 1409359877) (lf 102265520603180) (lf 1409359877) (lf 1409359877)) (node (lf 1581231) (lf 13690896460) (lf 1581231) (lf 1581231)) (node (lf 48934106603593) (lf 1008926169741606996) (lf 48934106603593) (lf 48934106603593)) (lf 2007277)) (node (node (lf 81000834017453136196747268) (lf 105564055699520) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16845856947) (lf 8043699236229295472668) (lf 16845856947) (lf 16845856947)) (node (lf 1585337444088905760) (lf 107761535320076) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3522845)) (node (node (lf 810733704834072708) (lf 8264843985735028801552) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4899512329) (lf 1080983764853276716) (lf 4899512329) (lf 4899512329)) (node (lf 16846266603) (lf 107764085456946) (lf 16846266603) (lf 16846266603)) (lf 3391835)) (node (node (lf 1269911) (lf 11677319212) (lf 1269911) (lf 1269911)) (node (lf 113813011087502) (lf 9150449853951027707962) (lf 113813011087502) (lf 113813011087502)) (node (lf 13724904574675183108148) (lf 118760544075846) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 864780748316999696))) (node (node (node (lf 4765048839) (lf 136352529055788) (lf 4765048839) (lf 4765048839)) (node (lf 100617462112403) (lf 123159932829786) (lf 100617462112403) (lf 100617462112403)) (node (lf 136354476007638) (lf 8707529810309797806088) (lf 136354476007638) (lf 136354476007638)) (lf 8658034785)) (node (node (lf 5301739535) (lf 1008918479804039244) (lf 5301739535) (lf 5301739535)) (node (lf 2105537) (lf 9150666010240467468316) (lf 2105537) (lf 2105537)) (node (lf 1990885) (lf 129751768203276) (lf 1990885) (lf 1990885)) (lf 3457327)) (node (node (lf 3959660571) (lf 8043591143241168617488) (lf 3959660571) (lf 3959660571)) (node (lf 99740291179273090748661770) (lf 8855301942174068244526) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177957) (lf 129755928952906) (lf 16175177957) (lf 16175177957)) (lf 3195235)) (node (node (lf 1008911880453062800) (lf 109962840309806) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 981902380672499858) (lf 8855337980866691924032) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 134154915053656) (lf 16712130775) (lf 16712130775)) (lf 1335340))) (node (node (node (lf 1188989885118226438) (lf 1080962877555081268) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12148170901) (lf 6641611578635998052380) (lf 12148170901) (lf 12148170901)) (node (lf 1126020867820241098) (lf 111059801817096) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3187075)) (node (node (lf 1224996691971784712) (lf 131954482479188) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 125907840344261) (lf 864793387331960876) (lf 125907840344261) (lf 125907840344261)) (node (lf 827461) (lf 120956211920916) (lf 827461) (lf 827461)) (lf 3522881)) (node (node (lf 51129237069837) (lf 900799095949033488) (lf 51129237069837) (lf 51129237069837)) (node (lf 51132458688581) (lf 7600896326860307644468) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911023) (lf 8707755006783841157158) (lf 16040911023) (lf 16040911023)) (lf 3342701)) (node (node (lf 1368201) (lf 109963377180726) (lf 1368201) (lf 1368201)) (node (lf 51133264076821) (lf 9150548936441364922432) (lf 51133264076821) (lf 51133264076821)) (lf 1153058410315284696) (lf 13826023502)))) (node (node (node (node (lf 1138823) (lf 927831143905607708) (lf 1138823) (lf 1138823)) (node (lf 1360147563759878158) (lf 123158187999296) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 135804250415255) (lf 9150593976835685220424) (lf 135804250415255) (lf 135804250415255)) (lf 16846332141)) (node (node (lf 13624369291) (lf 963872585778118714) (lf 13624369291) (lf 13624369291)) (node (lf 4362526773) (lf 7600923335263932383260) (lf 4362526773) (lf 4362526773)) (node (lf 14832853197) (lf 1146892) (lf 14832853197) (lf 14832853197)) (lf 3375377)) (node (node (lf 12013756563) (lf 109960827043856) (lf 12013756563) (lf 12013756563)) (node (lf 8486430125394151096454) (lf 112155823800364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121098341) (lf 8117540251321749930004) (lf 8121098341) (lf 8121098341)) (lf 3408207)) (node (node (lf 121506572181645) (lf 100066027552796) (lf 121506572181645) (lf 121506572181645)) (node (lf 1062962225558880396) (lf 8855364995867386429492) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662515) (lf 134153572876356) (lf 16443662515) (lf 16443662515)) (lf 3408255))) (node (node (node (lf 4630683653) (lf 109964249595948) (lf 4630683653) (lf 4630683653)) (node (lf 16174669969) (lf 131955086458956) (lf 16174669969) (lf 16174669969)) (node (lf 66526426882121) (lf 9150593986731289870426) (lf 66526426882121) (lf 66526426882121)) (lf 1056891)) (node (node (lf 86321394720901) (lf 918844286085726280) (lf 86321394720901) (lf 86321394720901)) (node (lf 1581243) (lf 8265069172313467502620) (lf 1581243) (lf 1581243)) (node (lf 123709823844512) (lf 8707745985290935238668) (lf 123709823844512) (lf 123709823844512)) (lf 3522847)) (node (node (lf 810733704834072708) (lf 900799095143497744) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 119310502125705) (lf 7379508373079091216430) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943787) (lf 129754318340146) (lf 16040943787) (lf 16040943787)) (lf 3178845)) (node (node (lf 1318945) (lf 13422362668) (lf 1318945) (lf 1318945)) (node (lf 1728595) (lf 9150485882748046737466) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 118760812511306) (lf 16712114405) (lf 16712114405)) (lf 927831143100301328))) (node (node (node (lf 13355786375) (lf 107214061338670) (lf 13355786375) (lf 13355786375)) (node (lf 133602945163411) (lf 136354475212896) (lf 133602945163411) (lf 133602945163411)) (node (lf 1794139) (lf 118756383326216) (lf 1794139) (lf 1794139)) (lf 8657838145)) (node (node (lf 9731956871) (lf 963883583041880142) (lf 9731956871) (lf 9731956871)) (node (lf 614467) (lf 981880382318559276) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 9002956940865608237068) (lf 1990887) (lf 1990887)) (lf 3178809)) (node (node (lf 6107389979) (lf 7379535378184181071888) (lf 6107389979) (lf 6107389979)) (node (lf 113813212455051) (lf 9150485876150976970798) (lf 113813212455051) (lf 113813212455051)) (node (lf 1957999) (lf 1933420) (lf 1957999) (lf 1957999)) (lf 3342691)) (node (node (lf 417827) (lf 131953073193006) (lf 417827) (lf 417827)) (node (lf 51133264076883) (lf 8265060184905422045248) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781975) (lf 8117540285406610391122) (lf 16577781975) (lf 16577781975)) (lf 13087653934))) (node (node (node (lf 9731907717) (lf 918841538581725238) (lf 9731907717) (lf 9731907717)) (node (lf 134152566751380) (lf 8855220867485170778140) (lf 134152566751380) (lf 134152566751380)) (node (lf 1126020317460381850) (lf 120955406614536) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293443)) (node (node (lf 88520417976457) (lf 1008926174237950042) (lf 88520417976457) (lf 88520417976457)) (node (lf 918844288368394372) (lf 918839882200645676) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443613413) (lf 107762072190996) (lf 16443613413) (lf 16443613413)) (lf 3227973)) (node (node (lf 85837127537679366701088780) (lf 918813494458548240) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 51132458688525) (lf 7379562419573154644020) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200723052) (lf 118758665027626) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3482023)) (node (node (lf 58827831894059) (lf 123157516910646) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045637) (lf 8855446067257749012544) (lf 64327672045637) (lf 64327672045637)) (lf 140754200477912) (lf 14631329882)))) (node (node (node (node (lf 1204363) (lf 981874339434151964) (lf 1204363) (lf 1204363)) (node (lf 16040452267) (lf 113263120072776) (lf 16040452267) (lf 16040452267)) (node (lf 135804116066455) (lf 8265123241897275113548) (lf 135804116066455) (lf 135804116066455)) (lf 2056429)) (node (node (lf 15944059559947) (lf 1008908582051905594) (lf 15944059559947) (lf 15944059559947)) (node (lf 1405189058732671028) (lf 8855301932278463594524) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 123709890863261) (lf 129751768203276) (lf 123709890863261) (lf 123709890863261)) (lf 3522833)) (node (node (lf 1220629) (lf 123154966773776) (lf 1220629) (lf 1220629)) (node (lf 48933166964805) (lf 1117004865827602476) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621361843396968520) (lf 97867943788586) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3539279)) (node (node (lf 270363) (lf 112160655638556) (lf 270363) (lf 270363)) (node (lf 1695823) (lf 8265123228703135580212) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 8117540277710028996676) (lf 16846315699) (lf 16846315699)) (lf 10939924496))) (node (node (node (lf 10000375941) (lf 10939433004) (lf 10000375941) (lf 10000375941)) (node (lf 16174817425) (lf 14362001492) (lf 16174817425) (lf 16174817425)) (node (lf 66526963769417) (lf 76974940848136) (lf 66526963769417) (lf 66526963769417)) (lf 2105595)) (node (node (lf 702640716170477700) (lf 1080973874818842696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953493661) (lf 1116978477548601372) (lf 12953493661) (lf 12953493661)) (node (lf 843877) (lf 111060070252556) (lf 843877) (lf 843877)) (lf 3162411)) (node (node (lf 12282159251) (lf 6641611572038928285712) (lf 12282159251) (lf 12282159251)) (node (lf 110514207752328) (lf 8264952088618760306734) (lf 110514207752328) (lf 110514207752328)) (node (lf 9224444023324234301610) (lf 118760409858116) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375457)) (node (node (lf 4362346513) (lf 14362001452) (lf 4362346513) (lf 4362346513)) (node (lf 63228026183699) (lf 1116994970223018042) (lf 63228026183699) (lf 63228026183699)) (node (lf 1117027414004498612) (lf 8117513259410799607882) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 981874338628845584))) (node (node (node (lf 13355901063) (lf 1080971124630487086) (lf 13355901063) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 900805692213264412) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12765696388745191374874) (lf 7969759126551875895304) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 2105537)) (node (node (lf 13892706439) (lf 1008919579315667022) (lf 13892706439) (lf 13892706439)) (node (lf 1663171) (lf 900818886352863276) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 8707854071681992327180) (lf 1925315) (lf 1925315)) (lf 3473723)) (node (node (lf 12550627475) (lf 7527136352371890192400) (lf 12550627475) (lf 12550627475)) (node (lf 129207314800843) (lf 8043708253324154880046) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 134154512400466) (lf 7449731119) (lf 7449731119)) (lf 3260777)) (node (node (lf 1368103) (lf 109963242962996) (lf 1368103) (lf 1368103)) (node (lf 51132995625029) (lf 8043708263219759530048) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 9003002018643323879512) (lf 2039929) (lf 2039929)) (lf 13087719478))) (node (node (node (lf 1138699) (lf 963870386754863158) (lf 1138699) (lf 1138699)) (node (lf 30239992635415) (lf 7379508363183486566428) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 81373255860236) (lf 53332555816989) (lf 53332555816989)) (lf 3482023)) (node (node (lf 720655664502898824) (lf 1080987066810892384) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1630279) (lf 981890277923356716) (lf 1630279) (lf 1630279)) (node (lf 909415) (lf 9002893894868871446548) (lf 909415) (lf 909415)) (lf 3162439)) (node (node (lf 10478164982626875768844) (lf 8265069165716397735952) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 59928551661581) (lf 8043645206227906461748) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 134152364916786) (lf 1990771) (lf 1990771)) (lf 3178869)) (node (node (lf 837765199679471754) (lf 109963645616186) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1761367) (lf 8265060189303468556360) (lf 1761367) (lf 1761367)) (lf 8255332411) (lf 16107724912))))) (node (node (node (node (node (lf 155659) (lf 810737553593761820) (lf 155659) (lf 155659)) (node (lf 59926403964941) (lf 136351925076026) (lf 59926403964941) (lf 59926403964941)) (node (lf 12618104419557713788950) (lf 1008916274136907848) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2056411)) (node (node (lf 9597722763) (lf 1116992774085738550) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418967) (lf 8855247889082935050268) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555767837) (lf 7969660049559096819724) (lf 53332555767837) (lf 53332555767837)) (lf 3293449)) (node (node (lf 5570453523) (lf 1117024662070427760) (lf 5570453523) (lf 5570453523)) (node (lf 113812943986823) (lf 927851479636181036) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911047) (lf 118757188632596) (lf 16040911047) (lf 16040911047)) (lf 3162443)) (node (node (lf 14832345243) (lf 8855419019271705673744) (lf 14832345243) (lf 14832345243)) (node (lf 121509793849485) (lf 8855337974269622157364) (lf 121509793849485) (lf 121509793849485)) (node (lf 8255332435) (lf 7748542345840383574084) (lf 8255332435) (lf 8255332435)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 1080971123422527516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971431) (lf 131954818023496) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108003719927611542) (lf 8265123242996786741326) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2105581)) (node (node (lf 42334217805837) (lf 918839888039215168) (lf 42334217805837) (lf 42334217805837)) (node (lf 1414197357163397146) (lf 8855337961075482624028) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1585337444088905816) (lf 9002812825677532119052) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3391773)) (node (node (lf 10182981046450943836164) (lf 7379400270195359711248) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4899528713) (lf 119852807913516) (lf 4899528713) (lf 4899528713)) (node (lf 7315742763) (lf 118758665027626) (lf 7315742763) (lf 7315742763)) (lf 3424599)) (node (node (lf 1319067) (lf 123155772080156) (lf 1319067) (lf 1319067)) (node (lf 131405532717199) (lf 8265060179407863906358) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724918087124272316500) (lf 111063962566726) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 810737552788455440))) (node (node (node (lf 1543577607) (lf 123158389325868) (lf 1543577607) (lf 1543577607)) (node (lf 63225878437907) (lf 123159664394326) (lf 63225878437907) (lf 63225878437907)) (node (lf 136904298930377) (lf 7305577260705321746440) (lf 136904298930377) (lf 136904298930377)) (lf 2023663)) (node (node (lf 918820095555379332) (lf 981896879892283468) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1581121) (lf 9150566931048665137180) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 115458116829196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522861)) (node (node (lf 963870385950048390) (lf 7527082309176361648144) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 50033081294923) (lf 8043618181331607306286) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429720636300764741676) (lf 129755660517446) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3514795)) (node (node (lf 12953329809) (lf 98967723868206) (lf 12953329809) (lf 12953329809)) (node (lf 133605092909203) (lf 7527172407557188288576) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 129756465823826) (lf 7986667575) (lf 7986667575)) (lf 1080971122617221136))) (node (node (node (lf 1188959098322862084) (lf 981883685752750132) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7852171315) (lf 1008892084880769052) (lf 7852171315) (lf 7852171315)) (node (lf 138003407855819) (lf 108860778528776) (lf 138003407855819) (lf 138003407855819)) (lf 17248952513)) (node (node (lf 18143082815497) (lf 119859854393428) (lf 18143082815497) (lf 18143082815497)) (node (lf 97926681079912863791333380) (lf 100061195714604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1212436) (lf 1876069) (lf 1876069)) (lf 3440961)) (node (node (lf 1286173) (lf 9150449830861283524624) (lf 1286173) (lf 1286173)) (node (lf 8634058123378647646346) (lf 7084369478396991160372) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 134155183489116) (lf 16040943823) (lf 16040943823)) (lf 3244397)) (node (node (lf 12282290311) (lf 131953475846196) (lf 12282290311) (lf 12282290311)) (node (lf 64327135158293) (lf 1008911876090396736) (lf 64327135158293) (lf 64327135158293)) (lf 991321) (lf 13423370312)))) (node (node (node (node (lf 1204357) (lf 900809546141335580) (lf 1204357) (lf 1204357)) (node (lf 164933992292364) (lf 12885590080) (lf 164933992292364) (lf 164933992292364)) (node (lf 119311441748119) (lf 9150548940839411433544) (lf 119311441748119) (lf 119311441748119)) (lf 16846250203)) (node (node (lf 11476787339) (lf 927843788759089210) (lf 11476787339) (lf 11476787339)) (node (lf 135252212596886) (lf 8264979100320919928860) (lf 135252212596886) (lf 135252212596886)) (node (lf 123709890977997) (lf 97865930522636) (lf 123709890977997) (lf 123709890977997)) (lf 3244301)) (node (node (lf 14161191059) (lf 98965710602256) (lf 14161191059) (lf 14161191059)) (node (lf 118211393151111) (lf 1008916274136809516) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 7969939277134040809492) (lf 15503777959) (lf 15503777959)) (lf 3293515)) (node (node (lf 10805813389) (lf 10469343260) (lf 10805813389) (lf 10805813389)) (node (lf 130305886822541) (lf 8855355988668131672116) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 118760409858116) (lf 16577896691) (lf 16577896691)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 107214866432044) (lf 4630585349) (lf 4630585349)) (node (lf 1433745) (lf 117661435084876) (lf 1433745) (lf 1433745)) (node (lf 66526426882133) (lf 1117012562409111636) (lf 66526426882133) (lf 66526426882133)) (lf 2007261)) (node (node (lf 86321394720907) (lf 981890282822516800) (lf 86321394720907) (lf 86321394720907)) (node (lf 12550758555) (lf 8265060165114212745244) (lf 12550758555) (lf 12550758555)) (node (lf 1585337444088872992) (lf 7748515293456293724172) (lf 1585337444088872992) (lf 1585337444088872992)) (lf 3359007)) (node (node (lf 85771907383428) (lf 8855139796094808195088) (lf 85771907383428) (lf 85771907383428)) (node (lf 5973286921) (lf 1117012562409111596) (lf 5973286921) (lf 5973286921)) (node (lf 15906726091) (lf 1458226) (lf 15906726091) (lf 15906726091)) (lf 3473755)) (node (node (lf 1269903) (lf 12080021548) (lf 1269903) (lf 1269903)) (node (lf 130855776895118) (lf 7527172404258653405242) (lf 130855776895118) (lf 130855776895118)) (node (lf 13724918087123332661300) (lf 134153707094086) (lf 13724918087123332661300) (lf 13724918087123332661300)) (lf 900809545336029200))) (node (node (node (lf 9597689991) (lf 878301994572759086) (lf 9597689991) (lf 9597689991)) (node (lf 133602945179827) (lf 131956025983066) (lf 133602945179827) (lf 133602945179827)) (node (lf 136354006221000) (lf 93467615510536) (lf 136354006221000) (lf 136354006221000)) (lf 8658034753)) (node (node (lf 3154239495) (lf 1080976073842098252) (lf 3154239495) (lf 3154239495)) (node (lf 1597507) (lf 837765192095219756) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 134149814779916) (lf 1876163) (lf 1876163)) (lf 3506479)) (node (node (lf 6107144219) (lf 8264952072126085890064) (lf 6107144219) (lf 6107144219)) (node (lf 99740291233316286277107722) (lf 9150449847353957941294) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175177933) (lf 1720402) (lf 16175177933) (lf 16175177933)) (lf 3228003)) (node (node (lf 1335331) (lf 112161863598126) (lf 1335331) (lf 1335331)) (node (lf 1089988771729391762) (lf 9150485886046581620800) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130743) (lf 129757136912476) (lf 16712130743) (lf 16712130743)) (lf 548908))) (node (node (node (lf 1188989885118226436) (lf 837769597188259894) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 16443154611) (lf 7084333436405832597532) (lf 16443154611) (lf 16443154611)) (node (lf 990912328639266970) (lf 8707773004689676255240) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195139)) (node (node (lf 1224996691971768328) (lf 981902379597906006) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 112713432342661) (lf 918836583665713196) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 129752305074196) (lf 7852630117) (lf 7852630117)) (lf 3547567)) (node (node (lf 51129505521685) (lf 8043681215233716191248) (lf 51129505521685) (lf 51129505521685)) (node (lf 59928551710789) (lf 8043618184630142189620) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040714415) (lf 134151559610406) (lf 16040714415) (lf 16040714415)) (lf 3285391)) (node (node (lf 1360008) (lf 112162400469046) (lf 1360008) (lf 1360008)) (node (lf 64327403610181) (lf 8265123235300205346880) (lf 64327403610181) (lf 64327403610181)) (lf 140754200477940) (lf 1597524)))) (node (node (node (node (lf 1204359) (lf 927848736091652124) (lf 1204359) (lf 1204359)) (node (lf 1360147563759845390) (lf 131954281152576) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 135804116164807) (lf 9150666034429723279432) (lf 135804116164807) (lf 135804116164807)) (lf 16846332125)) (node (node (lf 13624500363) (lf 963877535123947578) (lf 13624500363) (lf 13624500363)) (node (lf 8120623157) (lf 864776895999770652) (lf 8120623157) (lf 8120623157)) (node (lf 121510733389981) (lf 115458116829196) (lf 121510733389981) (lf 121510733389981)) (lf 3408145)) (node (node (lf 14161240211) (lf 112159850332176) (lf 14161240211) (lf 14161240211)) (node (lf 8486466154191170060422) (lf 963882476215304236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121098313) (lf 9002983966861419020308) (lf 8121098313) (lf 8121098313)) (lf 3440975)) (node (node (lf 14832345237) (lf 102265050841116) (lf 14832345237) (lf 14832345237)) (node (lf 1062970472097464460) (lf 981883680853753908) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880275) (lf 7969939303522319876164) (lf 16577880275) (lf 16577880275)) (lf 3506559))) (node (node (node (lf 9463472261) (lf 112161125400620) (lf 9463472261) (lf 9463472261)) (node (lf 1581201) (lf 136353133035596) (lf 1581201) (lf 1581201)) (node (lf 53332287332425) (lf 9150666047623862812768) (lf 53332287332425) (lf 53332287332425)) (lf 1056879)) (node (node (lf 112709673787525) (lf 927851485340483656) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550840477) (lf 981870486714220572) (lf 12550840477) (lf 12550840477)) (node (lf 1153045214430691488) (lf 9002893890470824935436) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3162407)) (node (node (lf 98966516703364) (lf 918813493921415184) (lf 98966516703364) (lf 98966516703364)) (node (lf 119310502109321) (lf 7527082325669036064814) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846250187) (lf 111063828348996) (lf 16846250187) (lf 16846250187)) (lf 3244381)) (node (node (lf 2214830097) (lf 13690830892) (lf 2214830097) (lf 2214830097)) (node (lf 50033618231379) (lf 8265060181606887161914) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114357) (lf 120959835799626) (lf 16712114357) (lf 16712114357)) (lf 89619862028304))) (node (node (node (lf 11208351879) (lf 963877534318641198) (lf 11208351879) (lf 11208351879)) (node (lf 133603213598867) (lf 136355548954736) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 129751499767816) (lf 51133398278219) (lf 51133398278219)) (lf 2105593)) (node (node (lf 13892722831) (lf 981897979403911246) (lf 13892722831) (lf 13892722831)) (node (lf 680003) (lf 819754091852234796) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 8117540246923703418892) (lf 1892547) (lf 1892547)) (lf 3326265)) (node (node (lf 10537361555) (lf 837748701165731856) (lf 10537361555) (lf 10537361555)) (node (lf 129207314784459) (lf 8043699246124900122670) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211047) (lf 1998964) (lf 7584211047) (lf 7584211047)) (lf 3178857)) (node (node (lf 1368227) (lf 136351119769646) (lf 1368227) (lf 1368227)) (node (lf 48933972369477) (lf 8855355995265201438784) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781943) (lf 9002984000946279481426) (lf 16577781943) (lf 16577781943)) (lf 12080930868))) (node (node (node (lf 13490004101) (lf 927848737836482614) (lf 13490004101) (lf 13490004101)) (node (lf 1499191) (lf 9150368772665060474908) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 129751499767816) (lf 1810525) (lf 1810525)) (lf 3318163)) (node (node (lf 9731940489) (lf 1008926176385433690) (lf 9731940489) (lf 9731940489)) (node (lf 8412634141899923931268) (lf 927847081589604396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 7748515297854340235284) (lf 15906676933) (lf 15906676933)) (lf 3260741)) (node (node (lf 10478164982626875818004) (lf 8265060158517142978576) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 59928551710733) (lf 7527136372163099492404) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194349) (lf 129753781469226) (lf 16175194349) (lf 16175194349)) (lf 3506545)) (node (node (lf 90068884532266470469812234) (lf 131953610063926) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132995510293) (lf 9150593972437638709312) (lf 51132995510293) (lf 51132995510293)) (lf 140754200461528) (lf 15033720928)))) (node (node (node (node (lf 1335435) (lf 981891931620196380) (lf 1335435) (lf 1335435)) (node (lf 11745419407) (lf 13422461000) (lf 11745419407) (lf 11745419407)) (node (lf 1108004270019068102) (lf 9150566957436944203852) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2056413)) (node (node (lf 15944059559941) (lf 1080966176089964602) (lf 15944059559941) (lf 15944059559941)) (node (lf 171531867439156) (lf 9150449837458353291292) (lf 171531867439156) (lf 171531867439156)) (node (lf 15101304989) (lf 134149814779916) (lf 15101304989) (lf 15101304989)) (lf 3195157)) (node (node (lf 29139004465171) (lf 131951059927056) (lf 29139004465171) (lf 29139004465171)) (node (lf 4899528773) (lf 113255335444524) (lf 4899528773) (lf 4899528773)) (node (lf 1621361844068073544) (lf 107763548586026) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3162451)) (node (node (lf 270359) (lf 113260167282716) (lf 270359) (lf 270359)) (node (lf 1504262753983479822) (lf 8855446060660679245876) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16309182643) (lf 8707836088069808390212) (lf 16309182643) (lf 16309182643)) (lf 13087408144))) (node (node (node (lf 13221601413) (lf 13086916652) (lf 13221601413) (lf 13221601413)) (node (lf 131954281660560) (lf 15033172052) (lf 131954281660560) (lf 131954281660560)) (node (lf 12691900407449987481672) (lf 7969624018563054534664) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 2105591)) (node (node (lf 7526974222789667537028) (lf 927853684363739212) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1581237) (lf 8265105201110486532124) (lf 1581237) (lf 1581237)) (node (lf 942181) (lf 7748542315054057996300) (lf 942181) (lf 942181)) (lf 3309867)) (node (node (lf 14429642899) (lf 7379481334988652527632) (lf 14429642899) (lf 14429642899)) (node (lf 972888033719779464) (lf 8855247898978539700270) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941613) (lf 120959433146436) (lf 1941613) (lf 1941613)) (lf 3408225)) (node (node (lf 6509830161) (lf 14630469676) (lf 6509830161) (lf 6509830161)) (node (lf 102157552558725185994768402) (lf 9150566947541339553850) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 8117540281008563880010) (lf 2023543) (lf 2023543)) (lf 981891930814890000))) (node (node (node (lf 13356032135) (lf 819754099167117364) (lf 13356032135) (lf 13356032135)) (node (lf 8929061900174174208146) (lf 918820090991181852) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12765696388745191309338) (lf 8707628889501600137224) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 17249018097)) (node (node (lf 13892968591) (lf 1080977171206242382) (lf 13892968591) (lf 13892968591)) (node (lf 1728707) (lf 918833285130780716) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 93468420816916) (lf 1925283) (lf 1925283)) (lf 3506491)) (node (node (lf 14698111123) (lf 7600923328666862616592) (lf 14698111123) (lf 14698111123)) (node (lf 120410416439435) (lf 1008901980485746734) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 120960775323736) (lf 16175194347) (lf 16175194347)) (lf 3309929)) (node (node (lf 10847144912192639614982) (lf 112162266251316) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 64327672045651) (lf 8265069192104676802624) (lf 64327672045651) (lf 64327672045651)) (lf 991351) (lf 12483584058))) (node (node (node (lf 2885787659) (lf 981891933365026870) (lf 2885787659) (lf 2885787659)) (node (lf 65424633258023) (lf 7600869292068403839004) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294605) (lf 7231790286609372577804) (lf 51133398294605) (lf 51133398294605)) (lf 3383707)) (node (node (lf 1204243) (lf 1080987068958376032) (lf 1204243) (lf 1204243)) (node (lf 47834058006599) (lf 1008911876090232876) (lf 47834058006599) (lf 47834058006599)) (node (lf 843847) (lf 7969885233938512265236) (lf 843847) (lf 843847)) (lf 3211591)) (node (node (lf 10537361557) (lf 1008885487811330064) (lf 10537361557) (lf 10537361557)) (node (lf 59929625468941) (lf 8265006135112823734324) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679251) (lf 7453376426261984362564) (lf 7852679251) (lf 7852679251)) (lf 3195253)) (node (node (lf 1053944579064422562) (lf 112162668904506) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 48934106587207) (lf 8855355999663247949896) (lf 48934106587207) (lf 48934106587207)) (lf 8255266875) (lf 16644333688))))))
set_option maxRecDepth 524288 in
private def p26477 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b0a3a7c7930e9d1cae3c9872a8e271e4c38946d98f261b623b7c76f0f011ce63b787388e531dbc39447378f0e1cda385c7870e151a3e3c3868e8d6b1e2c35a466b8f1619aa38fc78b0e3d18ee3cc863a8ea71e5431d47518f2e18ea3a7c7910c7516363bd858c898f1d44263474d8e9e131a3a5c74d098d1ad63a584c68d671d4c26341a58d660692358c6b1034919e635a81a4801319e400446758cea0022337c66f001119ae33580089d8f0e6c1b34ec580821bf21a7c2d5069d0f0616b83c09bc30fc46f04eb983b23ae2702c2d91c093ab60e08eac85f30b6417c4e1f85b2387a745c1d91d153b0e0df8e689cf314a473c4e5585ba39521e9c59f07a538fe16e8e3e9c8f0b74723468385a61a0a710c03f1c4138de16c8e369c370b6470d4df1893237c20fec1d903f908060ec820083ff07640ff4ddf85ba377a17bc2d905ed0bce16c82f286d30b741b4436385ba0d8a1b0c2dd06c10f2e16f83ca83d7075c0f5420383b2080a6f4c08f1bd109660ed825884bb076c12e43cd85be0f3218bc2db062d09860ed826084b7076c12d425f83b6097a102c1d904090c6616d8318862b0b6c18a431185b60c42189c2db06250d9616e836486cf0b741b343d185be0f42758c2db1d613a160ec8e849c6b076c71a4ec1808237ea75fc19702613af601a82e89d77015c0d94eb98436023c1004eb78d421e0a286c50d0bdd381627b8e049d6b15242a684e49d67058409b4eb180be143c18c4eaf83b61824301826085d30b441744ead8caa12aa755ceab07b20fcc1f78cf69d573aac1f383e319f13aae68783fb1b2d0f3e16f83ce9d53121c7464ea7837205340bb4ea587ce36620cfc64d1d460edc395872d0f261e3c39e87251ce2067c20346ad83761d240bb86ef0d593a360e08e8c9d4705543008ea1876e11720bac0a11c8605d2706ce0d1a76338c1f08d3e85f300ec17c4e9f887210bc5234e9d8ac2157c2724e9b8376121c2554e99843207fa74bccfd1b420f6c6cd4e959a3236941f28dda9d2718fc32186329d230b4401a81291cea0ba21e7c59f079d3a3e2ea830908490f3e08c83ce9d1b19542558e3b05913a2e16e853b09c9387e01f8e1e85f70e0417d4e898a1a1424324424983aa0922743c2df021e0f3a706ce0d19d20f746764e0d87ee0f946ad475585be0f3a364c06b0d0f1d7c33dc73b0d0d161670686c88a07032c10b427f8a06161413f84c703be19ec3aa4e858a76025c1014e8389da1472740c56d0ad2139273fc1d300fe07da6f5c6650975360e4b48aa101422c1266ec32d064e360a662c98b01422b2a661c9ab124202844e24cb5998632d4659836f19b932d66618cc506da32d2662c373198733146618379195527666f589e913b20a644ed4e7d8c8618f42fa4e7b8b2216541594da386ea0dc46d14e7983a602140fb4e7789e20baa37cc73b0df11a8639d86a09ceb1bec351c6e10d4539ce09181769ce310e42554e6f81ae0eba736c669097139ae2ad80cb042939a632884ac9ccf392432b86489cc719a47314e658456024406f83648da71e2c3694e63839612ea730c0d701f9397e2d884e487a704641e94e5d8bee1bca72dc42b1459396601782e69caf0b6c02c80df063109560138df304aa0a3a72ac08d06c5394e0a1802702ae06ca728c6e31c9f1e4c3644e4d895a05d4725c73f0d4f1e3c3534e498c0a180c27240c78a6615c2061c0c3001a031a723c08d06c939167228d931c823612722ce4506e20dbc6664e459b720df465e4e43834603aa720c37706de32b2707c0df1c1d38fe04683669c7b38f46c9837b199938f61bc837f1959373e6658dcf06fa364271dc6eb0e8b1d1c3a24e398c0205541524e3780820bda71ac59f02320972717c58f09ca172c2de478d898e38bc2a346838a0a013418045f78f1a1a0a096c03d032604b22f9c5f70c7e17ca719c6590c6538c61bf85469c5f1d8c3c5874a8b5b0fe42d64e2d8a4a1512715c03701ee0302714c527040e1512713c2af0365389637a87678f0e1d9a07ac18f01ea02f2339c6730f0216b2711c5d9028a0a3a710c4e1099a387e1c682fa9c3b17640a284228d5f06ec0d284ab0d5e1e4c39e4e1b807e0bda09bc60708e104c609b800f0261386604580bc8cef0b7433b4e179c2204b270ac52506e6151a33bc53b012e0d92338c4eb0d061a1c33886770efe1d7c2d584c30a39384e04582190401384608581090365383e2b783ae9bcb15bc1d942f585b20bd235dc1db04e2379233dc67b0d751c0e39d87029c1b1e4c3b847078f161c1a37ec2d905f519b633686fc9c1700ac0168c829c130e3c6aa4dfb85b237ea35ec78b0d79381e37f87089bff149c6ff46d78cf61b5a391c6730e4538161c582fa9c0714743acc6710eb11bfe33886fe9c030b6417c4dff8ec6151a6fec7070f161d8a6fdc4f905f537e608681348e1f19dc38746b78f161ada6fbc5010a3937d63a186998eea1a620a1c13f0286009a6f9c141027a009a6f8c6071bdf056c238467f819603b233ec55b0ca2032c0df84ad0e7a1d0c33f867d0e561a643b9845f01d60ddc2ba4ded80e201d40134deb9bd637b414b89ea9bdb28646f5c29b052a27e26f4c1d7044a07f26f3c4390856292a6f2c10d0b2a0972634c31f065a0ca46344de380ae016c0d94ddf807e377a6f0c3d707d234426efc38505f5) (q (ReplayFast.packedGroup 6 0x14a41a750158bc20fcc2d5501389f2387a808c38f0df9403e08c859f04c1403601d82f6a01700fc37e5009871e0bda094c6a102513ade0948eb70b55401e2ca825aa00b1a4c056500380fe02b2800c08b03f93ffe19384ff00960c027fec4f905f13fee18f84ff1d053fe608781329fef13e47fac33705f13fce2c085aa9fe3156c2ba4fef8ca63b660de8ed89fdb0f1c2134feb876e0d1c23f8dbc9e8716747a14fe9814606dc0bc4fe78cca3baa7a2c0d11e893e6e0df80cd1f3612ba7f2c3291d053f8e0b1861308e13f8606980d5004d3da632d8f689cdb072c7364fdf88f63f761a38db69fb7071425b4fd9839212ea7b0c1bf1ec13f5e0df84ae9fab1b6c3a94fd38226009a7e8cdf3004e09341474fcf8ab215d27e6c1bb029e11f4769ced309553f2652a8a25086a291a7e2cfc5148610dc5144fc79f8e3f227e5c145084d3f26510843314513f1e21e84311495362e65a87471b160df46e04113822e044c0d94fc5887a10e450f4fc39376121c4c74fc1892612e27dfc15b06ae11ca7dec1e104553dee10085671ef53b5e0e086e31dad3eee2b780df07613ba606d8ee89f7307cc7804fb7831638427dac04102653ec61538fb105913ece0e081f30c02055476b82a71f631b6c3724faf81163eb27c2cf8505cd3eb629882008d8b156c0f9820d0d821b1472786e9042a068476e4fab9ca208527d4c1c11dad3cb624a8f2c9f4f07cc10686c10d8a393c37482150c6e0b227d2c5950b793e8e0a784811ce53e3e3008f8e9ea71d3c7a94efd836e1a6c3558efc9beb37d40754f5f8ca206fc7af46b18d6203aa7d0c03701793e7e7cf815f04b13e7e71a825b0b3a11c27cec03900f53e6e1cf8f998e321d0a7cbc14508493e3e0f98e6b1f1e0a9a1acc35902c211ca7aac5590d2a1c4c7aa47178142368a204c4090e2d3e560af81b29f2711cc0d783ae9f231aac36f4f8f8db61b2a6e7c0490a02373a7c6c03d01793e2e0d784729f131d643a5470f87420e7c27f870f069d3e1e0a882a4829707dc02486750d7d047e08f814a9f0b14747c1c7590de53e0601f8e049eff00e470980269efb00ec17a4f7b8a760eba7bcc50b062d3bb63038eec9eef0c1c1d64f758a6208bc1004f73807204ca7b8ce4f04253dbe26584db0b793db630282029ed7342c6e983fb07ce364c6e3803f1c420bd422083ca9ed3126c25c4f679bea3ce27b2c72d0e7d3cde0e2849d1e6d3d8e16481790d561baa7b0c0cd01d53d7e2ac80cd1b453d762cc85da82af055c0ac8dec9eb716142ba4f5982ae05640134f578a8215d27aac32307411ac634c86b08e2b1cb438a4f538ee215d27a8c3991e9f13e42de4f3f8ab6032c38e87130d3a1b443b88f3e9e9b156c065873d0e86393c34c87731e7f39ac79f80ea8cfb0554300867c8edb151c349c6930ed93d2e389839e9e9317443244f47868e3d162ae839e9e8716643244f418aba085279fc2070ae93cf63758745095d1c3e38786b29e77032c2ad8da29e73032c0754f378cca12e279ac53103fd3cce27c8e009e6306f40528ed89e5f07cc15344098e4e102277bc65b1ded3cb63038f2b82b63bb2794c1c11da139de73b85749e4f191c2bd4f258ab63c12791c7590ec93c861a2839e9e3f028478b4f1d807e0bd2782c6531e093c6e32d849b1dd53c666fa84ae9e2f032c0f980eb1cd63c5672786949e2718041a3845e9e2337cc1484f0f81a20e82786c61308e9052e0a581769dab06ec0508ec31daa1d0c0d1869901d53b3e2ac8ece9e17033419383a09e13032c76c4f07807a02fa76cc2c91db203aa12bc60d02ba095c1594f059dbe1de42ba4f038e561a92780c1550c020a9a77fc25105153bf672181789df713dc1794ef99db20b2277bc1c5093e12e277ac1c5093a12e2779c15b08e53bc628783169ddf06bc07e4eed86a211ca775c1c909713b560dd8ed49dd30d5404c4ee786a2383a772c3511dc7058c30984729dc30c0c1d64edf83723b7632982c89db707cc10a4ed98d361baa76bc65505913b567618ed39c9605e2768c655059238ec2564ecf819a0e7a766c14d02f13b2e04680c49d9305e472584ac9d33181c2394e978ab20bfc1d047798dda1de2107c0a70a82083a73bce65095d369e1a382ff1b4d39c62568e658e8a1dda72fc7130d2939662ae82168d531a643544e4d86e234e271ecec31bea03b2718c74f0e79384e02780510365373e33a86b29b4703ac2ba869d0ef11e662b183b08f2f158c2bd4795819a03b23c9c1190b3e097a105c6c304151e460058017026905d60db81748f1f13d472f467d88f619f20cfc5c1033d09fe0e8827e8f1706ec726478985ba39923c3ceab1d2d1e063268e708b5b13bc2d6477b89de38c23bace3d1b9d1d1e1bb8da28e77075c74c42fb85ba0bea168c2d11ced1cc61688e5881eb00dc07a46ef83b2384a0fbc1d303ed19fe0de867e86030b4c18041df83a2077a1a6c2d506990b9e16882e685cb0b4417242eb85a20baa1dfc2d7077d19e637786788ddb1bbc37646d18dde1b42363c6ef0d8d1a76377869c834b1d1c0d246ab8e8e1aaa38dc7470e351b863a387308d371d1c34d40098dc20022349c6e10d251a2637086888ceb1cec33a46918e761a423b9c7750ee51c663ba87188d9b1dd436646c58eea1b12393c7890e4d1cb63c7872c8db71e3c36d46c38f1e) (ReplayFast.packedGroup 6 0xa6c4d7516789323bca8b2c2a903fd458e32684ae94bb028c52e51619c9612a28afc1cb1ed1457609d8406a2b718c473646ad8d5a12b2860cd5719ce09a469750ab9c964302034c04b1ffe42ac03451598bc6333a8abc6410c8e17ba204c2b5057e097a1d0c409074145560e190dca2a704fc1e8515185c6122c659514f99f20c7c67f50e9803a056487450e3a1c634e28a6c0a709123b32337c5f70cdd3b360dd8ecca29711cc236815f0ea930962448c24a29319442574bef88fe2fba8a3c651094d4516248847299bb3ac419e4c6599ba31928a1cc53065a34e2343c04b0d0e411a8a0ce11028d44fe1818570a27b04540d9513b81ae022404690dd22520eb289cc145052144de22185f4a26b005c03d5133835212ea893c115224d44c608983d082fb0aa413a417b82f606740be4435886a10ec51e512f871a0bd2381c0890e0544b601d807aa25712543194d4d82c60aca69bcd371a9a35041b68d649cbb39740374c6994a610e45204c6598d23192894c05d08260c5a893c2ab04bd44962a080a71915448e3228641093618ca848c00b212144666ab82671a5d2bae88c8aeb052a2c0a381c18301791ae635c87030d05448604481830189442e006910a93630a644d8511f8c82191c2dc85eea23b00b4628511b855e080a88cc29705362b9288bc43d136944560cc80c28d0f1a1c0344e318c0238c2889c01d0179352e0f082909a6f352c69f83731a6d352e1b783791a9544460178069221f39743984e47870e391a886c2270ae1442e00a807aa213044412e510780aa0c5283fd07f05cd441611381fe9fcb13b47f251038a663b1a12ac4e104a943ee2e890faa18711e4861510189de169a81ec55b20793c260de8f08833f10cc0cf50e1865a438286cc1bb21b1379e74f8de69beb06fc6fa50c588fa431287fc0f71f4141761f0905ca11b00cc8464f4781a23d1a789c1551e2543ae0de8f389da306fc7684fed828243aa7e0c5d11fd93efe0e28fc0892f125c7df4eed892a3bb2795c4971e5543f601f83851d9543ee27184e10286009c18584249f2f17647cb50f9838a12d2879c60b21e543de02e8312a1eb06b40d4819aa1e7056c1e1849708e143c62998368a1df141c18a50ed80b206ca875c1e7052143a6099819aa1cf070c06a81b298c3318419390e118c5318687290e118c143961968d80a1c70c7c6a250e1863e319a86fcf4304bd437606b81b2a1b7075c16d850f1c91436623e84aa8fe31fc43f984e4a1af06e40de8908a1ab2664507812313b5434e1db84811a21379e6f38a549e17156406686eb0d361c6c78580eca1a3159c2724df5819637d47614f63837619547b150cf819a15641d04669839619a425b50cd8116080a865c6410c8a18ca864c6570bd9431e0e180b91cc143160a790c0a18710ac7518f65095143060dd8178a17f06e476650bd85322952815c3cd099a40aa85dc581049142e627c900aa0bb041482e50b784e642b27e6c64d1f9942d60169034a167064c7c650b18636380234fc5f70d3d1bd637a87670a8542be04582008ddf14c437750ad832604c2855c6890e09402627b803f201142a601f8e009f073e0c172502f83a613a481750a7803a00340974f839f063a0a7f2c3291fca3e0c17350a58b861d3a55ecabd01422602851c5010a3530ce2988202877b19ac1de86b4985f30bc619847d15792ac6558847d1845428678c80ec9c07380c3bf509f88ae30ba732ce650ae942762ca810d04e2097a808c03f09ee404284dc38b213313dc7625097801e0f323bdc2070ef5425604b853b06d1424e2ca825ea123005405e508f85520b12846c37b05d5422e0868132a1130a3c148824f210f07a42724f4181a23d0273ace75024d3eae068855d1f5519ce33986f687a70b7c1e950858a5e0d82841c0550625127e24f8fdaa0a313c48284ef180be3bc2840c65f0be941fe7c1851aa0fb044c3aa4eef834e3bba83dc6611dd541e601d8c52a0ef181c23650758a62154a839c52f06c941c629d83668053010427c802919ce41be1f38d56a0d702041bb80aaa097114c2e6844a9cff086410040298052339a3c1c2bb04bd04a6040852520d500a60148d5704d604a2273c527040e39fa094c10509ce04a43c144e789ce15fc825506d89fe0c9c28e506b86ee0d327e5c5d91f9541a600a8364a0cf0c4418c80550685419632a84aca0c706e43278f62a0c306e47b147698ede1da282fc10f025d417622b83c0a0b7003c00e80c0a0b3149c2a25057806e01ec82ac0150181407601b901ca0a7003c00e80bea0a30bac7128544a09f003c00e80c4a09b012403349c985322722825c5e30b55407e1c4901e8ef7149c3bd5049864e40d2823c4ff0a3502b605686931c291afe35f8691200541162c98754a0873974174502183fe40840fe50418b6e17ba083c1070cd540fe26484d30aa540f67f885850a0540ee2978e46a07311841e550378016005c0995035809601aa748c3e51d2140ce12d825909aa005c0f550318cf601aa7c4cf890a3940be29386b4a05340a4517502d8a520d32815c00f0df940a651b843314654056275826920292946528847b14a9409e06881a4a04b1bfc337491192220a6448950158b024052811c50f00be07aa810c4d3002a07aa80fc52f1c7d407603d8015017d406e2ee8452a033015418b5017810a))) (q (q (ReplayFast.packedGroup 6 0x290a5d9c5b70be12d66323823b147a10a4372921f046e14fc32085550bea304437487731f8a2eca51ec6e5046e487c908822f047614fc320864716b217bc51e8c1116c7195479e4a3d8c82191c2f78a3c96bf1de476e4b59a42216dc60886eb0e8a309451ecb63186e3c9456546e5846e487c9088b590aa208bc11d91990a56191c32786e500f242fc6f682b90c620b2437186d9085214ac322834306820e3c1c18ec91dde3a7c2398a3d16bd42fe8439191211230c26f6c237243e37b414c91ff1d5227ca6f6c9f50bba42f2634c33d06863b242264bbb947a28fa5afcb29177630b47dc8b5e94e72a3c5618a671f7229ca372c64f046e487c90882c90bba08ec90f86e50dd61d142ee823b0c9e08dc90f921116b2154411791990a56191c63482b9232207fc8328451210e06b40d481b1027a422407e8ba31bda093c04c90d10706420c257916b1449422605880b71be5421e8c89088a0cb46440a2913922fe421a634c23b0532488a202c6450c8e43441d685a105fa0ed42024c31835206c407e4881853222025acc52b0476154c88f921f046e14fc2aa921116b22edc6084c258caa12ba5dbc6e90ee62edc5d986550aea30945664c11a4223ea476e8c36976f1bac37487450ee641945d9d21d186d2d6690f822f047614ac2a991d509ee447c5ac807923e92d6685f864f046e487c908822f047614ac2a991d501ae13dc2dd911f09a2191c15c8631059207fc37586e30e8a1b6414c922524462e8c13684530dca2d625d1c28f051a06a40f680fc96b3191c327822f04764664322827504822d640f68291227206b41e7847117463a3486c8e9b091230625d1cc311b952d6606b86471dde010c8f2809907460d7c6328a1f1d362ecc71c8c108dcb31a47e28517144912ae37586ab0e8a193c5d184ab15d2488405386e5176e07cc5ac46e58dca1b0c37587450c9e12ac574820d014e0a645d350bfa43e14ac11d855309ee447c11791d501ee47d4295823b0aa603dc0f7829901f2193c11b921f242208bc8ea85bb0a7e488c15c82c90dd61b943a286ab0d8646ec2f3809b244a09d414190dd029242fc6188e9b091228b2912c99b0a2e26a2911c9ed0a2e27da5a3c217168d47d619e91f5068510162e08404a17f12ac0bc8a67151e29cc0f9820c9863308428b8c0709162ff2610cc31091630825d1c64f0956488485f82991745488614c8a88a22f445c4e04ae985322ba290fc641039218c425c521d8ca615d290dc2db05b20cea908d1e70372269a0aec64502ba44f415951fd977e05e289fc07523f93e4621492109d93141c89f4d8d9c723e447d14d8b8a66139265ac1bf1d911d1e65a8d8b0e8e0dfc1bd8d8c9d93028c2448ec8a43310d46325217868e32f290ac7931f95484e02681de9d1f3a3c272449389263bca908d17b1f8d1d4e23f8752a41f178c6e6520d838212ba905c48922c13aee8f48ebb03d5461e2b38303230d482608c83d0a40f12443195205921e244c14d8920a40700dc03d491192222482900c1a70971369e0d482908fe71fb43f587e70fe6369c3fa51ff93320a644ca47dd8fca0a643ee51fd9be6191c14991fd036544f6088913ca3fb076c08a8deca3f7136426f8570a3330b6c8cc51f989ee0cf28fbc507063147d6181844ca3e7165412e519985ba46648f8c0d7075947be5088a0d13f6476450951ed805600b464351eb93ee0a6450b51e980b6474a639cc73064e36b28f3c1c1037626628f2cfed1fa1292e50f8a21085e28a221ac435148610b452551e388fa121c60251e198e60cb46c751df8a0e0c4225bc1c9096d475626491d4a3bb0a945e251db82ca43727e4c05f21dd3f1e7e38fc8a2f746048bd51d98b821d4a8ebc29b13b944462769110a3ab132c2b84bbf829e05345df4fd38c8e018421382df1fa5466626b9198a3a7191432091c0a3a314cc1b251cf8112021c0d951cd807e02f28e5d1af22de389a8e4c115055609628e3c0590629471629a8200a387024c0d94cd98a8233628e0ce8903d528f62198a3ca37f269c09189e4a2c3458476651bd801600540624257804a008c12b8e9ca37700f4062801d025d46e60ec81db115e353444451b78a9e448a8dac015062946ce09c82929c6338c486c46af88fa053c35751b183520a3a8d7c53503fd46b61a38db8a35701440a34cd9814e33628d4c3370721469e2d985a0a0cf419c19c51a5886e26d241ac835106613928d1c7131e1d3e6617f84af1f323c3a8d0c0190629467e26a84db0ae11d4e78986010ea52c9e58f8b15068e2c9a8cec54f0c65213642689c4a3371914320864723220a447e88e89233313742b85197829a39ca8cac4471fb1464e0d682b2a323075c0ed828ca31f14d485747538e5a1d4a8c6c52b0aa543462b590d0a317004c01080c499ff33e467f832118954626708812ea30707848c15187a2f23f2a8c2c03d025d460e127828ca3030b7c16d841ea2f3076c16f859f09c921368bc89ba8fa31f343e884e49097212c42684e4908f211442384e4830b0614062517f849e0a3a698c2691a6145f64d789bb0246263a8bdc143084945e621c89c0a2ef164c2de5175801607aa8b9c0a7217d45c624a8472a15742ac2545153884a454c20f516f811e08028b6c75508e945ae6c7831f1b591c5678987151e8d0e86068813b05fe171c1d051699366) (ReplayFast.packedGroup 6 0x15c422a852318a635140348fff000600b43808ce50e160d3a185c44d23f6050c0d9814923aa467c4d8845308520bf4283830b0662031c013839102ba3e5423b8a5b0aaa267c0bc90ab0d4a2f7c8d18b4a94b726c45e68e8d0dd61b8c35586d902f229ca52cc3c31e3603c4117823b0ace0c0c1d6838518d1292e2dd84fa886b10d452549b1a42229d21e1ce9f0785268e0dd9160933f2a7c9108a9b151629bc52d864d094e07cc39e8e4f1e81220623e8c18878708ec1179199058608dc1e18bb707860ae411d823714cd12ae329854116be15d21e1c3c3035e06ac0d880d301aa035c07980f10956191411791c5057208ec8cf91d1019208dc37286411fb2110425c9145079622045488a0b08ee155450b864b23dd265e4d889c4910311dc2aa864703de07748e9828f048222044ce89970dc63b7c51a49979c9e1b6410b8b431c722d5a440c881132e029c52c499783722efc32782c920c21b8c0a7814d1c9e2d1a440c8810ca6268c3298541132e267c53b81f31aed29664e18edf0dd61b8c3708e4f042e2b4c56a8f13159d268e5308a5914ca298c8ec8a6a9103268c56644ab845e08ec8ea91d1046e1b9487784ab11022d8c504845318e52206322845308760bcc6328a251d1a11dc239874723c62a82255d0ef045e08ec8cf91d10c8a19043238fd9228a113c21383d1001e466c53443c3847608bc11b86e5078607b403a807901ee03ec57882c3244e484432286410aaa191c17a918905722f343758745095618cc137828d11022ba43ba8f98910310ec61244ab979a10ec908855508ee18bc746827509f6289457481db110212ac12790d095e30f0c07d80f700f201d40f6823b046e1b94320864705863f6425c9189089e124489c82b90c5e09d41208af1141626cc4cc80a7174e285a578c641097211dc5d089b5178206e44e2864f05921b8c36c8517165a38e45784ba197ae2f040538ba1177f06e45df91fd20c21a9431a86530db247725d0c64f20c20a645d04bd79f3228da5e0d1ff13550f0e11d823707860ae41618a67176f0b0c15c8bb694cf15545e686e90ee62f045338bd7133a121c5164bd7891212144d04a6797ae2c6c533848b16512f5e5eb86dd14652f5e6108ac897833ca44e08bcd0dd61aac5198a0322e6269a5dbcac523e92d863288b608dbb150490e46cd8dba1b347a04ac5a112286253ad1e714290f0e1e1823b045e1b9432081c91fb2110416180fd097246f42488b27134a29d2548cbe917e630445f683b71b8d29d63178a7523aa47dc70f833c94eb159c71f83ad066213ec8688fc5049e29a68e981ee934b044c1e646c58a821b124d1c64f158a29d45348ac1152218047dc85c11fa9267e4cf89a5133a47644d14b278022007c06243c3964e36e421d83c296c731dc50c43c3964e36e411d82370786282472a82c3179a2d8c5124ba78a8233325b0c5411ced0f0e5938db90dca191432083c30c6616ec2d9845305e607bc63281d721a23f221e1cb271b7208ec11783c323aa114c17991e09103155415c8e8d179a1b8c5748e4f0a2e2d845e08c2b166210160f98f4087872c9c6dc823b046e1b9420283c314322e9c15c888115362f5457f8cd917e92e9e6dc84529103479c5eb4405838603f21e1c23704762c9c6dc8453242211dc2aa83c305e616ec7468bcd241e2ba21e1cb271b72128c37282370476114c23b864518ca0e8c6188eef08ea18bc908856b0ace155432384fb210e45e47468bcd0dce1c9c44084e507862ba41d18405148d2ba65db8b331846150461b44ab94a612ac14c8ae90a822e9a6dcc1c901f92c9e5938db89cab07045124db98876114c6a84d9383821fda63bca09087a2852608cbd917f215045814bd78a2e2f5a5e6d2111822193c1644bc7a17a27d2593c22f01f208ec11b86e50c8212e43178ef7237a190425c84911fb20ae488891d51c3643bc63091bb164e2f1c5e48af3179a15047b54b27a3762c9c50d89b50a82289a5d8c1b913352c9e72a809b1b72364c63b8f6b065a2d4c5938bb10d8a3022888c5670ad638fc89d83ad018a44a400791da8fbb1f7440050bf9a220f8c67d490180964442440c88112013f163228647234d10ee7e28a25147e10ec52a5089a45628527ccc29913dd2e860a7814d17413cf6086812e9bdb07cc1094be183ae07ba5a6c50909c91b96161911f0aa23c6c117823b23321b9411b852b0a7e15543238f3d057241948439191217e07fc0d481b1211207b403a8079227e37b474f835514323f1c91491e70c9a39dc5a68bcd17d63e645f04f3d8dca08dc74f8a19045e08ec88f8f3d00f20ae437282372416487c915c439141d487e326852b1e363a7c63483830c6219141c78eef08e615544cc89eb13f6284c2e18e30a417447c78d86e5046e285279ece9f0dca08dc50c823b0dca08dc79e511f8a5608ec2a9911f0dca08bc11b921f244e01e42958553244e13dc6344bd797ae2c0454e920b1756029c8b0522997ea145c5e552279e7a2862912c6511ced488e6f38a0ea44320348688a94a3eb26645058a15136627ec0dd91f4a4172f5c2448a9ca3eb029c9054f3d942e145c50446e585861b9271dc2990fb537b684391e5035a02625acc1c1147b19542578e3b1f511b96295822f04762d6403c86e5243e3a7c6f68a3c9d3f190432390409bdb10a41a08ec91bce)) (q (ReplayFast.packedGroup 6 0x6ec769516784de388a8b0c54f0af5451632d8491096544fe2488136a20b12541ac416182c24412759c0371d6544ee32c857aa273388c1858e1ca26308dc5e445918b22164c6f7511f8dfa3912816c339205a0d02888c4f91bbd443627c82f28303060409750cd85ba13e470082f300224332882c15f004d43be03c8c30a19b0d4c27250c987560eb432381b1084d3e2e30384749e1b0eac1d686451f1530960b18f0c8c1f196c24892011849182e305860f09c942f632c919ca163035c1d850ab80823802844c6470746109a838c011004604ba826c661096540b601d86fca03b14b4297846c9fab15dc3244fd38cb612ca7e4c5631f8b197c2bd4fc18b9a17b27d8c08d1c553e5600b812e9f230e948e34f6d86660bd27b5c3351f39054601e81509e1f0e24785c08d01813be601e9053025d3b2e07b901c9d6702340134e9f802e1d52748c38f01853a3e02090b09cef0b641768e8e9ce319942594e658cca1e5a574c04109ee0e0c37e415183262ba2041c6bd010607dc0a8866a9cc314941a74c3f81a230fa72ec4911cd939662d885b521a139562e786489c17025c8384db180be36c26f3c5cd0bdd36fe008801f018136e66f181ea94bb029452e4db18a1e0c52696c2b11ed909a667182691a5936ae2cd85970c9136a61ef8d3a9ab70f8c6ad4d9f836e245a2c7c5910b1e19226c5c609056535de0db87169aeb034472c4d738b9617242724d718cae35b682585ee9ac314c48664c8b847e037c2b78c8a9a4f181c3018643088a43242da91530612392268fc6511fad34461af83b29a03195c3194ce586063eea037cc7d04d2323a036c06f000201b266cc661088e12ca666c52f06d132f618891df1977142c3244cb9872e0e4c657c4f71c0132660eb822a9917383c63dce85045531de0de877880b301641894c6f837a0b22635c1bd0ca63c2c16445858ab615d42c2821698d307cc6204c3f8aba3d1461f821698bf164c1e54c5d893a43e262dc4d923413166115823e98ab15643bc4c4f9df203ba626c0cd1fdd312e188831700b20eba624c04105e906760f986530ab6067410a81a103463ec20cec6cb1c9e1b6c37182a7033a3b72620cf411e8a30fe38d86ce985b198425d4a99890e11e454c419f88f2067a545c5351515309630391449847174c8bf4c218ba6460a60fc55d1e1d306629a9104982319848ca4c0f8c0e459a606c5d922712f5e09f8fc0892f183c24b43bd85ae0ef217dcbd705f630542158c0e980718b413a42e58a8638941724bed9b3a335c1b88dbe95632ac460f4bbb9bce2eec5214be981a2029c7d34bbf806e2efa17dcbd708720bea5ebcc07181610cc6014bcd94ea35524dec42b13792efe1c38eca976f32441038d1e976723cc47c83b711d92e9e19483231b012e8e6c7837b19912e8602a90ee96c71e1c75583f107ae344a5afcbe7152e11f45f24b579d0a0e4a5a6c5070746441a5a5c36d19792d1e241848918592d0e04a846902c92cb61f38cae95e300d46734ae9811a0e240624a7394e6358256acdab064e31c2569d14b20e600743aa8eb2959f07247304aa18ca239948a34a918ca239c42ba4a8b8a12443253bc4391d5129d63b68c9494df29bc61c4a739a4e081c64c4a6f840e313a3bcc7791db929ae8ea918c8ef31de490e4a69810a40b2533c3db07da376a532c3f307d60f646884a639d6641ca530c1450899296e27b918c92030e3431946e5820a3a421e2cd5506de35221e1c42708990cee0dd90aa85f710bc60640698b7616cc74e4003800601e4480400380d21b941e1800314b63c6c3228641045e0bec31982b904e616ec2d981ef03ae142419d921b1b160e5a19dd1af06d610ec6b080e306750bee11d822f00d21b941e180030c8e240490d8eef05f60bbc1c081ef03ae0d041e2805f23a63f44069809893e30a644f8476d840e348a19dc4e90eda47b466480ab1ae90bee19d82fb07291db661f8c4b0eda3172480c3c30006296c78d843b000635421e2c535057207fa17dc50705f6031a113c227238901a61e180b701621b940018f1b06d6038c323822f047603dc078919914b629640eb91e523a6017c1a0917b1f2201a490c89010789296e32086471765296607b81ee933f0e8c0634901920213c469e490198aa34f42cfc731005e39721e2cd9f1b62240463d40039d3e000a185c59f24110bee1d1839480070f0c78d800301ab01e42294069870a38041d691d480070f0c3728f1b08a6000c618822f0476466422683fd06360dac071864706160bbc1768331084e0bec06980d501ae47148fd8fe101fe0f1408790f123ca01a217dc22f0476466437283c306d6038c32380fd0386417c17d83ad072e467c24a920907a22e8c15c80ff002e46bc034d1d3133e13a40348c3d18b602ac0188c488edb00c405540698eda382c034476d89d232e40158d710157149c103807f0eda02aa4cfc99f18de317c6268c4118b231ac16a808103a600c402690250d05267e4cf8069005600b4645499f9ae634046d48cbb1ada074c03f802d05aa0124337904c85f71914320853305f618cc2d981ef03ae2d324cbc99713650c2e63485330729000e117823b07861b9478d84532332113411b80e3017202c407880f9016e296422691fb028606cc8cf9189231e026c1fe845306360dac323830b1fa6109c284913108d2) (ReplayFast.packedGroup 6 0xee65b092970766240c1dc87f90c020ecc481880122660b6c16e847b094e1d1433e91810ea119f62e085c3109e19f43d443b9900244cc16c82db05ba0b7c47388f710b221fc3df8485094e032c2ad81bf1bea1cf43a18a911c9e1d3c34c837706fa08542fe80ed1afe0ee46c34b61920644cc16c90a524ba2d842ac871911ce23dc42c87bf090a06fc7cd8df51522026c72050a5920644cc8f1871911ce23dc47c87bf090a129c0e08f9b0e862a4434c92929eaf3aa43f24b6191fe23e493a885c8ea749bc94b8b610ea63d5c2ac855d10b93d5e48191330e32239c47b88f9090a451c3a187731eae210a43fc2db05be17042e1887e96c3240c400913305b60b7c46188cd119e3894464819f08f218044628883228d1d4e481880105b60b7c92e8753118623344678e251192067c0e084790c0223143c088839f961cf485288748ea749749379297120644cc8f1871911ee23e40e08b6110851c663a9847b0e311d4e40088830ea623aa8f1c6390ab223fc47c81c102aa478a94bc903100244cc46988dd11c223640cf84790c0221dc25385c30e8a1d442ad8853252b0a6492e529386ee3d8292ac49b1fce4952948c62b07c6333a947c3930042004c77b8f1b017949fe0518cca9fd70b7416f8feaa4370b043f250d98c9a43628ecc1bf23b121ce43985171109220e16d82df0b82170c44147f585ba0b7c3fa487785b60b7c43b8fcb11a91ea616d82df0f51213e16d82df109e3f2c42b48efa266330490d802124fd21fe4778fcb10fd4a2e1ed8d98a5130f5467b51818aaa0eaa899d13323021f9c21687eea30310a48c052578e8a1d2a899d28922661fbc2149257251544ce214913325114a3611a87c2a5171fe421c8800a513138426784dd09ae1fc2943c8230942233242ac3b310a94a1606483aca507028c6fa518185b20b6c19c5133a30218fc16d82df22661082940c0a120c149fe87f8a729b1309cc93f4cb18b9e0a325f6c01306d60084060436d97da0db46c483751961330627084cf09ba135c3e8436d86da0dec660521b85b20b6c632921aa4ff0094009921ea4fb064c05e527b8b9e420290dd21b0fcd38962ad855910a20ecc460454589e2081c2a28e250e61443e887806aa4f3190c31e85f0a42714149094d179a2e0f946eb527784721f9293ac47b0e2949ce938802105b2128405c8ccca4e3125492d526f85b60b748f8526d85ba0b7c7c54b6388522d8a935c0cb24d306fc07552678cbe17ba932c2db05ba4932931c07906794986248925aa4bf0b6416e80b909420e62483c1bf152123c62a98e448feb1fd461287e08d531aa4862488391063f2c47847bb8a7e15d23d4c7a91f961eea481d25f12061944483525f8c96193447f525d845a1f92699cd6704ce34ca92dc2dd05be41da92cc5592449495e2e69180a4ab3cdc01082d900260b7405e8392a4a7111c90852518b9a110c8c043b38ade0b6c16e80df0765493e6ea8d9d07c63772926c563075537967b08f151e81238e06f8de490f721ec7e588e2a49708c41005249a1261e4c08a8136a48f166c1e552458b7a4302233c64908ce47fa2dcc5b90be5490e14892418a16176480c523f829a12240538ed2a47b121c7694d8f9b1e37341fd8d06a47734341f28dc8956f11ec2448485156d48e628585cd203148de2b18ba084d309a46a14c2d839230b291ac52b0a5a1922919c9a90246279a914c6570be9356624a813693ef48a44fb4d3d9a7a35641f28ceaa463164c1e8522f8c8e19042fa4d4189da13a46a0522d8b6216d4272522b8cc6476a914c9e7052a285a913c0d9012a06ca910ccfd07d633ea90fc1970269487628585cd063140ee2e68422878f0e2481d430985b60c2409f8423078e139290ac4ed0a0241fa908c65b093612ca507c9a1141d482e3c98e22a2c7158c8fb402985ea00a4179474b837611f425646ff8a82122454846bf8cc2110c7ec46b3837e458a33ac58104ce0922273c6bf09cd0eee02582d70cda19ac1dd8ffe8773012c27f82d7005613a40e9807f0a4e1d2c35986ff0cea0ee47ff52098a1e388c0f54a5d94ba24d2232c53708ca0d9a900c0970a7608028ffcdab07a1313e0de80a1189d47f690a8e22a3eb02f45e64f218dd61c6c2ac80cd1e42033437586e90d361dcc0758fcf013614fc1cb4f659e86098275bc48b232d1cbe05390608e330d1c30081551e263d9439781a10e320e7a082c57f020a3ada8f7ce11026547b6155826081d303a40d080eea3c711ec1a38f65895a3d9422f49a1a3c626844dd4a01888e398a4d0c22d13a208dc48c82c113423c7c15a8a00a3cf0d5c8a551e3847229028e1c1fd011e470a8eec5b70be5476e2e785f4a3b319447a68d1e9e3f06dc78f4dd39ba6333a8eac30b1f95471e19b8f7c915322a445380268fd71fac3f48026a37707b460651a79c46113a8d1ca370536277a726ce4d1a91374e6ca837d1ba546862978366a28345040d94ccd872633341cd519d979a265a8cdc37d1aa910be5168a37085e28ba64cc1d91931159633285650c9146662e7828e849b09341454bb7976e35028cac0f72405463e0de891c874315741d051838a4e151a124c50104f214743ab86b70da6077c0028248a2ff1a4c801517b83a601fc33543c18afe0f02781c03f017d1cb62408fa31e063a8a392c72d0e4945ce2b686489da7)))) (q (q (q (ReplayFast.packedGroup 6 0x32fc65592911c8902fe11e82df05ba00944508c2524de209c1b5802100260b7c05f87c701460db45d98cc686db0b6c16e82df21910b3e47c847f22660b6416e836d059e45445d9844111790ece11e82df05ba00944508c2511f2209c0a7820508fe0dac400913300420b6400984a50c9a3a6c251873d0e260ecc42e8f4711c249bc05f87c7059e028c65983e50f150ece16f82dd184a23e41d98fdf11c108f611e836b099e137416c82dd11e108f61b580210026030411e83b90c5600941b582db05ba47c48c58c0f05760b7444d8891105e15048d643b986d6008400980c5004a081411e8bed05b60b748f88c0f032a0aec44d889105ba0b7c1a38dbb1a060f9c6d9423d86d6133c26e855304790dbe32d84b8847b08f41b582d905ba1d1c15d918a847b496c1028025113611fc1dc823d05b20b7416f8dbd1b320dbc6ec423d840a009492d889b08fe0edc44b823d0a8220ba11ec2dd047a37021dcc36b07850b3e16c82dd05be36f46cc837119a508f616d82dd05be0d1c8648890840b009444982bb10020814476864b004a224c40d82df05ba309447382b50fca08f441f4205907e2004102864f05be0b740128893184a239c11e82bb103508f60a784830e5d0816012889305be0b7461288e706d61f9411e87b9040a0aec40d80a324ca485c46942058042004c0604025859e0094102925b08ee49b40a4927124c244cc27084cf09ba135c11d823712061f948308e8d119a029c42342cf804a081492d847705be37c493892610476204c411882724de205c2ac9133154215044024025840a0b7c6f880250f9108d6337806a804b008410292710026009400d87eb040a498440082350c9a1fe211ac2cf046a0afc3f242cf840a1fbc930880122661fe432681bb1d361cfc3538eb70fb108d6102925b08ee49b40a49261226608d43e1923f0f4908d627084cf09ba135c65a9281108d081616782050cb6008400982db05ba3bdc1dc823509723bac0d580bf075a1454202881b102e11fc7ee44059cda120c202927f0f71101627084cf09ba135c2ff87f11fd61fb211ac20507720b3c0aa8601100211dc2e18405119e4994460823510a220e40f986cd054d08d677b83b91026497411a864f0f664a0441c4405880a08122ffc2db05be3f2c3ee440587723bdc16c82dd231610122e1c573040a0ee477b84cf09ba0b6416e918b11e217061dc8515804a006c01080130fd510163188e44859f081401082d900260b7477b83b911920b3c0628e44859f0b3c10283b90787133c26e855287730b6416e849b251d0b3e47382051002210c16c82dd1dee207c0a692551192462c24580a71c8a18b466785a510d20afc31887e51fce193c94087be840b2004167820511ce23dc421864d22660b6416e83b91192153c93288d907861efc1ca925f0722026c40f8477029a3b4a1e1d1331fae1cf43a48e4f0dda31bc92e840510b10ee63269133090a0ee43df81bf094e12bc42c874924ba1bb463743b9847a3ca43f2420587720b3c10283c324ed129e0df86b3014a3d9a1e1c4a722663ab439e872b0a2a3c4c93283c28a2b200416d82df1186067c4628fcb053221d2253c47908f6230a1e1c80111a6067c2e043b9840a0b3c46683b91002193c475847f24ca237478987190e661574376885b18de4a321dcc8cd11d611fc92e885b24ca1c5446e4205859e2004102854f06d6055416c82dd07220e5423b92870136418c16e82d90a9e0e4425083950042004c3f2823d017908162a7880122660b6416e82050772206c86c847d0e7e1a9c1ca809b1d990ee62a782d905ba0ee2102c54f05b20b7410283b989420e42102c7c922660814754925c840b44cc400819f24ca153c151802109ba08144778f57077208f43cf43b98faa2004326913305b60b7c06586af02720ee443b855d1c6216fc1e143b9a26619342e18e310aba1fb2167c80105b60b7416f890307720b3c47688ff11f2067c4798fcb110a129c14c925d10ba157486488e0894f0b6c16f819f11e63f2c44285c30c0211e489982dd1c621d3c413873d0f0206fc86492730f8d0b3e1dc836b1206200489982cf094e239c3cd88f710fe1d4c46c83b324de21643df855b037e347c8ec873d244a144c28a874f0bfa17fc3c647538ea6393c2ac87a9226648343a486ed03820b223d4d25d10b2034476d88428ea71564899873d0ee23a6c68f881f0f7e1eec92f44a7894e1fe22efc3b722b9129e48188010bbe1e7c93784a70ab2156c4698853033e49742e0c29910ed129e481880105b60b7c25387530b82170c43d47538c0244cc3a78e310e7a206c906921a894f240c2ef879f0c02200489982db05be067c23c84a70e7a1d3c2e185170cfa21cc7e588b88cfb0b6416d92628bbf05543008801226606fc68f873d0bbe1704861867c8bbf177c400467d8e9e15642ad885511a5177e8998d1f0e7a19f42ef85c30e9e15642ad88d50766215a2efd1331a3e1cf43d485df0e9d19f68998d1f0e921cf40df82db05be19f43d4874f0b7e109c09c8679019603343a947a98ab2156c3a9c8770766213a33ed1331a3e1cf42e1874f0ab2156c94a82db05ba0b7c86488528773240c40082db05be1d4c1dc88c3119a233c71288c90f66067c23c86011d86220c46243b990020b6c16e82df16c24a5c1dc88ed11fe23e40cf90c911e5) (ReplayFast.packedGroup 6 0x3440508fa690ef03bc43b87a10f6a1eac5f487ac90ef03bc0ec80a5194a07cc447888910ee2262442c9bb137a2702441c05d21d921fe0508ed890f7215c0cd4877819a06f40528f31068e03ac31b8f4b0d2912ae2ac84aa90eb03740134873837e38f2437c2c1047d107e20f8f970ba2097233ec08d007e0e1406084f70a5e19f2434cfe31c8e309242ed1fd1b62303237fc1bb0dfd1ae62158b588a4301047fc451f8d72484a25ec521097a147a42dc50719751ace35980208027004c916485980263aca305c0130c150586009816090af004c7ac48558026349a429c0131ae521460098f10909f004c72c4069802601a2423c013210d210e009906482af004c0ab483f8026479241cc01321a120d60098fe0905f004c7e8482780263a02411c0131efd207e0098eb49037004c74e48198026399a3c7c0130f1d205e0098e529027004c717480f802639223bdc0131be5050e0098142804f004c01344e580261392037c06f193d1da63bd8769220120162198b5890031bf419f47fd88fa3d8a3fcc5cd088a42023facfb3118d1fce2268340899f06ec26742dd87d60b723f8c05f24111f8610e87e084ab138c12a47ef84e63afa3f6c65524191fae08a91ec8fcf181c8b847e58382463a126c13d04991ab60dd86ac8fc314d48e547dd8ad6461a3ecc59320f909562e982548fab122c5a347d387e6299a3e8c5091d751f260dc8fa28f8f03bc43081f3105505560aa8f8e8f870f4469247bf814a15046d140258ca200923ddcef70899127671d849d110d04d6011801102691ee67d48e51042d1ece444814d101910660ed81d70caa3ea437586e3034a10643a747af837639a23d4c211047d1e9603c81ee8f37156c3288f5b1cd51db6437839f11451bd63718e4f0dd6032c0de85030502069224ec2990ffd0a960e2849d0d8d07d615281f5054d1b1e33084b88bdb364c3f144198b7e46ca1cfc1db03ae32c20fac1f504fd03be3e980ef045e1e72077c0ef0bda1f4c3638231045a22cc45580cd0ab220c40df80e3003e076400884190a7e150453a91f5114e026c25080eb1aa61a54389839e883303342ac8651037e15d46bb8a910eee203438d839f873e0d1460788af08f222b2077c5ed0fa61e6c0df86550d8e038c7948fa9147a10a43b686eb0d3611dc00c801f09b20764008883b0f4a032464c85550ef2150453a88bf013602f40c180ef031e018c19781b3116e0d0418c84191be21bd23d2c1bf0caa038c7948fa9147a10a43b6883b0dd61a6c23b81d91fde03b4798809b0142018c45f8bcd102a0cbc45b83430706303c37ac6f508f2235a3cdc79b0462033432a81db03b23b64424809b01422f34412862d058621b4860879f80460044099479b8d8e08c446f476d8dd61c6c34d8477189a31ac62a8f210f2a433c1bf806305fa0d0445a45ed8bda1f4c36388db046223f4116822f11621f0442281bd0ab20764626876d0ef11e2e401848710791e1e6c582c48ea719648b047339a5e0994673472f890e1eda37ac7b71e422342366c6f511ea1b3441046f58dea207423c88188deb11f424388e48d9b120447445ed8fa608bc32d87d30d9a3bd42f68011003e02f436384e30046075c24d8f692422069c2208755227e3334357c33703dd17b63638c5b1dea08c427184d109be13647b481cb0bda1bd463088b7106a1ebc40788bb0d5e229237ac01109a23802366c7d30d9a08c437a4725836208aa38cc1bd18a91bd611786c709be13442a98dbf003e0d94008911e8d9b1f4c11787d31b7e08c426884df03b2154c5e688368d8f037c2b78c988d671c9475146af8142313233ec23b0aa519be2ac862b83821de22ffc4891e510b66208831682c7058c16c45ed8022006403d45eb8ade47422efc40b1de1170e29c90ae8b8317a42f586488983130437a44e1806a13822c5c6470c8217b2270ce7505d1135e755878716c6345a195cc6509ae0cac18e8c6689bb37242c58d7c89af318c195c3250656360216ec3ef07b2366216dc3eb07d20f546cd42d983b6076430982b2804b06fc79d40218b8e177a009c02101c60b6418d8012804300943cf92610042494416c831b05b60b7478d926f0fe500963fc802522662d62267c487232d009627084cf09ba135c3e892770ffa1f9411b879f24ba1f5401287e11e3e0b043e442d985b219f43f345158d8e1d2216cc7e705b20b6c19e85150ff2018c3cf85c10ffa06fc89992650fda006c32a92768b8306fc89982db05ba194468f874300361a643f6928501d9145601082d905b6111c19c44a39bce101622585f2878704bc2db82748773195c820401b819a4282009c2db05b2006c009807b18c10ece5378c5686db01ec0f742df8cc2111c2fa42cf9c9e1b8c637423d8b9e0a42012c2b50fc900863f7823d004200941db87f4847b0b3c27084cf09ba135c16d82df04790b3e01287e0804300943f084e1099e137426b82db05be008411ec7f11f960ad43ee402187fa0084226913305be370a102c02f221d02fe15a823e80431704010820505b20b7416f8d851b6602fc1f283dd1b76340c6c48db6817f0b6416e82df1b0a0f8c6d940218042009493287ed068e1fd2010c23d004a228415d836b0042004c062823d104e02fc0538cc0817f08f416f82dd004a228461288f9017e23841a383b311fe209c10282d9059e)) (q (ReplayFast.packedGroup 6 0x3bc3ce87fb0fee02b60658872810b0214330862f0965021600c81d70022111c1b640838002197c3168796803719841d783ab035612ec2238443062d000607781530ab604d405f80cb0106000463b8fef1e522d647d487b906fe1bac371869b1c9e19fc735802b0092149c103801a810706fc06586510ab61c743898f3f0da21a7439e87711cd6085c07680eb1a3e12b47f8804900560dfc293801b89d20cbc2a390310ed500060a980bf036a04d40df80ef0ca2156c76790cf010a3d1c0e580011522489422c845b0381000607780ad06920d2c16a80cb039e000476188731bea1cf4015804b09d213fc39585470f1a1d8c2fd808307761172000c0ef015a06fc23e845908b600047b0816d0d321d0c8a4400185aa06fc07780cb0ca2156c0009149003613a439e802b0096393c36c874f09ce07d410b400189d213fc1918e150ec61dac3b2866d0d221d64801851d000210cc18040ad869606fc06586511cd637943678e4f0e8a1a6c3b884ad0e9603b47f8802b09d202b20e5c455026a02fc0df81530ca203bc271802303b247647a684ad08b2116c22b816d0382081c3e141c188520bf4077855b03b6075c81e85751ea61ddc2df8401204e04e41408293084a21f20b6c1bf01de032c328855b1ec21ac434a8f550806393c3a782170502147a042c0bf02a606d48678ecf026a06fc07780cb0ca2156c0b686cf0eee39ac10b8ff10a0213a404281c1202e072c386870923b23d3439c8759064612b424684390a3907061b983771be9021607780cb0ab61b3c10b90cf009a39ac76780850ca21ddc7f884e905aa07040e584892505072e8c18dfd202d07060b380ef0ab6194427485270d9e085c0ed801f039e004437f8207017a1c3c647858904fe1d420dac0ef11560b0415a883b102a3c7c447416d837e03bc065869b01d605b445582c11076028440a416d837e032c34d80eb01da19443a284ad1a3e3b3c867808106ea0c940da8403085606940b6848d0e6a1c1c73090170f3506d6065855b036a1dc47278e6b042e405c7038682836b3fc47308e071ffd02fe09a80ef0f6a02fc3d682c1056a0afc3d087a30f561e9c0f98f410d9e1aac26787b6817f1ed409a80ef02a6156c7948fa903821de437586e30e36393c7a28f41068a0dcc27484190f4202fc23e87ab202e07cc3838dfe826b03bc0e58153026a08442b991fb09c6008c0da82c1056a197441088151006202c0aa81f3103a31043038491068a1924334846d081a1d520dac0ef036a054a0e5c13502a603bc3d087b50f820b0415d87c50f561e8c0f9819d188217e4300834509261ef20dac5730f5104d6077821102a615cc8fd801f003203840da81350f6a1f043d587a3029a03bc2ad81f318823d0432d83450d96393c36d86e30ee20a9c76f86350bf218043d685750f7a072c29f849108da19243348633081a1f6209ac153036a1aa410781350f9a197400c84d906360c540db80ef019608442b991fb09c6028478f8f39113a223c34a87131d2e145c44a88a30b9a110c324860722a5083e07788311e3e222209ac1b701de032c37a80eb0d2a1a5c72786a70d8639ac09a883103e6222209ac167057e1f1c09a820f105a3adc41e4135857e1f1c07786cd03e62274446888b026a18ea366c6cd10891bd605080a3108a20c4366d15f106d1aa60db80ef0196194c7f78c6f10fe028c41d8845106e126c790463b89c6076c2689253248906d60a980bf8ae603bc10880be82a703bc38080cb0dea054c3d881b5003e0764008863b0d9a1aa4401880d0caa3cc4408854f23e91aa60df80ef0d521c140508f390d321ba47d488890c1246e2354c47d0d523ca441846cd81de211444e88210142058c0db8f3911ea1a5c0a786a70d9a05e2382c82d02c62102354c1bf01de02843548f388e031bd40a981b50f421f043d581630f7a11f415a8f290f591bd637a8153036a03bc3d087b50f821e8c0dd814d03e63d0436786cb0e8a1b6c79786350e5e12b237ac153036a03bc37a88db108a20840f981b701423d0478a8f388deb03bc06581530f6208e437a8815115620ec32a887e8deb03bc37a88031062053432a8b591f523ca47848cb50dd61b8c23e809f0d361c6c72787110cfd1bd607781f31bca3d040508e4f1dae20320a9c1530c7708e43d841538f6206d407781530f6a1f043d68fa90dd61c6c7a28345083303bc15d8c0f0f561e8c7d987bc82a703bc3e2815311b60aec44e884503e631047a083450d96303c36d8fb911e9054e07780cb03b21954784809b02a620ec79888bf0a9e2f320a9c0ef0caa3c247d486eb0d3619fc01586e31c9e1c6c7948b590aba3d1460f8f411aea0dd4040815308b21c420a9c32500960b547d486ed0caa06fc07780cb039e18ec20086830e0a1c04004870b202e054c23c84190dea21e23e2c0ef11560aec444883103e631047a083450d96303c36d8fb9115d1c467a28c1f1e820c9480b87110d1240d23d8c1b50f62209446f88fd01de0b0415d88b3113e21247d481f31f551ec63d887c4836b06d43e28ef7104a1ec60db88df01de084442480a11e721a547278f4103e602fc44f41b59dee076400f8011017a06d45e687cc836b007c00880bd0cca03bc0ed80230032137c0ec853f0c3a153c3188365097239b430781b5034e0acc3e68877117e1ec440888a9111a) (ReplayFast.packedGroup 6 0x15242a6880f101121b62e6814690d718748e04867946e3e6450548658ba60a3a431c041195d2186049911a90bf00740fe4309a1f60c245eb46119322048c4e3460d8b1e16f2159c2b30c1a184242bc7c11a31212e298862d10a6189c2f848498bb220fa420c6431081211671391c28a73196441886488a1b14342f785cf03d50ac629c82b0908314f42e9483d8c26353241dc5510a96174a418c85b062e174440f42b1856207fa416cdab0ea90d561aa83ae9057153c0614829a4662902412d20b1c3920860508a868807198c201481d91060c5a40ac1c3033520467448db88c5310043a3461f8c3e18a2406d14b0795202e2a486590a9a1874404c5d30c91201e1548e2290070cf41a1844523ed1ffe32b8e54803738d400d47fb97ca2f4423d8be68fef0fdc20c47e388320fec74a47df9e92175427247db99d634c46b147d99ada114a1cfc39f141d0bee55282fb1816301c7e68c048f9b004c8ab46118c2213923e3c3e507f633523e2cdab20f91f0e63f8c8d07c63212314c6290c9106460c884b103991f061f883f307da36923dec85b06291ede3db832d063e311a3dbcc45064e33ca2e9c5d70ba613923dac16108e51ece2088eb08f63136c13045378a6e19223d6cdfb0be51eae2ed86488f5314c427247a7855e0b1220ec61d0c4e192202ec05d08391e8e04780e08f4300cc388479d8c0613923cdc8530bdd1e3605380a5124d1e2e1d78db118c119d62f184eb0ce91dde19e841306851db633b8e44812b025483947519e860a1491a84e4830b02240c2474d83661dec6dc47398c8618f42f74415882a0a240a347358986146a34bc69719cd1a1e19386868e5f051c0d9472390a62062388c4ed20fd1c3e8e780c08e1b197c73e927b23811c2684085f309ea214a382c10d004d1c0607c80f103651bd648c890f0246242236dc4e919391b4632b86cd901e18ca365caeb15ae2b6c14c89e88d870584238449d893a1f8a354c60b08d909ae1358d628d2f09ac6ab43bfa3d6295a003c3ff08ae1c1c38f8e61000e0efa210c14308411a467a1825c8ce714dc1b4446b88d6192231dc57f20b9131e3c98ee307a50a06277852505aa115c2bf874d098e1c2c39182808c73354c0b88c948bf7324c6a382071a41177e6948c9b040e359220ec41d1ef116fe04a83668b132e9c8b54575a1ce46f22a3c83501f9139e2ad8dec899f10cc52244ad8662177a249c2192401116e025832708b511762758df688b700b4035445981f606ca215c4f31d79107e211813f0265106620c841f1a260fd467b441f87ba0f7c67e4419a17e3462201c5cf0bdd10061b283630a6e11c21e1c1b310ae385a1e0c5cd088a17d21ddcb7f056a2dc21cfca15085628421b7c88306290db60eb86150c42152c74484e4869713ac70185aa869319842218fc0864b28942158a208603279421589e285fb13542de42d1845a07f2153c10d243d0a4e01c8df88503398400383c084ff003400e813284fb18b41cd427ba346282a138ce5b145d099613284871101099655684791555090e26d84cd0aa5083e0059054841710e474d41cf8cb6182442d41c189223baa0d2c5c722b905b621b8a3282c715e47ea41398a9615444294105947610cc51c40bd821a09c4099408384d60412011c4f307ea0de433982d08037107c09f842080031e74041800101de076c00f81d703b2004406580231056006c43182b505821f1c4308807017a05340db80a10382328c0d2813904f60a2c42f401b8032007c26f84d9058e05b4329864f0caa21b44f4886b0ac63bdc3a982c50036058c1b3416d858e20ac0ed81d918de1bac37186ab0db205b440382c50142058c6c588670292069c862928110d611dc1b7416d905603bc06582bb10c23ee44338f2d1e622192011c08301de032c000801f00220afc15c82c3017a05b40e78803101607cc0118c6f0dc6393c36c82151f7218e440e8f2f02923bb4798881080470b0c0ed80230022193c1e18828839707cc06586cf0dd6072a0e7c7cd05721f7c0508083057e0ae4161801f002202f40b681cf01de032c00082111f4e14fc11f81f58cb21e5a0b6c1cf01de032c0ed81d703b205b43d9880d111202840f981c1194632840d2827d02720a2c43841cf837a06dc40641cb842a18dc63741c181de07cc36786df036b085431c8f2e82db20ac15f88308107020c11c816d0fc60a6c3ff416d873e05b20a9c31718c10216303912a810702143ce800101de138c0ed84d1003e137c0eb84d903b200440a9827719620a3414589050c8606b4159876d1096055404188fb1b7e3cac05e415382a603bc0ed81d90f9a1f6c12181f31a39020e3ce80ef03e6020c735853f04161b2a0b6c7e3052a1f6a0a9c0ef042206d411f408383b607640418267191e34741038d348107020c0a9816d040e35a20b6c08303b605b465340858f3a03bc0ed81d905360a5c3f187cd0396099c1358d1d19c207cc04281c10582323c050880883971f3404180ef02a607cc0e082970fb507060ed81d703b20a34145864323261f7a0dac2b50fbd05b6041826519e2021464f415383b234aa042c01f002249f2041c26309c613442de808304c6134427180850b7904d668a8de119f502fe05089a2810b04d4042862d002203bc108801f03b208fc16091f50f1602fa09ac0850fed02fe0eb81ef00c6))) (q (q (ReplayFast.packedGroup 6 0x12ba575caeb067917560178035188506960d28b6688ff3bc470e902284cb099423f85d497174784194832f18c52d261d1833c94232844324487581b621d255dc0570761298e6ca832d18f129360df9258948f44f47b24a1394c64212288c30d0a2122661e587551132452a508ce890ae11c565f28b4917521c545ed495992b2121423c8bd293eb2aec54b892b0e322aca4f5c40b155526165408b8909062e5a47ac607248d0f7647a83dd13090b766d58e8685b70b6c16e49859b52350a47acd671ab634fa3c4cb9708f62e2216dc2db11ea0fd43c448f585b623d46d047d5973a2e2c23c8b8c8bab09943ea85d485bb493c16e8da507ae376a4c1c9eb13f6284c3598a1092b32fbc5ea495393ea293450186b3148d122e4ac8953130a1acc4c1447f8baa11fc2458ac2973b121423f8b9c997f0e4c1d18ccc9687045c5a143dd87ea0f746ae4cbb865234e265bc03319292cb632186470fbd16fe29785be8f130f7c6cb45eb8a5e1e2491385ea955f062438744758c1611d23e3c1971d251f0e3e187c7165a32da364c0490a021b224bbc97701422aba65ac49721e61392309d00f0c260c2a45ccbcd117132ce007911294bb29746c14cad8b9a44da041c5e309d6020a655ca43141e0a6c4f04a5d8f1a2972653cdc707ca342a652ca43141e0a644f94467881a119a651ca37139e282c4ce864f019621fa650c44b0f7a109a46acb5911a9327600b80e12279234e4698a08993318642e04c93847600042af85610f99323e50491d7145131fe1be8c7e991b06547834c8581422f0263fc03320a131ee293905098df02441b3489d83622272632c09103651c464f28711142924b605280a7125a2d644924c5b8c120b12388c29b14a9130617384c10e21315e0db891c97d306fc0dd8908963328ac60f89ce962f28b45198439146d1b26364851a95df1bf400791fe955736ac1e54325864a287a52fc9e90872279249bc01717d11cb649b8b1714be2c6458a8adf15de06dc396497592ea029c052892a92eb2aac050897498ab196c31884b28837106c83e4c1b9b62306a622c0cd10fd31065e78b59182907ee0fd822a91c715bc47180df18f5044e08981b2984b064c0614c1d8ba60a4260dcc0d062243dc2858290980b41d48c6822a97e715bc06f822a97db192442d85da97d300540b28de297cf002c7ca4be38ba60a32425c1d910952f468c290a7021604243808f8c8b5f0b3416582b1204246bc6f48649051221122d4d13d04c112fe2d784bf0b512f1e21c8a0e9767022c5d3c21d23892e8e41c8e6e96c7173484048578ab6489229bd13d04bd11a629b836508d20e9c0d947c190720eaa09acde1026a0fb494441359bc24a2c09a451f90ae1f021ffc3ff0a3d2bd66a783e519cd28f62bd879723a10dc61b88af5147921562e680030cae215432447d58faa2ae25a7cbe3169e2fcc38a8bac96c30fcc6e44b5f9a920ddc6aa4883910634ba5a5c12313392d1e8b1857a84e309c45194b1b8c4218544044b0f9c16383a57ac37b16950c16182835309c92bae7078eb095b7058423a4ad78c1611c2420c18f030606ca3fbc64710811f8e12f919f21bd10663f1841907f21fda235c66123b5044e2358112956f34e4556d19b19292a6632b85ee94df123c83d478f8f1e17ca533d19f0b1d14de2998536948b19cc8788e54947b32b41ba8d849473420c80c856b1cdd28862da881893db173c91a46778cee48024deccc91b6a0dd46e549058cae1e6a481c55b154123fe8a98bba91fb173c41748fb86a60c6233bcfbb0ced23e61d888f78c8e19142d0883891eb0f746eb48f390720ec2478c645076123be27a8621246a154a476c0030839105602d841486db15441b6408387ce020a2a2c37d0a89210e2ec8842918b167446248eb807e44ba474c13d1dfd070632d81c084171934105446188c20e042658367003a239e26683d091cb01dc03980790002009a470c54d0a9208ec00084e48a8b149c2a2482fa32220ba3b6c36b0ed9215e1f488568f8323843e0922091c336746d083f919f1215e1f7885691bf1fac13a48dd851e46443bd486590ca075c14543719b6e332c1b88d908fef0f843fb8d9a91b70a2c14881db0ba521468c8885091b32f1c50a48d7942a23564f2829513e9234e4ee829513d9234600985f08d2741ac3498e2c82db05b451648cf9746372a354cdab0d51108e0a184228fc73a543f18ea50831044e08991fe8863286c2188a2e919b173491448c9a2d2271240fc54d0cb2207c4078f4890f319640eb88788fbf1f7c32448c784ea0ae413048c5855a096a461c0af016a009a460c9bb234a270245fc03f071a061245ecb5915b522e658d8b5915e922de136828a9167445c4e248b195e62c3c58586b9161122be7f183cf107922b60c187009157216c40e48a98af61e5c878463d8c7a19142bd48a3864e314a450c16108dd227e54c8b5e913b06b404c877a89af0f3c26b489ba47217ba44cc01d20e5225e05c88959dde2052397ce130e5d17561328c1d183612045574265956e0992288c5d50a21224e7268c9487930f2409b489189ee4032447c63f1e4d22262f78ff70be9221e708918489e3132c7004083805a020a172c4f107ea0b92441c5811aad22068b2827490fb388c4ec487983d221c243bc1ff03fa134c8da4873945227b414c8a0890e3) (ReplayFast.packedGroup 6 0x2ebe0068cb896a318c45ad47ab8cb611043d54969846e2c144b4853f05820ad452e8baf045a08e45a88bff004a05545fe8e5d17f52f2e29585708b7316e4700464d979e19343278bca979f305432a8bce81d706fc78c80ea9c8f13b469c4e41928a028453e4b478cca2d1a71ece63047d38ee3e98c629c6339f4917853c9c5f00dc07b8f0e8f07090c82d878301851a4e1bb86929c53015411d92029c4f012c8128ffe8a2308ec00085109ab7388c3a88c0c80b33bc45f980591ab534f63228def21e1041e0ea810698e30cb46384b119d620a320a0c141051525fe31f86430c8e204a47ec8fd234d091e2fe82471f0d0f5e1eb8d3c811f023c588496192fe3ca44b04e259c5a02048024e17875608a41d64e15843207ba18fc5fb063e2eda67bc079068516a689e85a919ee0a0c8e74df984da37e26c9c23b1b2537a62978de89c2306e44d94e07846607fa06cc4e5104e0362701c62f153121b632386430c7e002c007886c832b06545e84dff89ea1e742e04dfd8b12441c5c5479d8a5a1e726fcc10d03b6151c0c58df89bef13e4854442b87f610aa6f9c7f11de137b601d8055066601ea6f4c4f70706154a6f2c4f71fe93786920828c8f471e8c3f94ddd8b9e2a6222cc0f308b1376e1c28e1a9bb313a428d8f231c5137563ef8d82902719242e08f6f1025294621491391775271e5c588d2899f271c4e5829b13ad11ee23d84cf14a103ae3f280ea99ef009c0f3826096ff2dfc5b48cf716fa430c5bd4af395e60a6c589487b8002003c00b905b10f51b3626984cb1ede1b326e4c5b7089d078e0f1823e9b8f08fc6e0c21f03dd36fe413823e9b1f363c0d94dbd97b63dca6ddc7390c652c5660d8fca962334b41148648926b2c1c57989350e322c4249cc93916292ac680c8d468907120c55848e391c608fa69dc17d18650f5e69d83f107ad34ee69d83db19c536de71a8fe31f3d36d681682f29b6734b46804da983da2c3a6d2c14f1d4128860eb8a2090db39544364da3832a221a6d0c62f1cd9367688581ee9b3708043c34ba79a5a2e9a0fbc52703ed09f63f7827c91a3195c09c854b11a1366660688669577065c87c4aa792e20284554481fa0462aec0f545118a22207a493caa7124e2a8c38c8a92991b3c1c6468fda9b2f156c3bc4d9588fa2e5a6c9c5530a5e2e8a0e7c1cf1981290e521839492030e3c4804d9181163dea660c31508820c6263cc6270c3a152c3ef4a43a4022f324cfc3f31485141e283899e955f31e46604483955e120a6c7c40f20f9362628081de9b0f0214339863287ab0f541f58dc89b0b1dd45824d8390b60c5a1e2c3c51a7136061328d529aff47547114bc980be07ba5d2cbc9174a0a646054d7383ae017c0134d6d89f242aa6b4c627246a359e313861d083a088450842fd89920bf26b2c60722952ca65948b5915f12cce24386ac96632cc428b8b329ac700bc821431d8bf629cc18e8bb69abb18742364d5b9de208ac5f991de9a9b08bc90043b387660c9c2fd4d479de207ba3d8c2a90f6245922d3c4eb0b4d350e27584e91ad12bf627b9074958f156c37f45a78bc2169a557c4a5158e2ac23f2c7e5155e28523b6c76d1799006e7cb801a913322645094aed86061f02572cafb15ca2bf43598aec955f06fc48949739aea140c4b9446f818600f45574401880211ba69fc08701c134d665991849a6336ac5f64d2b8bae45ca694c00b002e0c1a693d0d7133127c64f88a0c9a4b48d45084d218026214c8b94d1386620eb2674c5e71fc90f5e1eb8ce899ef33dc5bf47a382663fe46894225844a1e8a656c1310831256604888f28aeb07b41a1456b8aea083a140c373050106060858180826b10a409a40dd81ba3dda1e4c15f079114462b5851083f7198465640d981b207ea114c53504511c160ed87048f5307643d448bb800208ec45d451f8a3e363a418c63f106118a61b5862886131334184478b86361e2a438c65910e11d360eb874c85030f7c140475183b61d42172c37905c91fee4ac87fa97a7408c1a04725860e0d521accee30c0e0d6461945d3849e174c14888270e490c1e1838bd29a3b07941154d199a96345e0d88fbc974f2e9c3244d138212109a632ce230899227644e828e9273028c49c4b0f961e2fca5ccc1e1047d2e3e0508ade971b02944914229845245ba3eac223047d16fe2df8c6523411e263ea878917312cde59b8adf171a2e3c8ec89469a0707844ec4cfd83c2303252fca5f13c133760f68cdc99f7178c22e4b2d8c7e2cb267cc86513b133de0df8942986b33cc4f444839596120c61a4cf38bce483a678c4f706852b1e244847b158d33862e9884699b707a40f74cd5867a408c0f74cd1a27a0962643cc8719b60f9c6684b4587560eb43208b448d5313543544c7998f20fe41ef8d0499a71bf47449174999b248c244894e918b23148e48810999720e41d7419ba24e066a664cce700623252663cce720de353a660cc791b8a0f9c6844c799a1a37241f08dd098c734546ee83e71ba9310e6d88e0f08fd107e2e8841e8843043c2104bef9b9637341ef8dc297cb062c0bf8e1297b7003c89a4113881e10340894bd589da3e0a5e9c875076110f6519843d146d108e853905f08450d56013887506a92e762858f5c96bb141c80c4b5b8cb63baa5a2c1ab09712d065a08b4516ba1acc5ad44af8376)) (q (ReplayFast.packedGroup 6 0xf3674491c109ca209c29e422982360be2113c061044e3fdc9084227a42207bc03083cd0452089c545800d012e344c79943cd8cb6018430c8e890c5a046c78d8ef70936163c7458e07027f0bbc70c839681fb018408d8f3324a616f2030c49b00c2046c78d915f0cb612e40d580fd070618cc86582b91d0a04fc86d8b7518b104fe07e849b0706432c77b813f0cb612e40d588470762361c8538aae81fb126c09f865b097206a4423811b1e363bdc8af8605008234d48558f3d072e494c2a58865173603f209fc9270cb6126c09f84b30706183c47a83cd0882046c855838f0c0631f2493c65b027e153c1c1860f108e23d424d84b3079a102c5a2844102363fd429f8ef722be3c6c53281cf124e12044b74a658cb6126c09f84b30706183c47a83cd0882046c855860319d923d6087860599ce180e423849b1aae0fe46a9413f82363c6c000849b0cb6021431990cb0c0a180c47a91ff001e04fc70084411ced0f8662d863287bf0f7c1f08a651a19305e40486909737265c5c3cc851221081e63e820719bd211e24d8061108e2e1c74983b8970f211c0308f1b00022de609c83b892df249c49a80a112dd211e4238ca496570bc411f48478236126c030865b097206a442380610cb6126c25c81a902363c6c5954b75a36e1d4a423c6331d2618144234b2b8002152c6704af99c822b9e4a28b75170e31345c142b3901228442848a8b104e094c15940618236126c32d84b31fea126c32d915f1dee0b14304863307063c6c2a7823f1c1e12e40d581a70a96046c00080611b160bc4272859913d7359c0f742f18ada347208dc5510936196c27c86330c7a182474982f105da3c6c0008ef722be0b1408d8b991b3a20fa339cd19047d046e8af8551093613e432d86330c123bdc1628b7921963a4c04282f105da13342648f1b000212cc25c81a7035206ac1dc844f15ce0e5c4f5811b0ce60c2c5574ae79966231a4f5c3971d0a2f32339cae716560a6457c411b8ce60ec44f5830f02360d52339c673002a007418a91ff084d0f7e1f08c631a1a0f7c6874b799dee0bc42a8849b09f23cf432d86330c123a4c265915f1e3634d46dd90a7040623748ce4b6b92962e6c5bc8c4d17212cd62f18d5691230cdc44847fd829e1ff2583c34121512b465838c3f15a12c365898aa9176a305c4b88f1f16a925d61fb89749617271428b89c295c727a456e851715c51f8e3f1801d19392a8e4a28b8714fa2dac78f8b3492d704e420e495596122c2c8698b0c927f25ac4aa8c69127d2a365388a8d18d22a8a70bc25b23e6182400b8649104e4702703d0a9072d375e81b80e123dd373e0508f609b4b06e45054d618b6616ec2724d2793be0a544f74d118d2e401c3994cf982ce332e5168b4b13bd10f621e8a1a89c303fc2704305860a332a1f7c3ef07e23432270c16709c132fe8118e1d1d61054e18d8152994f3eec9008e1699430e14785497587ea343201ec041007a0e6a49cc9751272263a64fcf4f067928ee04085251b9d19ae04e866a93e327c451d41b7836e349a64dc4ed1f091c2627a87091036170264bc22b17e62e82632c40b2089315e2f1906c90eb11141a045ab90ea0eb2261c2e90de61d6437b876f0b56130c74147d3865a48521f0ce3b0fa60fe41f08dd697ff339c0168c5297f708dc1624bcf8ab6085a5d7c4ff06461472263c38d222910fe13790928613129421f401b8036131a16bc4db0611036600f80d8820f0b5c08343078902369200cc019060d106e0d4841a947301e451c43618cb60d8258dc0db1a2125660dd8c56844b015c11240938476024a451d04b194111a632384688ba7076c2e944c189d2130244ed1911139108e838842288cf119c416460d86fa329a271c4f90c190c262718308860f002c183441b8362106a425c4f51635004e0098d008f53306c7cb43618c0e481a1accb43073107e67208adc838f0d9c4ac836080c318b403041b7836e06e448940618aa214c40ec8905242201842a8853103b2071c596844e839f228c6a241c78126126c736865b00c2071c11f821d0c91071e24d81c680c3187429880611c2a07fa07ecc9f19360f7c64b40618cb61544030838324020cf442d87a901fa08746d540fd8aa2196c0308383067a0e2404b8f69034e126c7369211088e14c40ec913f197e202415c89d880c3126c7368093047e484424d8093039e0e4c19882ef1ed206ac0d48e6d03b207e407e802703c6018207ec49b24220d647b481a9034e196c2208ef701fa04c4154811b043a2aaa0e7cef71f5e022c8e690911c1e073c19e41c78c1235847428baf186503f600e82b91865024e07e809300ea18c403c8f750162025c65c4093812608bc15c8f34812708bc07e85511f5e30c40498531046e45944258cf881fb14c407e82b51c0d03f607e8531045e07fa07ec0930c5a03f481f85f300f2224411781ed24022fec2c48dfd203239bc606800313b103f6049862d0a6241d467884f717163ae45e780fd038e17cc0f7873b17f70ae46474bcf845e3eba049c22f01252d5e6b08b5681272f3c03c8bfb179e14c410080930c5a007432b8ddd1bce46ac22c4bcf979e14c41008f35002a18243138bfda38207ba5fdcb5108a52f3e3188b5b0c5a3ebc3188f35056a0ae46ee81ef03d248045e784f70aa20dc413d4bcf8a620764272825318c9) (ReplayFast.packedGroup 6 0x2dd472a42578c5a095c1379007056a18943178eeb0b2a097400b8e35221218640ed89d90b6a17042f488391c2e1e9445146b98e02036212bc26f01b2401c15a82a90c32095c2e086b884af165413780d904ba401c15a82a90d961b1412b46cb8b2a09bc06c9007056a0aa40ed823f104e1b162da86b9979a1b2a2dfc41117d9125e2ca826f0b79086e06c826f0c5e16540ed84f90436097c12d9249001e00742de8dfb03360e5a1cfc9ab13320a6c4c9421b89f2165413781db0436206c27c8fc50b79086e2ca826f0436043400782a909f20364312861901c2076c1cf85bd102637ec0098bcd22fa2304683439f8b2a0ad427c81db1b7d086e2ca826f04ba13e431281db0436206c545421b8b2a0ad427c81db1b7e18bc2ca826f04ba13e4312861903b63954366880881b309bc312861901c2165410d82b5196609741cf8b99047e34ac24b84f901b2473224bc0e119664244061862f03b6125c42c8390892f09bc070821b19660ad42ca825d073e2e640f7439f8b2a09bc070821b1966424406182b5224e18bc312861903b627cc4478a111036158c27c8391011a21644548137073e0cf46328342873f1ef46308c8e8437165413780e11966097a0cdc6250c3239544278a4481c316540ed814305820b0c312862f0576492412f825b003a005c09e80e10336210410d8a11050a223c645839e83370aec07085950586097c00e862f249218940a181db03360e7e366836883370b0415d909d0b2a0b0c317819b0356492412f801d01c2088c742825b14220a14115823f0c4a1e5a111c59503b6440c87884f91071086e111839f0fa903862ca82c30576096c12f813d002e007431282c1092e210410d8a11052208843ea879701c1086e15d85950586097c00e825b027a125c420821b20b618bc0ed87f709f20e4210dc21b03f9125e2ca82c30c5e050c7a882bb058618bc16081430b2a097c0078dfb0e8e09ea1cfc56301c103ae06580ea828718b40a1427d8476000440d41438286191c13e9228865737ec0079044828728442e686570c3239542db814304fa0aec2da8ef70656062c0bf9037073e3a145e688851aa10e7e2e6879f2282214c0d8853d0436470a1a9d0b10b7d0cae13e8d510656186432b85b71422173472a82c11dee0e7c46b89e30d7204fa195c6190cae16dc72a82bb1a21051e1a189c68287186415d82c10b6216d42db86571dee026c0c9814304220d7c0778a111caa214c2e685cb13e608bc0a381ed01b238ac24b8c8b1a222dac5bf830111a9051e16086570b6e18642da85b102860d7c4f9827d045e0aec72a90071422173410880ef10a6060c0c78193013618bc0f78e151b82378c29e8841028e377c1a1887b00ba0d4c195873315cd050e0c1818f0c32195c0a18e5513e6204452c886e82870b042d885b50286000458d4143813609f415d82c11dee02d405780b9115a03dc2da86fd17160d0c0a180ef116a20cc45d888b0d8a22920a1c143064a354213ec619057616c42da85b70cae17a42e08c9306be21bc13e81c3016a02bc07880f7030614dc0f788dd10210d7e10880ef104d09f615d86190b822e74649862f0b6e21bc0e18c590fea1e7c427835f04fa148469e839686bf3b048e8874706be26da3fac6190b82324c437862f05760b0477b881502b6318c0778be11fee1dd41cd8837119622343fa88a698c718642e08c9310de18bc0abc81502ae225262dc8d51415316600690e8973b08748d74b75904e2c6e40d823e95ab38548104a118c4a186432448c191820f0444248cf8e0a23722cbc54b0c4e05fc0c5861d142220ec408443b8cae36ea1e4c0511f390d7e098819317990b7621485f30875071e2bb854d04760004297841d10a618743ef880b0c5a18c411881c710b634c48118bed14260b741af83c903de239480c42dd8a5e38fc1b3800d002a1bf46c181ef066a39c416d8bbb119e28b20e3c41d0c6214bc0e3859714260ec40d7813718dd071e11d80010a5e153430e86311016107456a823104721f7c31681c711322c6c1d881af035604dc16e882d10f609d46cd4ad590a61f7c7a18b9d079e1fac23881c6951708ec000880b0af5299643f81a3250127ce4b7865f047600042d885b5103615ea4b7c23b00021c264b785b10a921854384496f8e72058c2e485cb11c1249e1988f3289db0ca427682e891eb064c5e844c389e6130a04cceef01311fe613887f9162d211e4778a98879740ac1e547538c7a38ca2dfcfbb047d15866308533212e0bd2299cc6100522b521e6c7750b7e0dc2114cb07067d089e11789d0827f27cc14a89e082371f3439140fd881e06ca034ccfd194901862208fd88027018408d8f1b00023bdc24d865b044e153c25c81a700260bbc92987970ea601a48bb80fd026e425409f4013844e018432d849b1e6600342a78df7072e12e40d3811b1e3600043a9863d115215842af8069227e004c8bb422780c2046c77b849b0cb63c6c30c862d044e08a41778f690966069c0d48ff701fa16cc13783cd03de18b424d83970b66196c25992530c323c6c000915f1d1213942998b990f550f360008385212207bc1e686038fee0a3a07ec0611dee457c07e8e7b058908a60308df700c2186408d8f1b0002457c32d82292422180c40981ef0c0b088411f460380c24844113862d22be16dc6e491672339))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1284148885121ea00e40f74187864a04f40ab82c1058623240cf82bb09423bdc11f8b9919fa352c0c38851051a43d41e98041018e32ac22682da833f19645d3854f09423bdc5398a610a9e0a3c063875282af0b0c15d8ef7064a10a44128bba827b0b0477b813d0fca0aec161871104f6481446480a502ae08c42678f390d321ba47d48ac5014a1f9479c86951c9e032c07584a70c6e3b6c5d6415785820b0c77b813d04f61c4415d8325047e2e6467e8187067e055a0c3cdf1181e1e4c742828d0516191c68b41579dee0b0409e82c30e222d64192823f19fa055c318844d0ff6372a0abcef7058204f4161871116b20c9415d827b11924814052818702ae0b0c15d82c1027a0c945cc828d047e352c0d881a90a6e13343c98ef70e222d6413d88c9240a02940c38cfd195611343fd819f05b6402c66b419f8332065c643415785820b0c15d83251dee1f1c0ab4187858208fc67e8b991dee1f9431680e1051a0a2c32381b11f7a07c47428c0f067e2d6450b854122921454106413d85820b0c13d813d058232ac77b8711090a0c9431780c71c4611ea09ec2c3058208bc2678cab1dee1c4413d84851192070c19282bb027a12640cc8631032e061c5288e8d02ae187c5ce8a73089a051486e8b35169d055e5288cab0e2217642268ceb04d628645b48b7b033e2df209ec2bb04760b0477b813d1d26176429f8093177611346bc8e8d03e6240c5d5413d8576070c77b91911fda04f462c815702fe233c007804108b2051423dcbbb089a357a22cc23b051e0a4486e879304be18a426d8d6682af46440ab43cf8c2e188c324433fa44611ec794414183ce050209ec8ad027a230a192c2c10586276218ec9d71392272a0dac14d03e606d2108c5690ada084407787cc808704c402142d182462772149c9df135e15044f342879caa2ff2114c33f09f208a212bc0571a7d094632185cd1b05088e470863284370de46a94135a3fe20b4206813481eb1c7c31d4037a21600dc901870301ea384a09ac60b0c9103666cc8450818f04d4063821b19ee036415a82d081b318b413780c7026a086c11182fd04a233dc070908f01b208fc5cc8cfd17e6419a06cc26f0c5a031c09a821b0446094467b80e1211e095c06c862f1ce207b46068bbb14e6232212bc0c7026a086c1a140d9843604d4063862d19ee0362128c26f03b618bc312862d04461b3410d80c70b2a449c884900705761ae4137859504ba00746db8ec709660e446c042238b6a086c09a80c704de16540ed8cf704ae401c15a8b750b2a09bc31280c7026a086c67b825704ba18b48038343002e0ad43178db701b2284419c921d0f2e0e6c6d4823e843704d4063859504de449c317862d03b613e410d85bd00f20944884825d1c6a36dc81d800f003a005c6fd8701072e088c50888530b9623ec1a0425184de08ce2ca82510b7904d6119813504af031c128c5cf245104d611985b5028618bc30c862d018e165413791270c4a1aec884900704ba38d46db903b0552003c00b8d831c0204d412880d917b629cc4c7917d19fe2552128c251131e45f48a7895484a31c045394135846616d431786190c5a1654137825d001e38048038625002e031c71a91092076360c15486bb224e04d44dd8251096e0c94380831c84a318bc30c862d0466031c1378e350b2a442481d90070b6a09740078e010d7604d44dd8625002e360c15480d9063a287a119c26f0466401c11ec2b513b108ce063859504de449c317862d046608f45088287050a125c27c83cf026e09440f780e101b2490c1498435079e132c2c48257131e2c2456e812312a9095e53982a9211e3ae4165853684a311640f7423d8c5a08f410d80d901c208cc063859504de449c31784970992132c1e7813704a2097c00e822307321d1c16282030e5a19a421e8a7284a30aa415a8251047e016421a813114e62b8c8be914f15e509462b184351ce237f453988b0847b08f431282370466031c31784b71f8e09bc316822f01ee232453982a9235d08f611e8233018e08dc2ca826f0b7a13e490c8c8e847b08cc31286470b2a09bc893861910b620747788da68467031c137862f0c4a18b430c859503b6176470e8f97142204643c9885b0d9a0f4477183a3046608ec11785708467176450880c71f2e09bc70e87930c5e165408c83d11dc60e8c30c86250f7a00548e8862d0b7a13e406c839a818f18bc31286c51dd6031c22985950d8a18943178eeb018e1b2c0ed82570c32112c2ec8a11104e20e40a2823b04de08f458a885d1d1204643cf83d0818f1b1412b859504de449c03c80c70e02066e14181ee818f1b1403c86250c5e3bac11d82570b2a09bc89381db018e427412f9249102a003c00e80170336327c119862f0c4a18b422686cd0bb23b24508423384660b120cdc62f0c4a18b430c8e55109e066c40183971bf5031e362807904ae09bc2ca8251018e31943aa8875193d031e13786c5057601e461886250c5e3bac11d82570b2a449c316861903b604dc3fa8e55109e08f41108e89018e0e5c6c047f58b2a09bc31786c5056a01e43168c9f06620e6c3eac77504f51e7e0638ee28d9716d422946c58d8a0b46317826f0c5a0384162859504be007410d80d90eea0e6c1688bcd136d1b1615a862d043618bc06c87750736095c13786250c3216540ed827b0b6a) (ReplayFast.packedGroup 6 0x9419e8e2f071214bc2a9802519e2090c0a8862d078e407c1d283a30606107402e905b01860aec42082c1082a322a02ec61d0c4e18c404980f90382113445787c50ffe04dc6f788df17f500961c48627207e19f40a8862d078e407c3188e2f0a7e12dc0d6851f228a301c0128f910746107402e80c11082002c061831704a208dc2ec8ba4804b302404d8fbb06a62d4c2aa80250c5644c44b641ad87121874121903f078e407c31882d906a60e9c22581ad0352363c238444b878e0e9c313901f0712023442080c301f20704234908908950d4e1a990b10582030a16cc3c707123e4489483a3108210748de82d8896f0e2425384c9078e0c6c5c58c611f2244a41d18841237a054c208841c894f14bc0e18552862b0c5422283188943173c42844998cae3bc41288a211bcd0ee61dc904b23b911ee327864b160111be1d585ab021a23da0c6c88f0c7a39c42b28deb0402063485344618da61adc13c90bb000a362222cc02b09d228ea1e0c5e30985011602280470d610bde26f84d10aa5081e11b822d040e14245e54207845a07b4103902305ee1324265855109ee07ac00a836519aa0b040618c61112625a21b6c58f06d90bde1e0822d040e408c16081ed03ae197431682b50c6218741658e89102247040d7800b126e424422c896b012a0bdc3c5837112d1116623082f708b1118616081dd03ae19742a584e50d520d146f48c61161a2b448ac893f01422a321e0c22d040e408c16081ed03ae197415a86310c3a10741658e892382002c49b83c108c2152c27283d50d5111862a98243203a176c20688008783107430e8631078225ac2e48ad2840f07b432e81e703d211842658d5b0ea207b40f481e708c2132c2a5865d13da0c6410381ed22b61fca103c2c10186456c31682b508b238dc103845119e511865e5861d03ae212c15a8403058219743248809050a20ec27b80ef01860cf422cc2c118c229748ac8b0c8837028c052898e880315dc438419f833e287a1f3c0791b260c0c8fc43d59bd20cf2156c5bf06790a4e4ce8b8d131d09862e788ef1bb9081e860827513d1066e5058a35122e31345154189806a44720c2c0a31fdd06061038cee824300c4090866a822f37a452d83aa815f02bc3bd8840818b031401f8193031e0f540d8900b238e37ec2668117056e09d489e8261033609d20adcd091b8a31d40418dd0825b192415690de818b030c07b80c502b62d6a062c15b018a360208bc03f022e06040c4812d23de0424078846e8303045c062815b0d2e354c77b8788822f056c062811702622abc34b89851aa5045e80584cd07960f442079053022e1c020adc03f1bf6387c7c08e210332056c061823b03021a5c1498d54830313441f340c5818a1264061803f018a0614062803f1c3e413c07c80f109a238846c781ef1bc6009c0468f8a82b704bc0c08ef902121c02062c0c507a6402c266815b064a303a0adc15b01e203e40578d8f1bde23c420040c5807e2c9c06180c5237a43f407880f901121ed4450859b1b1d0f9e07c80f1007e0ae40f785a904e90f56456818f0e1d0f4e198802905e6132417a800b062e0f0e2058d4e818344842b58701062a030406180db10810c7618e899717820efc56388d886f7357c9078482867f0f546e283d91ba10c9601f8ca085a31584630853305ea0bcc2308463001e13348b640ed819603b472f8f448523320c67a837d1a150a2e8bf905884d71854310864884bf45e4432420d845a47020e3cde90706070e2bc81c6834b00cc0178c38833f0b444cd4187846237a20abc1bd136504f66ba89b881df388c18c850b162101be6e18dcd07ce341a01ec03d028601bc11d800115321c24447406f858601ba069ca31004228ba037c2c1007a050c6ee8ef711ae01bc2f984290cae379c06982bb16b21fec4c18a0e80df3bdc16080e10fca00f40a18a990b9217cc21491570cae379c6ee80d3093237c460782bb08760ed48078e87105a37a4161905b11ae27dc62d914916b21d0439380ef04d234cc1bd806e81df06944f140e1807a050c54c85c90e72195c6f380d301c212646f88c0f02b610ec20d91551131038601e86570286377411782c30576038403c8be10be610a48ab87391bce034c1608ef701de34a414340ef91ae03bc5ac87fa81df27dc46b80ef1d1a282c38a854115c903be0778aa112a628fa077c55b0ab22d044e840e19dee00f40a186570fb200f40a185f281a7034c2a8854b007a050c48280d30a9e14fc01e814305823bdc0eb81db01de17b465882c311ae27dc2f9842910ad034e250803d028610ea01ec2c1064a04f4250803d017602cc05c80010ef6034c070863f0c8e3a4c063828b0af62e62070c2c1017602cc05c80d30942214446e8b9901c21d4a069c0010a9e20ec5cc8850807b0c9409e81571dee00f42ec80d31076152c2a881db00022194877815988a23542069c13d058600f42508e930c8e18fc271839a807b0c9409e82c3094200f406981a918b1034e0ac801d001a0b047f6919105760b0c250828f1a96031c12f859d217a08fc0e180d30786205201ec2c1064a3fb48c8813d02ae0b0c46484a1033e061c117820d03da431c135828f112a12843828597007909ae1608325027a0b0c0c3820d03da07a40e1919109423bdc0d690ef028a43d43bd8c8f08a620740209218841b)) (q (ReplayFast.packedGroup 6 0x2e3c4a340d381a60a4a074c41b1276029c49840d38836029c49940c9a29a392c3d7406180c2286c1388a0b145a0324519816d0449032651680c901d23bdc4ce80d308ee120451883610a7e026481f8b5b01d228d40308a1b136e09c4505899d0ca6245c06180a118ee313c2aa8063064e0cb428b81ef195228dc0f1849881a726dc1388a0b01d228d477b899d1dbe1bac069891701423bf2069cef7133a034c0a781c11461034e1388a0b01d228d477b899d1dbe1bac3558da50cb628b473989df01a610a47ec40d3800609c450580d316b61afc51b829913de176430f40d3800628bc1388a0b01d228d477b899d1dbe1bac37086e70e4e196c51680611fb207042278a3101a60c1c4f785f91ca901860748a3504e2282c0c68ef70cb6267476f86eb0d561b840cd81c900c2070425c8a2f146228b423b87c91d46277c15c89fe833726dc1388a0b01d228d40c68ef7133a3b7c3758da50192194c48b80c3145a0284355887f1dfa333c0d183f902e50636519818d146e03a451a8271141600f44ce8edf0dd61d141058a2c819309c450582df0b6e28b40648a33162e0892064c0c90c5e2d6a064c2df0b6e3bdc4ce8a3701d228d41388a0b0ca626dc14c89ef0b7616cc48b837b10fe328c0cd80c906be0ebc7de82ff85723a1216fc271141603a451a89df05be3bdc4ce8edf0dd61aac6d287e9145a3e8c518862f018e0b14771883d240214ec20a827a85bf09c45058a331f521bac3a282df031a286c0b687ec85bf09ec138c0e9146a08dc48b82c1133a26dc11689cf1e3e0ad44ff418d807a26740c68c11146628b424382371e52282a0c6c18d13fe18244ce865701d228d448b827105be06441b08633056a28c423b8a0b136e053c329928084e326742db8cf9026228b431782fe831b063413842ff922e26744db80c3014232242438cd914650b7e13889ff14660ad45058b59054710a42f94271807a26745198a2d090e0a8c0748a35136e3b5448b899d17f628b451987e9057e215450582711d5106360c8818d06c228c44ce8c111b3e245c0a680e9146a28b424082df13be0afc5058653250226da16fca2d133a098c5a58d8d02620b461338d0c831b18bc66c40e98472063407487f9059d089601e8ea9133906360c680e9146608942148b630861089607482ce831b03a45198a0b087a2d62074c0e90476245c11889b71dee328a074c0e90322223c16f40e983f628bc50d818d145603a42e789ef145a10b41d08231139d03a684081fb145e286c0c68a2b05fe08ec48b820d0462089458c863d0e3a26dc16890e501d106361128e6481d31a7407480a103190b4632f84431cca32f2112c7e90e1106462238c54831b3bdc4ce4145828a063411c820d162e28cc0c8803b1bf633cc5ac8bd883230644168814506810646106823905a205140c68b17136e09ec04c8f1d05ea3124179910d14363df4539800d099605f41d94145831a08e410689b7018a08c4168823b0132471c22681ef0c7a2f346538225084a0644422814523d244ea212cca7044a48042268425081e21140d381cd08e635fc15d9020884b3f2c43342cf94662d64505418d813219940c6857b0aaa083411c8231238e07bc0ee8e65047628dc48b89cf141617941678972831b199411c823105a208ec10680990af6223c25d849f1b6a157c0d480c309f2109421789b714e609ec0c6888085a3083411c82d11466282c58b8b5885a3026411882d12046017c1e98e65197e03bc8a2830a85a307bc01d8f6c841b0834168809908d617cc21480c5066e111c0f78ddd05720afc56a88b888d716dc106c2d1041a0cdc01d87ac841b0b44106842908d62804271840304723b0411b822d018e1ccc59b44e385a20834214846b140208dc116823903de138c00590371bf61a5c59b44e38cc614348e98c98841b11ac33185f31cfa48bc9158ec10b1e142c12e8017041911ae271846b05a2111c2148ec11466031c3998b5916ed11ae271851508d6354228ac8cd065511ae238846b1c3a09c2271c4e300823ed48458109233211c2271c69713bd0b46271910d05a235c21d9c20307650b46271910d07a6110c7be87390a2a0b4450d4515a21a1ce404c8d008a171ccc4ef44e3a21a17ca106c20d03dd137e74481ee899f110462a437b933a028448b420789ee18742bc85770462202c6694099813215e42bb84f704621bf4005803b03de21e4435409989ee0bcc26f8c55099e000427b8de9048614fc1038aed146a245c4db8a2b146602642ac80cd0ca20b046bb899c840f13dc10380770df9081e57e84cf09be40fc27b918d0c5a10742f98c552052090c2ed863100021e746f48341007a138c11f81ef040e3e4c1bd44e39cae3ef226fc631099e137c27b903f231a10742e680010f3a37fc6ee8de90486426437e880d001e1a5c55788c71711137e6f484f7099e00041e982430f8222440f782071732219a267c4f71bd2463473782370a7e18c45ad8099946a28ac505866f1465007e00f801d001a20d403c8098896f000c508429b942e279c14d8a5688e3349c5054469839a06ca225cef50261105632b8619078f16d46904353996e34e216ccdef17ce1b0a128c02b18a506960d28c51005632420dac657027219220d6c3930c620e520a8c143026103062e5922880bb393c36c81b4804b0e240e1867d1c5e) (ReplayFast.packedGroup 6 0x310c31f83810965042e214812f15760b7201cc11b03da10a40e3810b086a0d04020842917762aec8538be7086a3ac45a3813309960bb401c8e0f228a0d9a01cceb108522eec55d8f3d2046117c01c8e3c8267004c762410b8852010410590ab1d8a0d040998013021504ce855842903ae09241a0850f1d8a010462e8cb514a2408c099821f1f6d04ce0c98197072e10a462e8d7306b604ca105c1d7049210a4020820b0682108417a82dd18ba04ba105c4cb03ae0924214804100be04cc7318abb1e7a417c85384231c461fc431f8643087a385443984b308ee398c265804105da0c0c1b28adb191a2f345978b1d131e24ec5818b25068e082a099c4290216064c1408133056e213439d8bcc85030434095843082173cf40978e230fe20424085843d1b8208b423442498852010427c82730c5e16f42908fd3083e2eea0e3c42903ae0a8c6b683411cfa09cc2908ec1008204c43f783b31f6a0b6413f8193072e3edc1d28368823710a4020811b0c5a422c218411b84e6355c136827304c6426c29f81ed09d6220c6978d5318a60fac7f9834b0ce201b43c2877f09fa1b5c3ac82a118ee12f205ecd390492346c05e8429038e350c140826304da17cc67981ef053a35f413c829f02360c6c1918daf1bc227e214fcd7d04f215f426e810f0eaa30344fc429d885233cc1368263053e34ba140c521054e17846a783d90afe0a0422e875d0ede169a140c2a70a42353c1ec81c71aaa178405e850103a210a4191832f1a8a314c02a85211a9e15fc02090ad192a10c414e87051aa60a043b48d49012e348a153c0bd1aad071e05e8429213617cc67981c7054e148419f8d5d1a9e354c84f8d48854f426c131826d054e374414f8d7a854f09b4697826309ee355c28083eb0b023a3c1a5429d84da010415340bd9ada010413980bd0a420c6c68d8d2f1a9e09e41ff829d1a890a962748d54853b0ccc0f7426784e60542124cd390492099c6b68d5684cf1abc6a842499a7209241368304849334e42308d2f04ce178c4f48cb11a36099c2f189e909d61604124827907420c6c36a8c49053a0a9446a446184c6346c69785e3053f0e8413c86d5053d117e25984b50c7e46c21bac0a700c10bbe4738e00826b13dc7fa8c5281070cc417740118022020c83c8e048107004444880c5013231d461e8375026a31b2008d0990022355c6a7808319cd04d627b84a6802304d427b86fd0022003c32c85490aee2bbc41686070fbd04d627b86fd0022003c81f8a5b0c4e04d221ec1ef045e408a218c5f319e644644f440d78cae035a1f7d1c1004e00ec0f7426984d20fbc3ed42959326266414a8994885b181c882440d8c5e0e421f3c43714810f5642788188313062467140d78b1617c493c81b51d2500e606b81c91b46462401c8ace878f0c0c1a88f0c871f19141d190690f790e261c480c286232a14540847915050bde18180da85df102c18841d583aa34ba16bc50119350ace02a8d82855718541e34287885a0d0212ac8592351082e0a780a31fd2418435286350e56117a0fec7911f39056e3318de6827307f44039022823733cc1248d6e803f0be400bc01700f215442a5801f17c204e4482811b04d614240f7401f82b608dc00f415b8c62005c03c823b218e225c1178be10b2e07ba00fc0170a9615443188b5b00f2024c29f89b1041633dc1a08be107060e3c17790ef003e0a1c5dd815b183a0954758415b82b627640018e6e850f0bbc16b8e76841718c45ad80790476113410580d706060f54770420b8c622d6c226820b085226c429f815a8417187431380170a96154411d85d91c4630348c888ed083a1f7416282ab0565056e11d89f111b249641df40178c5a08ec17b8631048601e400b8cf10682154c6c983430a5e08bc80886fd1dde003c0f78e9907a232fa00bc23b05ee18c45ad824300f20f9c32b91571bce1ce400b852f22962034070815b0cae01e45f38286802f08ec17b83e70e72455c81f8079023613dc19e865700f2082c00b8287845e0a1a105c20b06290f9e218823b048618c45ad844d07ce01e40708131045e29ac2068a1320ee056e132815a881b18c45ad844d081a1072218c22f046e18c45ad844d058623b42ec831c85b70b6c65243cd802a30cc02c43ad8cae187442d8de715610c4e54c904b0be50c46188831309aa3a7a1d5c23b13a90e2e11b89d8863b08ec18e8866860b04347da4293860a23ca069c29301a605b20d6c2cb047d045e1b580c306e1036e3188b45075a06bc74c80db036206ac7dd80dd047e0b0415f8117035a3e8419e411781860f34132899d19f204c467640dd800213dc6f483ad0756045c3e080db0c8e1904177838b000203740138bd7168a17bc5dd844d1aa110be2ef818107ee2eda10ad10d1df60d820a5c50302960852216c0c50679095603c8eef21de017c0eb80d7060a136c12a8865003a3ba41298c1906a90cfe19f8bee8843007421044259fda20ba20ad15f07c1008e17284c500450f1e32b83c6854b0a9409843b382a23dba1d0c26708c10db6310836c86f700bc3e9432789d6315a183c2190b5d0b5e2e882d681c308ec070401989f245da00bc01700310b7e22387aa83b7076c2d4429985a6389a142c643106109c618d8dfc844b154463c420b80aa2f22089c1130f89066e3488285025906365f28be682db))) (q (q (ReplayFast.packedGroup 6 0x197c44440d98462024417090e3012a0c6c91b857b0cce19947e280ed179a48040f683291c8a0e5406c8d5081db0244076809506360b8487192370af619947e28055192a00cc11d8573065235546a88f6b19ce055c63d8d230ae631fc291823b2216492a0abc3e507861122076c0951559024604a8c950502466c69c8095111e024419b8ff70472499c075409185020a1414683451a7200ec04a888f00c608c411d8001210208e40758333135a242c464899702ae20fc07680910f3226e2146c09516be3252142c2810462025464a8bcd24022d7a140c095111e08c42b98c95050248040f68d1b03a214043d08d39028a35546a484e905aa020429290a30eae1c1c35a8e610afa115411c82850af63f1433280eb06660cdc47f8d50850b190413e888905da03aa140c0950ae632546918d551bb2080e28081f583da346a0efc38f040d07061fd84f30642358c85a419d828203ac4e689b5039628a401e82b9141227f40ce899b0bce3c7c3008b59122a288c0e08a24839703ac513419d9412289c0ce89fc828321cc0f0822f028207bc1e488b6828321cc0f081cb045e077c0f7912d00763fb40a0804f0c8e092c7de84f10405077e43981e1184233f4439824d143e113c3aa83d6839721cc0f0822f1b39070e4e6887319fa12947e38b59141103ae50481cb143608c44e681c3047624540ef864d144a3f1c14080ea83bf08ec48a81bd0396286c4398231139a025413b8e65143a26d42ae8095047615cc0528f390d2a393c3898503183e0774026850503be1adc3ab81ef20ae1b6c82341cb8476072c48a89b5014207d479b899a83eb28240e18a251f8e2d620e5ca09191e025411d8873122a07d41188e65139a287444790eb019615744da86950d36393c0e585031db20774327828d04962ed20fac23b122a070c3268a251f8e03ac11889cc838702540fa823b141224544398cfd139a30340ee8e23012a1ea458a8429143a35d461f86cf068a1d1434d87ed21d6289404d830b0386286c140c0a51369070e2478396832f121c652416389fe14046b5413781460e7a04ac54f02c602540e1924c812b18b404a81630a9a153c8168137032e08ec2a79056832f02542f98cf3032e058c11d828106722c4c4b8854f1802029464a42818502153c04c428182c6025427b836b1b690256318803d047620ac09b85790aee153c6f2809506e201820cbc13702c6065c6f290e2832f058c2c484f706360be409bc13702c60c6c0cb8c6084ff0cbc1918c66826f153c13f81630aee15e409b8341032d04de008858f03de238430a8e88812b02548429073026e0074233419b84c61a5c88c810d033509fe0b1833d12de08e4439857710f207ba111c263118a1cca103c3350c921044159416382c6158c10381ef10f209fa103c1630ac61534103823b0002015419a85390e12436c288844e82c7081c2a783d30cb208ec000816303de015419a87091ed61ef460d90830c36185420584191949058e103854d0f66436c0b1420784760004103828106661964384862d0c3a18c442d82230aee10046d582da8503081c02a923704760004142841c840f08c410381ef1de20a0423f4207868607bc2a7823b0002081a140cdb10ac6105c20e427f8462408a136c2211a4901061988040849313dc009865b049231548c682430aa640fc19b90990a5a0b7c06e875103dd09260098efa838f218c0bfc62d04ea03740bf80bd086105fe316827502fe13dc2a581c713d21f5c48241c7838e18c45ad80dd0c5a09d42ee843108a2388c1c541c781ba065c804862d04ea05fc27b8001007a071c2a5890513d245640fc85170417254441089c2838f037477d41978a9e3bea06ec197002e000431684f7038e0cdc00883310a9603741058b2d1ad207ba105c017038e18b40088013000213dc2a589050899071e31682750861065e31682750a9e0044218417f82fe18b4860417f85c2042c431417d814629f20a8c3db07b23432099c0e300da1a246738d570df610aa097ce4500c104ae1968c52823746fc51f402f805e0ba2018c031188e00ac6404031805a00c461d410f84ea05f442f87b08213194c23d8b02817b4434008405388822d1a020c33303de014c2878eb11c1e07aa01ccd39017a042c01c8d5111ea42ac26480411892046c095819702fe062c65c8de305860c147da91ef0212087c7c8810f03d504ae85584c90082312479e8be70262429c47e81eb043e08b48c480130399046e0f690ab099201041178df91be6046c5f38131214e23f40f5411b98623bbc0208df903ae062c2a38db90256043e8cc812e821734e405e810b02362ba400b84f7021e0cc40eb8041026614840988fb504fe11bc0c58fb7043e375a099cae9021e0cc418d826d1aae05446918531026505460ea88831a8a35242f182d309fe13ac2948f88823734e405e810b021e355c08d826d03aa043c19883370636350c4418d4518a635542f1832705a613fc7c48757205e148c69181339cfe1cec15b90a682370cc408d812f8a4204c47da903702123edc3dd8fcb084e18fc321821f2381046e0878ebf0875043e139815104e613e40eb897f1d820cc419b804100261e8a085cd39017a00e46a8405380a6017c1a040398bce00e4085831b1ada0a8a085c039063635b421481d700820bd416e843502162aec08784210846) (ReplayFast.packedGroup 6 0x7b468d8c8f0bba0b5c1b58261156d016e01e8130803f2f34900812e802b08ec4e1801501ee325400f805b14a6198405a8fbf14de0dd44d440b58476005400f805b14a607ec5248a4101f603cc4d28a4f076e353a02dc23b046e285c00a8079144e0f9c5ac401580b6005400f8429185a08ec51383e714a5016e00f8015085208bc1a081ef1cfa48bc3ff9022802b007c2ee80e318a6005418d84bd0ebe19ec03640158476270c00a805b179a314c00f80b5065a34e44758df7087502d611d8a2680b72f846a8823b002e016c8a18a2680b7005c00f84f7017a18b42a58904802b08bc00f80151766170c02d80af8b82354202dc22f002a03c407c81ef015e016c42240af845e007c32b850c802b08bc9008093003e038c64a8c5304a2354400a91571cde07bc15286871a8a01c602f850f062900560498c951aa208bc158825118a630c400f80e30b8207bc29a82a50d0e0ac41009165002a46648e990230b8236b200fc237003e02d411d89c305360efc03880af0396039417c822f179a48040ec8c3118462e8c60d81ce81cb03dc70d803f1bb62f8405884251092191c2eb844f1896008a057c07105c208ec1df829b003e08bc05a87a503ae042c07280f901e200fc05790fd01ce09d4125824f03b5039e0eb80f101f209bc0738289096d039e422860281cb01e4038823b13861e94170822f003e0a6c1df81e702162ffc0eb80b501c6314c5e68c3124020a943438c231746039413780ef1a8901c669c823b077e007c4e180710396039c0f6812a81cf08bc60681ef01ee438c5e69201147101c603c81ef003e355411d89c30aea10a403c833d077e079c0eb8cdb1a7208bc1d5829b003e02d40388c95179a30c41be920118462e8c1ca8cc1059d01c603c833d045e03c4038823b1386348c0f982b9140901c604581391b22337200fc017016a08ec14d83bf0396000c0388de91cde306c00f81ce80e308ec00b83bf03960a6c001914301ce438c0f6807500e2136481f8c1b049a0d5205ac4c9016a005c27b80e784760efc0e590e3228646ec80c40b5899608ec11780b503fe0ae414d40b58476270c26884cd179a03e407880e705360efc05a8a41110e03ac072904f09f2459c3aa8af51a7103ae1768a4a81cf08ec07b84c903de072c14d83bf03ce039427c916702a5039611d8d570bc6295a05ac0b5015d020e11b807b833a323a032c0172011014e0298ff7063d014e53983230bf5013691d83e307f6341201ac0010f6a3bcc848402384fe31ca004c0ff012a0a942b98023192a08c40048c53005600d469c804d0636073c1978d5107a60dac0298d4901021494032807b0ec6150a03dc3d306d61c1c1a6839d1b62020c43b8d1b1a9e0aa402481071a5d019607f80531a9214940118c9501020b540048c53009a0cbc6a88095039e00d469c83d306d600e4673802b04620a942b98bcd1a4638b43498e2503a61d8c03280e702d2048435e870722f6274473c834f069a040408190270dbe38e2029c023001201340e780351a72314c1978d5107a60dac01c8ce7192a00ac11880ff012a0a942b98381240218e45e6828b1a45013601a803919ce34e4011800918a603ac01a8d39004632540048c53005603fc04a82a50ae605143648d1b009a146c6ec875b1a461d9c2498d490a4a150a026c035004600246298573192a00ac04a82a50d92346c69c8231047613fc27e8d4500f608e402f83310e1a35442f38a1913ae330c4908f3701ca1ee452a4035804600246298c9501fe0254152857305c2466c196873106f615143798d1b1a461d6482384bd092608e46a285e7072a01ec02f8d5100a60b3a011c02319ce025411d90b30072309404682e1032a0e42011c023047600d42638d38806b03d401181570ae600d4119836b009908ce11d911481eb08cc07a8d388467008c11d84c681eb025417080f506d60f140468659147903d62b98157023a2ffc26080fe809b07b40264023804634e401a80ff0436055c07f85730981008e6a98023012a13e407a859304fa44ea07acd5301fe08ec1928d4906e614940ab8095054a15cc6a785430ec61d9438f87590e6a4172011c15701fe0254152823b0ae6355c0118d39064a352429283730466150c6a780f50ec5008e6ab811d006a1a5c01142338a4a0dcc17285431a721d943ac9047214612f46a28d1b0bc212b46a8415781fe0254152863d047615cc18d81570466314c8a1832d065e0c9401c8d511a92339c1e988eb1bee14941b58d531aae150c3b1871f0c76353c20590a9099a2032119c157063638a20abc31b012a18f487181cf1a8a0c8c6a880c51fee23ac85e40ff812a3552076c2e1007103ae08e836b192a00ac04a82a5046215cc36480eb0ebe1a8433d904900d601b400280a3024a346c6a282630d2e1ccc81183d309f208ca075c36b012a0a942b984bd208e35142f383d31aa1036627c8496812318bc3ba407b812a08e46d88fc901d5013690a8d1a8013024406c8d39007200ec0f6807b1a36002411d8dec8013025415280ed0a02025466485730a321d5c3b08d550e0e14040e88231012a2f34900831b192a2d7c6a28d4905a6013404085251cc2002422a83bd01fe0bbc6a740ed8636178c7998d5680f7024406c831b012a223c69c823b007603b47f6807a81db025444780d91a7203b411c899681db)) (q (ReplayFast.packedGroup 6 0x322a100c003240907fe001891083f7000441c41eb80061c0a0edc00322290766001910a83af000441141cf8006330a0e6c001102d072e000880e8187000c06141c9800608fa0d2c0030399068e00189188343000c48f41958006252a0bcc003128105a6001894282bb000c4a241598006253a0abc003121d009e000802682a7000c48541458006256a09fc00109c904f6001893c8273000c4be41358006257a099c003131504be001897a8257000c495412980062602090c00312ad04560018988821f000c4b2410b800625e2083c00312910406001895081ff000c4b840fb8006243207cc003128d03de001892281eb000c48e40f380062482078c003124903ae001892e81cf000c48440e5800624c2071c00313190386001891281ab000c4b140cf8006259a05cc003125102de001895c8163000c4c340ab80062532054c00312350006001800080eb09e4909406d8012289a02fd2010f0d016e6b88452806704fc507402f8b06161c3a7401784c6016a00ac29107f6374a001c00303de08bc02f8e471a72038c07080a9002e413c03a803300da1a2437d802f17a200544da8133067a0d0c6328af4802b038402f8e47000608bc0f78015002f03e40788d3906d602c405b80170636438c2878df31ae604543a6401781c6167c0194015800607bc11b822f00be005411d8061237a15046aa8017207e07ac03a826100f502a6070800303de077411b822f00be391c69c8c95034a02a40558f1b159e01845a8876c8157017c00181ef0156038411b822f1a7200544d880b9139628542ad885715220fa450740b980be000c0f780ab01c208bc00a80b91b2e2642055cc951a720df4055806081730054329800300be069464a81ef045e34e405381b91dbe01843758f1b0e8a02ac6cb8f0513a6155c67484ae815714fc53a8493072902a600a80e3135a26cc4c780830ab63c9476e837d01563dc4371407980f21a5a041ce11131d0206098869680cb00f44d8405f845e03b4040805f192a01944d68bcd0c62020c6a980b91321019602f8c950102000c0f781dd046e03b400a80650a7e18c40418d530152266405cc17119cd02a632985850342365a032cbcd19ce26cc01e8c95002a000c4c780651dbe27043718acf1c9e04f2032c1711e51017e117806500be019e01e90fc80cb01946aa89ad002a150401e806113220e3478d8d5313a6121c113405f81f2019401f809b000607bc0ee8be101da00542ad80a90dd61b8c3558e4f1aea084c10b81a10346033c03389b91cde47c401e86410c8a017c4c7817908ee12e43da89c108fa26fa033c00317fe00540718c5300ce1a043838d550a8229a46a440a9802a156c032803f010208dc00181ef01721b3c72787450ee202a205cc0150ab603e407881dd1aea085c0d080b909ce3b7450689fb1cde47c40ae8d551ae6150405880608173005476e89b2815308dc00a80a9136600f476f898e815308dc00a80a901aa3b7436e806101723c6c4d840d5807a2662054c08101f208dc00181ef045e00540b38edf0152378c06a8a190c96179c2578d51142a3c6c06240d58cae14342db80c70f0d02a645f8d5316b62854049c487141d020600181ef03ba08dc11780ed002a07c4049849301ca156c10986cf1c9e1d1438d86e301aa000c5ff80e719ce355464a801501c635245af808100c20e5c23b80eb01523b7c3d78f1b142903ae345868d0e0e17dc094845b183d039e0018c5281cb000c0f78493046e08bc07689cb01ca30c47778c9518a60ac4049801501ce0cbc28b8b5913ae274c33081c90fc2395440840e780062ffc071806d0d0a1a3c67380e31a922d7c040806101523c6c0b88f2913a5039600181ef045e035601f80f101f2022c857900109a60abc3a6408380060194318889480f3031c39940758006450a00fc6611135000e03c8063000600cc00f80750be604d48719239153101d600f807900ea32bc00f8063006603dc041800300f2438c91c80d507262d3413540d58c62007e031803301ee020c0018079003e0354072839b21c648e45a683ce81cb01e47fe801e81ab3ff41ca401f80f2000c00f83128107020c03c806300663df487140838476000c03c9239108e03dc04180790006035491c8e030ee903561e9900d09f217ca041c00300f248e4106812f1a9a000c04180b5885248a2041c2371172007e00f800303f60724363866100f2020c871923916ba0f3c2f7401f80c600ca001c06300062d4401980f7045e02d406a8d39003e26dc17189ba81ab3c6c001c1ed01c202d403c823701ee08bc0728997093a0e2c18e800301aa089452140e580f2303406acfc702b102d606a80b5010601e40f68c0d1f8e354206ac23701ee00ec03c89d9132e08bc65782e100722f347fe810e816b0354041c0791e363df2019cc5300f200cc11b822f03da03dc17080390076020c05a80e511a616e47fb8de5021e2f32072c079181a173c44486611ffa01e420240b580f226d2041cc5300f2020a019c0b518a601e407b8c951a7207b411782370066234c43980e50bba0b5c68d40b5816a314c69c807901ee325401980e706d607b411b8d1b05ae17740ce40e79a7201e407b8c95045e08dc03080e5802a0df44da80a701ce03941618bb081cf039c1618a7081cf365c072c2c3152502d6629823700f203dc1a98d390476) (ReplayFast.packedGroup 6 0xd545e88d3915e2354c4ba83c11aad044e08b810d038e020431881f9022e071c2a580810c4e18b41198207012a325408b81c70c4e083c0e481130695083e15a822d0645081e16581a483f332540fc854b01d202547368f69088e06a41a5831511b5071e04a801105f23bdc107410d822e18b434b8039021a0204318861d0c4e02540e2854b067e191c6b3803d17a232546ab8d531a3613cc1fa908d0de61d6467d418b8596062c0d241c5812a00448c68e6d0972066c0d58c050391020608b862d012a154400882f91dee325404080d2831b02540e3417f8186083a08bc18d22b6045c0bf80e910fa113a0bfc18d0cc218c425c81c5026205fc0d491991cda18b41a4811711a6438c6d8908303dd071e4f481c70a2e0cbc56e41c793862a1c5c08101172a193c622418d8c5a071c08b818c838f045c6d89119038e438c0748429012a14fc513815d170a29345c14117822e03a4103844119ba0b841104207822e08c40088207036b455c39c81b48463045c1039119166a27a2110c03902fd081e10380950c2a13d4074831d0c4209b41b641178c5a045a103c4f501d2025418e88ee822f0c6c6978d570cea346a074c62d0862045c074825d099a136c26a91f3040e162c1184207822e03a411e8258831b016c0f7410b812a090a074cc55002203a42f98615245e06d2074c0e9021a042a08bcc550022045c0c685510a9604fc0f488db022210220c6c11718aa004426a8595059e0b04098810a822f025462a81c9002200f4089c2c504a618242a8854b0476189c8b9813e81d313d47d240d7831a0bba02dc09501d2072415f83750022016c318862d01ae042e34b8c3481d3016c14681d901d200dc0f680110c6218b406b822d17e63254679810b0c8e2e8401e82ab21c60dec7f6834a8217016c1168627002218743168cf3006e325431880d70a96154412589c5007a0d32074c61d0c4e00442a585511d7221847d6821d186608b4112824b0576069439740bd840e438a04cc32115b9004604c801100b718b402d407797ce0bba008c62d002201dc05e82630d2e422c88c40bd802202f47d88c95007a025400886310c3a026419a80bd0cee090c0f680d3057e0ae40e481a505ae17ac44c840f142502f6318809900223794021c061007a045a008c62d0086107431f8095207e026400880bd01d2072416c89a10216044a107c0d31929044e04a81c90c6206b415f81131959042e6ee81af035636e40f740e9845a025417480990086107431f80bd1bba00f40d28113012a10a4318806101d228fc520803316b2194415c8b29175248fc54b40e9813200441ee40bd8132004405e8043083a190c31f8095048603a416081c905d238547de82ac81d3042c0748c94821707bc04a80bd01320044021841d0c7e090c08581c9057e034c021819a821707bc321863f03c20ab2021c0bd012a296c323852b03de35a45a48347056a1cec15f82cb0442042c0748243067a33541d4853700862272085c09505820d1c0f740e9804a02f404a80c3058207240f7821f0dde0264062820f050e383c17840bd81ba325404c80bd228600f413f4099812a40fc06e862d0132132c1c58c9519e600f4052c0e9133a2c74050810a813318b42f980dd013202542a9852f0c5a32540528631207e0b741a18cf30672015403b82a31aa600f424140a5812a154c297918d207e090c67980a521c609c45c58c4b1c1e07b460681c9056a0afc12d8430814b300458980a501fd037601e80c281334044318862d05c200e404c809509ee3bec37e80dd001e1a5c1218de9081217cc4de81c91776297c67e88c685570adc58941638aa20aac16d40318ed61d9437c87590a3a13fc0b1803105cd0d660b2846306b101360268d38874b059c17643a1819619e21cece4520721dd21cacef7018506262ea818885e3210417887770631000e0018b2a8713000c1c4420b8006082a01ac0030069000600083ee871f000456b438b80021e3a1c0c00107a90df60018f0285ef000c17b4255800209521bdc0032259035e00080d6855700041554375800636f206dc00301b507e600181f886cb00046b041178006045a0fec00303f906b600181ac836b00040da40e9800603a20b6c00302d9034e00180d286b7000c55e435580063a4201bc003006d095e0018256869b000c5c3434b80062e6a1a3c0030c090cfe0008c168663000c5b5432f80062be2196c00116f10ca60018672864f000c49c4325800223e2191c0030fc50c860018aa28527000414941b7800606da18fc003098d0c76000897e862b000c5cc43138006258217cc0030f050bbe0018f9c85db000c8e642e98006371a172c0031bd90b7e0008dd485bb00043ce42db800224120f1c00303c50b66001886e85af000c47142d3800624d2112c00104490b3e00088d0856f000c55342b180021b42153c00312b10a8e00087b485430004392429f80022f8a14ec00119c10a6e0018ccc851b000c5ed428b800627d2144c00309150a160008b2c8503000c3c6427f8006297213cc003196509be0018be884d7000c4bb4261800624b2107c003041d09460008474849f000c662424d80064242125c001101108fe00087de8477000441d4237800642ca119c0010f3508c60008722845f000c37a4227800221620b0c00102c1085e000885284270004427420d8006)))) (q (q (q (ReplayFast.packedGroup 6 0x3c7c59e4021885209bc254873f0e861a9c34c8993135e05d40ab400b888a10a4000803d1bba00bc005803300ca235c2548b590e821cfc0b48b7b14f62d9c39386a70b8e04ec203802102f605dc1da8b7d014605246ac8470805f004400ec00108ee10ea005c11b16b24352000c031003a027491580b1003a16dc018809d0c5e000430382b52456099c4f985b10b6a050c32b88cd0bea07bc09c82cb045a3bc4179858904460262000c01d013a48ac32b802f1e66002c006800f1cfa08b4000402f84ce0274317802f119a317c706409d993200746d089f30b6a16c41af85b70286099c214802f00c6339a00ec61913e616c42da801d013a1702011c01305e500763178fd3013e00740188023119a3ac40f74023818e027c13380310b6e0d04011873313b9027e4f985b10b6a17a4508809d86be072200ec2131932084c13380310c5e16c42da85b70286195c73e8e55028e192410b80c11caa027400e881f03dd007600e81a50c92085c00880df05260df46fd886d03661e9c718835d04ca177c8be88c11a29027600e80111e664334005800f0a7a3854000401d801a00746fd82a11e65018e8be9233237e08bc8ec86108063018c64c85b7028604c431785b50b6207ec13e835f00c600bc01881c9021a031c7fb82b5235e02740618775085e1ccc56f409d873609e41268254806316dc0a181310c5e16d42d881fb021a19140318ff70bd2195c01881d921c6067c87f8ba7073606046c240638c5e16dc06388cd005e050c82681310e660c046a840318cae216c8839239022900be30c8657005e39542db8032805f283c0d189a1028600bc04e81b70b6e04c42da85b103f6043413e8a4106be2744065809f030a2744520865305921b8c72785550a06077473580cb0dd61a6c23b85dd00c2004c6cb8fef0cfe21fc274809b02e2018c8c183990a0e1edc018409f813a16d42d881fb005e09f452089a102862acc1458c4d18d60dfc552925300c102763238a3f141e02d45ac402f941e04ac2d885b506be09f452089d103f616dc0a181b91dbe1bac37186ab1c9e00bc0978f4103e208bc0bb8ea7018e05246c58120805f04ac2d885b504fa29041af8edf0dd627440fd8555026a168c0178efd01422c7a017cedf0dc6393c73581d30a06032c0dc86eb0d56047c38d869b0dda194c38c8c4d0f2a3b3c8678a650a4e027c04e82d501b60a640a585c50bfa0914017858c825726842d885b504fa29040fd814302562a5c559828b037a3b4432982c9189a31ac55c86eb154a1c6c9298ecf06ee018209cc5cd23ce085a09ac5b713c1045e2a58162822b16d41c0411384920042087d15b002104260c88010820b3bdc00840fd899e004206dc1d108b103562df8648817f0c6c29940958ba60a7a041cc55002101ce0518c951e3a34e202dcd3914c60f8c63840118c3a189c008854b0aa2016c11f80bf01060b0c04a81c90ade00442a8854b017e020c02d8285012a072406a82db00b600442a58551010602fc421809500e60efa06ac6210c2a45cc1b240bf857e020e008805b010602540e4810d0ade0892041c01100b6152c2a8810d017e0c3409f808301d203542d8845281ab004402d810d0a96020c2a880bf061a072c187865d05be03a42058631074641dc1d482c1027e104c14282b50b420b2c89e81b302ca00340448cb8817f016c04a810d1f760724316865d1bce004402d81130107152c2a882850c62043407480950606339431681c905ee0f1c15a82c11afe1074165808319a20c945a180fc816307bc1168bd280b700442a8805b0c5a152c0c54083812a0e9c1d480da80b71874313805b0022025407482bf0572072406f856f01060ec41e68d82810702540e4856f01be0ebc10683830ae901ce29f81ff11b20d2c7af89f080b70044086805b012a0afc15c82c3065a26c404189c300e62fc45fc810f17ea2fac5d58a9d08fa10cc05f407380b6025403982c90dd61d1406a80b1012a2b344028ac081ab0b24375874500b602540588ac88107004408682bf05860cb4041805b020a03540848135152a2f7423e8ed48213016c29f8559113e2a4206ac53f17ee2a6c5ef80d50c9615640668716820b004408682bf05860cb4041805b0a7e194c76e86eb0dc61ba435586d90ee604147e7810d05860ae455a8bb90272309c0a680a11c7205cc120811d1805041629f866f020a2d62041c05b012a14fc4c78083021204543bc8edd0ab21bac59092571645045629f8aff15f62bdc581843324b102c608b80b10e96045208bc0a110fe033461487fd185501ce3278655186d016e02d8011012a18b4303854b0aa2189c16d8117057e0724773818d02c23ac442d831900e607ba0b0c3390682061c01d807302c21f9a0c6c0110c5a152c2a8818b85b6113208bc44d01d1016e02d80110c5a152c2a882bf05b61124074405b802215442a5862d05b602540e4805b03de0ba47788315068e07941d8841d027e04342cc8c0300724384439411388a603a2086c1170c5a189c30e86310102043418d81130d2e0714182844b00b6062c630885b183647241b74113821a0c6c3188627022e18b404a81c7022639b41248ef5031a0eb48714113821a0c6c02d8117038e152c040861d0c4e044c7a184df027d044e04a810d0636045c0e3805b0a96191c4f5410d807a0434318862d0226) (ReplayFast.packedGroup 6 0x2c0a024c02519e617cc0248ce7133e355a024c0251aa100e606d80a101c50096012836b066a0cdc18d8d39000e35141a98e4709fe326c59a805503e9009606e8335066e006c01c802500c100e655b89b680630b04061402586d600945e68fb103b634da012c36b0cee39140458e2a803f00b41c8808d003e136c2d9859306d221a42c882c4803f00b419e8001013a0d7c2de80c705861864312824d01de035200dc10f013a006c084801f1c1e025c0128c95020a0d2a00fc1130036042407e809d19ba007c03080390c6200c201cc00703dd00c61c9852f192a043408282b90aa22d5c04a834a803f03f41b580310c62042c0248370803718b4041801b013a00443188627022612e40d58039003e012c02c834900f5012e04e801b0106044c08286310022189c25c81ab0072007c29f8fbb02ba012c1b582810131012e04e8fbb021a006c04181130c62004431384b9035600e400f819d022e286a01cc09d03da325c5f9822b21c604341088140803f0044871805908160d2402d80688037020c04e8e150022006c330809d0c5a14c40ec80d7003e08cc69d8fbb0101006e04e8e1503b230cc154862d089e035c69d887c800f00dc00383351a8a006c0168e471a720c6c02581ed1a36015431680391aa9015627f8c9b05ce1bc433686b70d0601d490983fd1a5e09dc14b86bb19ce1b946a781192089001e6a8805519ce179c0034055a16e006a025c8f515e100e6317821a800f04740038d3915e20fc465d84ed0dee1bcc3948759009600e47fd8d4480970c24008403980aa012c6a980071a720fc465d8e4700ce0f1401c4067977e1384113404b800e34e41f88cbb0852020c6aa83790071001e00d9011005a404c6aa82a51aa2354c1f6804b1ffa354c6a48d5106360ccc6a28baf0eae19b40038d4f0b26019c1fe8d6518bd019e34181f4800f0dcc003404ba222006e0258d3900ce23d46ab804b1a72062c6a885e119ce0fcc2758d49006e0ccc6a28baf0eae1d7438f876f202a34bc18f8d530c7612fc6a782630035012e170804b0636438c02a9194809723d46738d5707f62cd45788697098500e61018bd4805b062c7fb802d05c200e45ff402d81da062c6fb831b007e249c7fb80c5070a339c6a48c531a8a0b5402580c703aa34bc0818733005a01f411a418d85822f420c5cd5705c200e4062838d1aa6339c1fc80c5070a0dac7048d490a4a062c6a7863b08ae1c843858737069e123403ec07d0749062e0628e09070a00fc0f583f9030a352429282d509de004c3f3830b2182075444180210b5a1df435a8513185e0b0c4f441259c1e0272060c0c70f0e16cc060402d805a049434f903482df34e46738c531a8a07046ab416b8cb610520a5c49b199501ae0a588d917823b540ff40498c3a2262022c7310df61a240b7816b0b3e0114035404780922f3a015c6510e961d0c3b986990e7a1b647278749029e11f40df80cb07422f3c735926b015a3fc4023850109d200aa018c105018500260048030812f002404b40038012000a089c0090225061e004820a830b00245204181801206b20bec009105105ee004834682ef0024198417580120ca20b9c009161505c6004831482d3002417441638012078a0b0c00905b1057600482d282b3002459841578012299a0a5c009077d052600481a0828f0024543414380122dca09fc009140904ee0048bc48273002459f41378012275209ac00914ad04be0048a528203002408040eb801203aa095c00917f1048600489a8823f00245b240e38012038a08dc009149d04560048c3681bf002450b40db80122b32060c1cb0a7a04fa05bcd6d0945002e131800b00c9028e00080a2816b030c42084131a8d02c609b820080ff05f40ae4049809200ae293807f005601ac11a86810d7a1ad412381f68147042473e8d00813f000401085f2812f15bc06f81e11f7a383c106809711d2239470a409d80120722039c0010cae44aa031c41b06d60262026c009138500ce00085f30066098c005809d007a030c03980608067018c030803d0002377418d8033009a0a52031c063013b126c00081b5087502660618c9480e7106c64a40638636018c032c0010be5018e0008d70809b0b8c039402f8002195c0428060804310a401e800b004200bc0268a7b16b22a12026c6570022000401e83e108ee26c40268ddd11ad01362548f290e8605a434c80a11c860cea017c021001600f42148011000208e415a843b08ee08b40178b3d150a05645b88f1f173d00be0008657006206ec01784a902f204f439e89a303e61b640698f01010a02aa018c0f7150e4764536402f81423b544d18b728043002c214803d00222b8445e898f000208e415a89c315b210ec328814d08ee45f4356400b877210a4008800b057e0b0c0178031004211dc1898009148228fc5ac8ed5152d00c6005802f05720b0c15f84450852004400086571bba00848ab873908ee00c40428aab00ca018c0008657192a24045e8804c80cb01945448a8f15861acc55f406596b2260a031c0a105123ca407040318022008423b802f05860afc21480c3192a0984135899d1e52028405b402f80120afc2148011004211dc4e18065138212a432887490dda0b244d94021800210ea005c0010016004421d84770472268416082c7085208b40318021150a05641dd8b9f15c2)) (q (ReplayFast.packedGroup 6 0x1e043a186990052012601e812080530054001812f037e02847948f390052037a017c015000604bc0df8011030a000432b80331e52046c06f82c1056a0afc090813f001204c40be82d11b1900a61168136804700f40318015800603d401180e11e520054054803d01ce11f400180f48047068c00180f5029200f40738651002a02a43a5873f0d4e11f40a782a71ce6007e15f8008802b000c0a9803d01ce052407a801500c21bfc2ff855b003e038200ac6070346005407a8011007a039c03982bf01e629dc07040158c0e002407a801102a600f40738149034608bc098801501e601cc03080c32249007e11680fa8033005421c82630bba00f41cf812101ce263c8ec822d132100562d2826302ce048c24381311a1a098c0918167026218bc684400980060022009c2c1131d00264d789e5002a1944004816700260b3400882b5003e008c0148179029a012407c835100663bb42168085092a00bc83b815f00320d6404d923d0329012600982b5005205e400a800902ce279414d80c8805f2794008803313d210e40ca40298026005400482c713ca024c76a402380260ad44f280150ca20024017817901560534300874b0e7a1b647978028803f004c15a801500122794011822d003d00be76a84871b29007e017801f020d00be328802f01423b540668f6108fa1a545b7805d167500be0bc80ab027a1d2c068805d0e79008e00982b500120b34008802301360284053816d020e05e40198085092a016409e815718d20d147a8402380260ad40048023020e05e402c813d01a201740f986c10411008e4f2801500123b5424380230e861a647b08b908047279400480151daa1224008802f13d2179c68f401f96da3c7c59c401580122794009822d027204040658167030e06ec79c8695056a01740a140098012004c16081468013004c01180130582004c15a8a790012007c541400980260ad453c80490012034c78b80148013181c0098009059a00441a88085092a00cc23680190721016611680128093004c4f281bf004500a6116813c8013004c0048023858203da004c023005229fc4f281470ab206fc32880cd0f7e267400982cd00220024019c0010109002600989e5006608b4004403393d2279421c8a8080530b04009402380260b0400982b5028e2a0c53c801f82aa00561168a6c802727944ed86551f521bac3a2869b007a0b147948013002a0c443a580ab1b9e2e4a00ac9e513b63ca423b8fa90dd61c6c7718345002a121c0ca80a102ed005607b81471d9e29fa009c9e513b600f479484771f521bac3a282c500263b940bf401393ca276c32a83110e96121c5cb400f87ae41141344003801e004c24d801b07360e440468f69034e3bdc8af800302d643fc06387871c2a017a007c00f1fa618bc001801f1956007c00780031dee04c48a28015061630d409890c0803f003c032401580de04c40a88b611a09003e0018ef7026200cc030801f004634e4007860d0131003e0118061003e0054048800f005201240018ef7209e48c46328e5d050e323a00ac02300063bdc098803300c2007c06180151a71008e00780031dee04c40148061003e00b464a802300b20c2c00c83cb2182110403f405980063bdc0988033198e00a40168c9500c218bc0018ef71cda02c2011c0030cb612441b084b905fa13e400c81a7071d003e019806100920c6c1718d3900460bd41e984cd001e02fc10a83d080670e5477b8327192900a6030801f00063bdc223802900b2030c4d0813100ce00cc117829080cf04c40cf829080b300a40018ef70262007c00083610886018406180588053000c77b8131003e00041b08443088e012401483d3079602fc0cf8d0480b31dd472284b100b20e744d284db18dd01663e1860d1a71012602c80251fa6000c77b81310c5e012202cc0031dee3b2c02c8e6300ca3254058827a80b33bdc32d801f00b2124400181fd00ce052c6734067a38e07640fe8ecb1c8a0a441b1836708ca067c2b380bc80b3196c25c81a91cda0a3477b80031d96007c02c843b1d26432c096828f13b10166000910d0fa9007e02c801f000603a432d810f021a07b404e8b0f17e6383c7dd86070a76077a02cc65b0006043c31884b9021a03f466c810b0c3a060404b8fbb0ade2fb200fc65b000618c425c81ab021a007c00083ad22ae0ec200fc003021e027468181ee8007006c00f8ef70186000c15f806100b2325420d815280b306dc0618059013a383c7058bcc80b33254053841b01e202e425580ea803f196c8af8013093648447b48391073606ac046801f0002111c22191231b0e36cc1d880590139007e009849b07220e6c0468f69035648448af865b1dee2f4413c90ff05fe01a403385b30b763724149801e80d3000c908801309360e6c77b827907221104046915f0cb60ae403485b30b7610fc711861900ea0354871819c80eb07ec8784069a2be004c24d839b1dee2f4413c865b00cf448c749863304ea05d4757405b861648c413a40038cb63bdc72e84910c1e12e40d5805b05723a141c480c306c20d5c001836480b7196c24884b9034e44fc8a2805b00360d842d9806708820cac1ce806080cf006c32d84910972183c15c8e85228a0d84000805b034e44fc227821508161dd45e690e31609016e248801300360e6a02ac1231665012e067812b1daa) (ReplayFast.packedGroup 5 0x39432882bf056a00240a2814d00aa04a2018c0030582275c017803115963c7c15a8bc28063003c00182c113ae00bc8ec8437037e0ad45de835b1e2d00be08a811f0582038c065803901b649a434a805d056a04ea007c003001d00b600d80371799003e01e800f0002009c00785f300ee01e40104027800a07ba007cc0b182a006c013848508f2121c0078c0118262aa415d8c0f1d0a0162013cc1501fe06fc03686511d863d345aa822d01fe06fc03686511d863d340e1400f982a121c55482c118820fa469c40058006001410c809d056a0c1a002c011179a00140188005005a009c022862f00c1001600d809d043e07b4007802d008a00bc0618841000a1ddc575400583b6350447a8189013602d46308d531a7234dc67383f7000900be013802d008a1032007c00f005a15d2007c06503da00b4013802f001200d415a822d007e079c41281e9062e3184063818d058209e40078a1e807f0b3401382c10c3209348e0403580ae00be0f6802d008a0afc03d8c61024a36c2016c0272172009c016802f1cc600d40f6803f245603647118bbb1aa100fe27c802d20462c1a01ac22d005f00fc0138045013a05ec0b1817103da37040f282191e6600fc0f584f9005a404411480c10082063c05981cc804f07b4022802f02c605c40b4803503260664420805f0222016c0168043017602cc013405b80b6147c033405b807e009c0598022806b23d4001802f013a07940b88011006a00b427d805b056201ac5e0819711b1016e01a802d03da00bc0b8809d008a11dc707806b00e205ba01ac02f013a07b40b4817102f601142f98063006a0c7c3c58575028100d613c805f00ce147c1ef803f00b6184c01a40678be63292031c5f300af05c44ec402f83da026c022822d031a0ad416682cb00be018c0d781b100ae095c043850d00ce07a403483a90ace00bc06182ed00c2438c19e863109f60a7412f91fd04a2000c22784d705f500be0c6802e80d30b040c6805f059a3d0c13c840880cf0ad481987d1057a09e47b24063831a017c16582cd056a08b403181b305061f445234063831a017c165913d056a02240c18165018612540c180c301120bb40228061872239b4008405f84ea43040044045803607b40118061070a34e40118061070e011402f83f71aa5017e02f8ce6808b017c673802300c20e146a0836b00be06241c3809b2286001617586fb0d46314c6a98205000a0114093406189262f3202fc49300362f34046823680b30e145e6402f857a00ba024c01b1799008e0118060805f1a5c0044029830a000c0978029090e0122014c04d0046018400a8003025e06fc0c2802f026a))) (q (q (ReplayFast.packedGroup 4 0x27043e587cf001227140098033005626fa004c015005227043e787cb063600747e182bd001200644dd401d8ab6241c6fa80cb1d8602b439e84e90a26393c36c80471cd5006e4d681610006006c00a813713a62644016801d1da900b64eb809d003e00644e84027837e0052010c00d004a07bc0b8817b132e000c32b80210002066a007c9d30052005478f82b5140500360128026801700346a885e700150036001901b0017000c0078005001600340f78ffd1975003600584290be600b2005c00d001600b2006c00d013a00b4002803103de00dc0ec8049043a34b401780af00bd00be006802e806300141ba81ee801b0034018818d0091003601a8031059600b4331800f000a00e40068e7d0bea07bc2c485cd0565003613985e9174e023c00691ee807300d40168663001e006c2f7915702b613ec2e485cb1d16312c8714035806200b43318003016d00c601382cb005a00c4331800f0036001401d888906f60b9401b81d909421724028804f1c2608b442287eb00a6017a018c02d00020b2c0168663001e1ce40ad85ef0806172402f87eb1156438a017c03d211d00b6013802d006e0764146803d005e000c0d28031055e0aa415c81d70e660022018cc95014a006c7428003072e093c23b8f2900962a7a017c22d000600bc16080310266) (ReplayFast.packedGroup 2 0x1e13188c8800b00140068005004a001c6a88c950bce00f40e74005804207bc04e81e100ca07bc0028996801b00940324009845a000c00d8009001a0b0400789a6801b00340148015058e006c013865123b23d347618477056a028c5e38029002a006c5038f1f058226aa004c029002a008c32e80110636)) (q (ReplayFast.packedGroup 1 0x5c0008696800b007c001c00d000a000c0058006801b000400180170d2d000e002800b136a0034001800b009a145c581815911662d62006c003013d) (ReplayFast.packedGroup 0 0x30012002c0018009000205cc4da4001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26477 : (runProg 6 (evenMask 217) (s26477,get4 s26477 0) p26477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h12 h18 h28 h40 h76 h82 h84 h86 h88 h92 h94 h104 h106 h116 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6205 u18 18) u40 40) u82 82) u104 104)
  have u95 := (R (R (R (R Z6206 u18 18) u40 40) u82 82) u104 104)
  have u47 := (R (R (R (R Z6207 u18 18) u40 40) u82 82) u104 104)
  have u111 := (R (R (R (R Z6208 u18 18) u40 40) u82 82) u104 104)
  have u52 := (R (R (R (R (R Z7275 u18 18) u40 40) u82 82) u104 104) u116 116)
  have good : Claims4 f s26477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4116 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z4995 u12 12) u76 76) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2197,Z5759,Z2197,Z2197⟩,(R u63 Z3140 63)⟩,⟨⟨(R u1 Z201 1),Z4454,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1361,(R Z5108 u106 106),Z1361,Z1361⟩,⟨Z2355,Z6892,Z2355,Z2355⟩,Z3351⟩,⟨⟨(R u1 Z408 1),Z4714,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1789,(R Z5370 u86 86),Z1789,Z1789⟩,⟨(R u52 (R u49 Z2598 49) 52),Z7143,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,Z3645⟩,⟨⟨Z704,(R Z4887 u106 106),Z704,Z704⟩,⟨Z1955,Z5539,Z1955,Z1955⟩,⟨(R u49 Z2921 49),(R (R Z7734 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4174,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1162 88),(R (R Z5015 u12 12) u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2237 u111 111),Z5811,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u126 Z3214 126)⟩,⟨⟨Z261,Z4504,Z261,Z261⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),Z5148,(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,⟨(R u126 Z2394 126),Z6917,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3418⟩,⟨⟨Z466,(R (R Z4749 u12 12) u76 76),Z466,Z466⟩,⟨Z1822,(R Z5392 u86 86),Z1822,Z1822⟩,⟨(R u52 (R Z2673 u20 20) 52),(R (R Z7193 u18 18) u82 82),(R u52 (R Z2673 u20 20) 52),(R u52 (R Z2673 u20 20) 52)⟩,Z3701⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4914 u12 12) u76 76) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5593,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2961,Z7762,Z2961,Z2961⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4294 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,(R (R (R Z5039 u12 12) u76 76) u106 106),Z1235,Z1235⟩,⟨Z2273,Z6729,Z2273,Z2273⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z296 u86 86),Z4592,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5180,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u49 Z2514 49),Z7011,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3527⟩,⟨⟨(R u79 Z555 79),Z4814,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5435,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2769,(R (R Z7255 u18 18) u82 82),Z2769,Z2769⟩,Z3760⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4948 u12 12) u76 76) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2108,Z5702,Z2108,Z2108⟩,⟨(R u63 Z3024 63),Z7813,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4034⟩⟩,⟨⟨⟨Z139,Z4374,Z139,Z139⟩,⟨Z1287,(R Z5080 u86 86),Z1287,Z1287⟩,⟨Z2326,Z6839,Z2326,Z2326⟩,(R u127 Z3296 127)⟩,⟨⟨Z349,Z4640,Z349,Z349⟩,⟨Z1712,(R Z5336 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2537 113),(R (R Z7040 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3613⟩,⟨⟨(R u79 Z659 79),(R Z4852 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1918,Z5503,Z1918,Z1918⟩,⟨(R u127 Z2837 127),(R (R Z7285 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3800⟩,⟨⟨(R u84 Z948 84),(R (R (R Z4972 u12 12) u76 76) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2143,Z5729,Z2143,Z2143⟩,(R u52 Z3085 52),(R (R Z4076 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4138,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R Z5002 u12 12) u76 76),(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z1097 u18 18) u24 24) u30 30)⟩,⟨(R Z2214 u47 47),(R Z5771 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u127 (R u126 Z3154 126) 127)⟩,⟨⟨(R u65 Z225 65),Z4470,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1387,Z5123,Z1387,Z1387⟩,⟨Z2363,Z6897,Z2363,Z2363⟩,Z3359⟩,⟨⟨(R u65 Z434 65),(R (R Z4733 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1799,(R (R Z5375 u86 86) u106 106),Z1799,Z1799⟩,⟨(R u113 Z2633 113),(R (R Z7154 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3663⟩,⟨⟨Z708,Z4898,Z708,Z708⟩,⟨Z1960,(R Z5552 u106 106),Z1960,Z1960⟩,⟨(R u49 Z2930 49),Z7743,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3861⟩⟩,⟨⟨⟨Z35,Z4182,Z35,Z35⟩,⟨Z1171,(R (R Z5019 u12 12) u76 76),Z1171,Z1171⟩,⟨Z2242,Z5829,Z2242,Z2242⟩,(R u126 (R u94 Z3219 94) 126)⟩,⟨⟨Z269,Z4520,Z269,Z269⟩,⟨(R u94 Z1478 94),Z5155,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2476 u40 40) u47 47),Z6992,(R (R Z2476 u40 40) u47 47),(R (R Z2476 u40 40) u47 47)⟩,Z3455⟩,⟨⟨(R Z483 u12 12),Z4760,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u52 Z1832 52),(R (R Z5399 u86 86) u106 106),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u49 Z2719 49),(R (R Z7198 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3729⟩,⟨⟨(R u79 Z743 79),(R (R Z4918 u12 12) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2022,(R Z5656 u106 106),Z2022,Z2022⟩,⟨(R Z2988 u62 62),Z7774,(R Z2988 u62 62),(R Z2988 u62 62)⟩,Z4000⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4302 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1259,(R (R Z5044 u12 12) u76 76),Z1259,Z1259⟩,⟨(R Z2289 u106 106),(R (R Z6741 u40 40) u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨Z300,Z4604,Z300,Z300⟩,⟨(R (R (R Z1630 u24 24) u30 30) u31 31),Z5187,(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R (R Z1630 u24 24) u30 30) u31 31)⟩,⟨(R u113 Z2525 113),(R (R Z7017 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3536⟩,⟨⟨Z618,Z4818,Z618,Z618⟩,⟨Z1885,(R Z5457 u106 106),Z1885,Z1885⟩,⟨(R u126 Z2781 126),(R (R (R (R Z7265 u18 18) u40 40) u82 82) u104 104),(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3764⟩,⟨⟨(R u79 Z793 79),(R (R Z4953 u12 12) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2128,(R Z5710 u106 106),Z2128,Z2128⟩,⟨(R u127 Z3045 127),(R (R Z7822 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4052 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4404,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1298,(R Z5085 u86 86),Z1298,Z1298⟩,⟨Z2339,Z6851,Z2339,Z2339⟩,(R u127 Z3300 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4658 u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1736,(R Z5348 u86 86),Z1736,Z1736⟩,⟨(R u52 (R u49 Z2542 49) 52),(R (R Z7047 u18 18) u82 82),(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,Z3617⟩,⟨⟨Z676,Z4859,Z676,Z676⟩,⟨Z1923,Z5521,Z1923,Z1923⟩,⟨(R u127 Z2847 127),(R (R Z7292 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3814⟩,⟨⟨(R u84 Z952 84),(R (R Z4977 u12 12) u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2147,(R Z5736 u106 106),Z2147,Z2147⟩,Z3100,(R (R Z4086 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4154,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R (R Z5006 u12 12) u76 76),Z1129,Z1129⟩,⟨Z2223,Z5779,Z2223,Z2223⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z233 65),Z4484,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5135,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u126 Z2377 126),(R (R Z6907 u18 18) u82 82),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3378⟩,⟨⟨(R u65 Z446 65),(R (R Z4738 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1812,(R Z5379 u86 86),Z1812,Z1812⟩,⟨(R Z2645 u116 116),Z7159,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3670⟩,⟨⟨(R u94 Z713 94),(R (R Z4906 u12 12) u76 76),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1971 u104 104),(R Z5559 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2943 113),(R (R Z7750 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4270 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5024 u12 12) u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2247,(R Z5847 u106 106),Z2247,Z2247⟩,(R u126 (R u94 Z3223 94) 126)⟩,⟨⟨Z277,Z4538,Z277,Z277⟩,⟨(R u94 Z1482 94),Z5163,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2493,Z6996,Z2493,Z2493⟩,Z3464⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4766,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1846,(R Z5412 u86 86),Z1846,Z1846⟩,⟨(R u113 Z2733 113),(R (R Z7222 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3739⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4939 u12 12) u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5665 u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u126 Z2992 126),Z7789,(R u126 Z2992 126),(R u126 Z2992 126)⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4336,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1273,(R (R Z5049 u12 12) u76 76),Z1273,Z1273⟩,⟨(R Z2293 u76 76),(R (R Z6754 u18 18) u82 82),(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z320 15),(R Z4622 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5317 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),Z7022,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3543⟩,⟨⟨(R u15 Z630 15),Z4823,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1899,Z5464,Z1899,Z1899⟩,⟨(R u126 Z2796 126),(R (R (R (R Z7273 u18 18) u40 40) u82 82) u104 104),(R u126 Z2796 126),(R u126 Z2796 126)⟩,Z3771⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4959 u12 12) u76 76) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2134 u106 106),(R Z5718 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),(R (R Z7829 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R (R Z4060 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4426,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1324,Z5092,Z1324,Z1324⟩,⟨(R Z2344 u111 111),(R (R Z6863 u40 40) u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3320⟩,⟨⟨(R u88 Z382 88),Z4680,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1757,(R Z5360 u86 86),Z1757,Z1757⟩,⟨(R u49 Z2547 49),(R (R Z7052 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3632⟩,⟨⟨Z689,Z4866,Z689,Z689⟩,⟨Z1931,Z5528,Z1931,Z1931⟩,⟨Z2855,(R (R Z7454 u40 40) u104 104),Z2855,Z2855⟩,Z3826⟩,⟨⟨Z1023,(R (R Z4983 u12 12) u76 76),Z1023,Z1023⟩,⟨Z2151,Z5744,Z2151,Z2151⟩,(R Z3120 u92 92),(R (R Z4098 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4162 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1156 88),(R (R Z5010 u12 12) u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2230,(R Z5797 u106 106),Z2230,Z2230⟩,(R u126 (R u94 Z3210 94) 126)⟩,⟨⟨Z244,Z4494,Z244,Z244⟩,⟨(R u28 Z1401 28),Z5143,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 Z2384 126),(R (R Z6912 u18 18) u82 82),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3395⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4744 u12 12) u76 76) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1817,(R Z5385 u86 86),Z1817,Z1817⟩,⟨(R u52 (R Z2669 u20 20) 52),Z7169,(R u52 (R Z2669 u20 20) 52),(R u52 (R Z2669 u20 20) 52)⟩,Z3684⟩,⟨⟨(R u94 Z717 94),(R (R Z4910 u12 12) u76 76),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1975,(R Z5568 u106 106),Z1975,Z1975⟩,⟨(R u113 Z2953 113),Z7755,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4280 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5030 u12 12) u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2254,(R (R Z6714 u18 18) u82 82),Z2254,Z2254⟩,(R u63 Z3238 63)⟩,⟨⟨Z288,Z4568,Z288,Z288⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5174 u106 106),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2504 u104 104) u111 111),(R (R Z7002 u40 40) u104 104),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,Z3505⟩,⟨⟨Z512,(R (R Z4792 u86 86) u106 106),Z512,Z512⟩,⟨(R (R Z1865 u104 104) u116 116),Z5423,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2744 113),(R (R (R (R Z7250 u18 18) u40 40) u82 82) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3746⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4944 u12 12) u76 76) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2087,Z5683,Z2087,Z2087⟩,⟨Z3006,(R (R Z7801 u40 40) u104 104),Z3006,Z3006⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4352,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1282,(R Z5076 u86 86),Z1282,Z1282⟩,⟨Z2303,Z6777,Z2303,Z2303⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u79 Z340 79),Z4632,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5328 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),Z7029,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3589⟩,⟨⟨(R u79 Z646 79),Z4845,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1906,Z5477,Z1906,Z1906⟩,⟨(R u63 Z2814 63),(R (R Z7278 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4966 u12 12) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2139,Z5723,Z2139,Z2139⟩,⟨(R u127 Z3063 127),Z7838,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4068 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4442 u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u28 Z1343 28),Z5103,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2349,(R (R Z6868 u40 40) u104 104),Z2349,Z2349⟩,Z3327⟩,⟨⟨(R u88 Z393 88),Z4700,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1762 u106 106),(R (R Z5366 u86 86) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2575 113),Z7132,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3639⟩,⟨⟨(R Z695 u30 30),Z4874,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1941,(R Z5535 u106 106),Z1941,Z1941⟩,⟨(R u88 Z2900 88),Z7479,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3832⟩,⟨⟨Z1063,(R (R Z4989 u12 12) u76 76),Z1063,Z1063⟩,⟨Z2155,Z5750,Z2155,Z2155⟩,Z3124,(R (R Z4108 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4126 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1074 u86 86),(R (R Z4998 u12 12) u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2198,(R Z5768 u106 106),Z2198,Z2198⟩,(R u127 (R u126 Z3151 126) 127)⟩,⟨⟨(R u1 Z211 1),Z4456,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1381,Z5110,Z1381,Z1381⟩,⟨Z2357,(R (R Z6894 u40 40) u104 104),Z2357,Z2357⟩,Z3352⟩,⟨⟨(R u1 Z414 1),Z4716,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1796,(R Z5371 u86 86),Z1796,Z1796⟩,⟨(R u49 Z2609 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3649⟩,⟨⟨(R u94 Z705 94),Z4890,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1956,Z5543,Z1956,Z1956⟩,⟨(R u49 Z2926 49),Z7736,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4176,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1165 88),(R (R Z5016 u12 12) u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2238 u111 111),Z5812,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u126 Z3215 126)⟩,⟨⟨Z262,Z4506,Z262,Z262⟩,⟨Z1447,Z5149,Z1447,Z1447⟩,⟨(R Z2396 u106 106),Z6933,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3420⟩,⟨⟨Z478,Z4754,Z478,Z478⟩,⟨(R u52 Z1826 52),(R Z5393 u86 86),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2700,(R (R (R (R Z7195 u18 18) u40 40) u82 82) u104 104),Z2700,Z2700⟩,Z3703⟩,⟨⟨(R u15 Z732 15),(R (R Z4915 u12 12) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2015,Z5594,Z2015,Z2015⟩,⟨Z2965,Z7764,Z2965,Z2965⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4296 u86 86),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1236,(R (R (R Z5040 u12 12) u76 76) u106 106),Z1236,Z1236⟩,⟨Z2274,(R (R Z6731 u18 18) u82 82),Z2274,Z2274⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z297 u86 86),(R Z4596 u106 106),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5183,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u49 Z2515 49),Z7012,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3528⟩,⟨⟨(R u79 Z556 79),Z4815,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5445,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2774 u62 62),(R (R Z7256 u18 18) u82 82),(R Z2774 u62 62),(R Z2774 u62 62)⟩,Z3761⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4949 u12 12) u76 76) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2121,Z5703,Z2121,Z2121⟩,⟨(R u63 Z3025 63),(R (R Z7818 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4036⟩⟩,⟨⟨⟨Z141,Z4378,Z141,Z141⟩,⟨Z1288,(R Z5082 u86 86),Z1288,Z1288⟩,⟨Z2328,(R (R Z6841 u40 40) u104 104),Z2328,Z2328⟩,(R u127 Z3297 127)⟩,⟨⟨Z353,(R Z4652 u106 106),Z353,Z353⟩,⟨Z1723,(R Z5337 u86 86),Z1723,Z1723⟩,⟨(R u113 Z2538 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3614⟩,⟨⟨(R u79 Z660 79),Z4855,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1919,Z5504,Z1919,Z1919⟩,⟨(R u127 Z2840 127),(R (R Z7286 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3810⟩,⟨⟨(R u84 Z949 84),(R (R Z4973 u12 12) u76 76),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2144,Z5730,Z2144,Z2144⟩,(R u52 (R u28 Z3086 28) 52),(R (R Z4078 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4142,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R Z5003 u12 12) u76 76),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨Z2217,(R Z5772 u106 106),Z2217,Z2217⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z226 65),Z4474,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5127,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2366,Z6899,Z2366,Z2366⟩,Z3372⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4735 u12 12) u76 76) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1800,(R Z5376 u86 86),Z1800,Z1800⟩,⟨(R u113 Z2634 113),(R (R Z7156 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3665⟩,⟨⟨(R u94 Z709 94),Z4899,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1967,Z5554,Z1967,Z1967⟩,⟨(R u49 Z2932 49),Z7744,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4258 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1181 u95 95),(R (R Z5021 u12 12) u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2243,Z5832,Z2243,Z2243⟩,(R u126 Z3220 126)⟩,⟨⟨Z270,Z4522,Z270,Z270⟩,⟨(R u94 Z1479 94),(R Z5158 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2477 u47 47),Z6993,(R Z2477 u47 47),(R Z2477 u47 47)⟩,Z3456⟩,⟨⟨Z491,(R Z4761 u106 106),Z491,Z491⟩,⟨Z1833,(R (R Z5401 u86 86) u106 106),Z1833,Z1833⟩,⟨(R u113 Z2727 113),(R (R Z7201 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3733⟩,⟨⟨(R u79 Z744 79),(R (R Z4919 u12 12) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5660,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2989,(R (R Z7776 u40 40) u104 104),Z2989,Z2989⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4306 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1262,(R (R Z5045 u12 12) u76 76),Z1262,Z1262⟩,⟨(R (R Z2290 u76 76) u106 106),Z6743,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z308 15),Z4606,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5188,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2526 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3538⟩,⟨⟨(R u15 Z619 15),(R Z4819 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1886,Z5460,Z1886,Z1886⟩,⟨(R u126 Z2787 126),(R (R Z7268 u18 18) u82 82),(R u126 Z2787 126),(R u126 Z2787 126)⟩,Z3765⟩,⟨⟨(R u79 Z794 79),(R (R Z4955 u12 12) u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2130 u106 106),Z5713,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3049 127),(R (R Z7823 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R (R Z4057 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4406,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u28 Z1304 28),(R Z5086 u86 86),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2340,Z6854,Z2340,Z2340⟩,Z3317⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4660 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1737,(R Z5350 u86 86),Z1737,Z1737⟩,⟨(R u52 (R u49 Z2543 49) 52),(R (R Z7048 u18 18) u82 82),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,Z3618⟩,⟨⟨Z678,Z4860,Z678,Z678⟩,⟨Z1924,Z5522,Z1924,Z1924⟩,⟨(R u127 Z2849 127),Z7353,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3816⟩,⟨⟨Z969,(R (R Z4980 u12 12) u76 76),Z969,Z969⟩,⟨Z2148,Z5740,Z2148,Z2148⟩,Z3109,(R (R Z4088 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4156,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1151 u24 24) u31 31),(R (R Z5007 u12 12) u76 76),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2224,Z5781,Z2224,Z2224⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z237 65),(R Z4488 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1393 u95 95),Z5138,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2378,(R (R Z6908 u18 18) u82 82),Z2378,Z2378⟩,Z3380⟩,⟨⟨(R u65 Z447 65),(R (R Z4740 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1813,(R Z5380 u86 86),Z1813,Z1813⟩,⟨(R u52 Z2652 52),Z7162,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3680⟩,⟨⟨(R u94 Z714 94),(R (R Z4907 u12 12) u76 76),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1972 u104 104),Z5561,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2946 113),(R (R Z7752 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4274 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1216 88),(R (R Z5025 u12 12) u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2248,(R Z5848 u106 106),Z2248,Z2248⟩,(R u126 Z3224 126)⟩,⟨⟨Z282,Z4542,Z282,Z282⟩,⟨(R Z1499 u95 95),(R Z5165 u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2501 u104 104) u111 111),Z6997,(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,Z3465⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4785 u86 86),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1848,(R Z5413 u86 86),Z1848,Z1848⟩,⟨(R u113 Z2738 113),(R (R Z7223 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3741⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R Z4941 u12 12) u76 76) u86 86),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z2029 u111 111),Z5668,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u126 Z2998 126),(R (R Z7797 u40 40) u104 104),(R u126 Z2998 126),(R u126 Z2998 126)⟩,Z4016⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4340,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1274,(R (R Z5051 u12 12) u76 76),Z1274,Z1274⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R (R (R Z6757 u18 18) u40 40) u82 82) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z328 79),(R Z4624 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5319 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z7023,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3553⟩,⟨⟨(R u15 Z631 15),Z4834,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1900,(R Z5466 u106 106),Z1900,Z1900⟩,⟨(R Z2802 u86 86),(R (R (R (R Z7274 u18 18) u40 40) u82 82) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4962 u12 12) u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2135,Z5720,Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R (R Z7832 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4432,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u94 Z1333 94),Z5098,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R Z2345 u111 111),(R (R Z6864 u40 40) u104 104),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3324⟩,⟨⟨(R u88 Z385 88),Z4684,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1759 u106 106),(R Z5363 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2549 49),Z7128,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3633⟩,⟨⟨(R Z692 u30 30),Z4868,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1932,Z5529,Z1932,Z1932⟩,⟨Z2859,Z7459,Z2859,Z2859⟩,Z3829⟩,⟨⟨Z1025,(R (R (R Z4984 u12 12) u76 76) u106 106),Z1025,Z1025⟩,⟨Z2152,Z5745,Z2152,Z2152⟩,(R (R Z3121 u92 92) u116 116),(R (R Z4100 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4164 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1158 88),(R (R Z5012 u12 12) u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2231,(R Z5798 u106 106),Z2231,Z2231⟩,(R u126 Z3211 126)⟩,⟨⟨Z247,Z4496,Z247,Z247⟩,⟨(R u28 Z1407 28),Z5144,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2388 126),(R (R Z6913 u18 18) u82 82),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3397⟩,⟨⟨Z455,(R (R Z4746 u12 12) u76 76),Z455,Z455⟩,⟨Z1818,(R Z5386 u86 86),Z1818,Z1818⟩,⟨(R u52 (R Z2670 u20 20) 52),(R (R (R (R Z7181 u18 18) u40 40) u82 82) u104 104),(R u52 (R Z2670 u20 20) 52),(R u52 (R Z2670 u20 20) 52)⟩,Z3686⟩,⟨⟨Z719,(R (R Z4911 u12 12) u76 76),Z719,Z719⟩,⟨(R Z1976 u104 104),(R Z5569 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2955 113),Z7758,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3954⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4282 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5034 u12 12) u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2256,Z6722,Z2256,Z2256⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨Z291,Z4578,Z291,Z291⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5175 u106 106),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2505 u104 104) u111 111),Z7007,(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,Z3506⟩,⟨⟨(R u15 Z531 15),(R Z4797 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1866 u104 104),Z5426,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2745 113),(R (R Z7251 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3756⟩,⟨⟨(R u15 Z762 15),(R (R (R (R Z4945 u12 12) u76 76) u86 86) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2099,(R Z5689 u106 106),Z2099,Z2099⟩,⟨(R u126 Z3009 126),(R (R Z7802 u40 40) u104 104),(R u126 Z3009 126),(R u126 Z3009 126)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4356,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1283,(R Z5077 u86 86),Z1283,Z1283⟩,⟨Z2304,(R (R Z6786 u40 40) u104 104),Z2304,Z2304⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u79 Z341 79),Z4634,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5329 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),Z7030,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3591⟩,⟨⟨(R u79 Z648 79),Z4847,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1907,Z5482,Z1907,Z1907⟩,⟨(R u63 Z2815 63),(R (R Z7279 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3795⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4968 u12 12) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2140,(R Z5725 u106 106),Z2140,Z2140⟩,⟨Z3068,Z7839,Z3068,Z3068⟩,(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4444 u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u28 Z1344 28),Z5104,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2350,Z6876,Z2350,Z2350⟩,Z3328⟩,⟨⟨(R u88 Z396 88),Z4702,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1763 u106 106),(R Z5367 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2593 u82 82) u116 116),Z7133,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3641⟩,⟨⟨(R Z696 u30 30),(R Z4876 u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1942,Z5536,Z1942,Z1942⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7614 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3841⟩,⟨⟨Z1065,(R (R Z4991 u12 12) u76 76),Z1065,Z1065⟩,⟨Z2156,Z5756,Z2156,Z2156⟩,(R u63 Z3136 63),(R (R Z4110 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4128 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1075,(R (R Z4999 u12 12) u76 76),Z1075,Z1075⟩,⟨(R Z2210 u47 47),(R Z5769 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u127 (R u126 Z3152 126) 127)⟩,⟨⟨(R u1 Z213 1),Z4460,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1382,Z5111,Z1382,Z1382⟩,⟨Z2359,Z6895,Z2359,Z2359⟩,Z3353⟩,⟨⟨(R u1 Z415 1),Z4722,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1797,(R Z5373 u86 86),Z1797,Z1797⟩,⟨(R u49 Z2610 49),(R (R Z7152 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3651⟩,⟨⟨Z706,Z4894,Z706,Z706⟩,⟨Z1957,Z5547,Z1957,Z1957⟩,⟨(R u49 Z2927 49),(R (R Z7741 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4178,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,(R (R Z5017 u12 12) u76 76),Z1167,Z1167⟩,⟨(R Z2240 u111 111),Z5814,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u126 (R u94 Z3216 94) 126)⟩,⟨⟨Z263,Z4514,Z263,Z263⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5150 u106 106),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2454,(R (R Z6939 u40 40) u104 104),Z2454,Z2454⟩,Z3451⟩,⟨⟨(R Z480 u12 12),Z4757,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1827,(R Z5395 u86 86),Z1827,Z1827⟩,⟨(R u49 Z2706 49),(R (R Z7196 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3718⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z4916 u12 12) u76 76),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z2016,(R Z5610 u106 106),Z2016,Z2016⟩,⟨Z2981,Z7765,Z2981,Z2981⟩,(R Z3988 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4298 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1242,(R (R Z5042 u12 12) u76 76),Z1242,Z1242⟩,⟨Z2276,Z6738,Z2276,Z2276⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z298 u86 86),Z4600,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5184,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u49 Z2518 49),Z7014,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3531⟩,⟨⟨(R u79 Z557 79),Z4816,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1871,Z5446,Z1871,Z1871⟩,⟨Z2776,(R (R (R (R Z7258 u18 18) u40 40) u82 82) u104 104),Z2776,Z2776⟩,Z3762⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4950 u12 12) u76 76) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2122,Z5705,Z2122,Z2122⟩,⟨(R u63 Z3030 63),(R (R Z7819 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z4038⟩⟩,⟨⟨⟨Z148,Z4386,Z148,Z148⟩,⟨(R u28 Z1291 28),(R Z5083 u86 86),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2329,Z6843,Z2329,Z2329⟩,(R u127 Z3298 127)⟩,⟨⟨Z354,(R Z4654 u106 106),Z354,Z354⟩,⟨Z1733,(R Z5341 u86 86),Z1733,Z1733⟩,⟨(R u113 Z2540 113),(R (R Z7045 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3615⟩,⟨⟨Z669,Z4856,Z669,Z669⟩,⟨Z1920,Z5506,Z1920,Z1920⟩,⟨(R u127 Z2841 127),(R (R Z7288 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3811⟩,⟨⟨(R u84 Z950 84),(R (R Z4975 u12 12) u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2145,(R Z5733 u106 106),Z2145,Z2145⟩,(R u52 (R u28 Z3089 28) 52),(R (R Z4080 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4146,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5004 u12 12) u76 76),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2218,Z5775,Z2218,Z2218⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z227 65),Z4478,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5128,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R Z2373 u62 62),Z6900,(R Z2373 u62 62),(R Z2373 u62 62)⟩,Z3373⟩,⟨⟨(R u65 Z440 65),(R (R Z4736 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1808,(R Z5377 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R (R Z7157 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3666⟩,⟨⟨Z710,Z4901,Z710,Z710⟩,⟨Z1968,Z5555,Z1968,Z1968⟩,⟨Z2935,Z7746,Z2935,Z2935⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4266 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z5022 u12 12) u76 76) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2244,(R Z5843 u106 106),Z2244,Z2244⟩,(R u126 (R u94 Z3221 94) 126)⟩,⟨⟨Z272,(R Z4526 u106 106),Z272,Z272⟩,⟨(R u94 Z1480 94),Z5160,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R (R Z2478 u40 40) u47 47),(R (R Z6994 u40 40) u104 104),(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,Z3458⟩,⟨⟨(R Z506 u76 76),Z4764,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u52 Z1834 52),(R Z5409 u86 86),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u113 Z2731 113),(R (R Z7217 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3735⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4937 u12 12) u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5661,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2990 u62 62),(R (R Z7777 u40 40) u104 104),(R Z2990 u62 62),(R Z2990 u62 62)⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4308 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1264,(R (R Z5047 u12 12) u76 76),Z1264,Z1264⟩,⟨(R (R Z2291 u76 76) u106 106),Z6746,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z309 15),Z4608,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5190,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2527 113),(R (R Z7020 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3540⟩,⟨⟨(R u15 Z621 15),Z4821,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1894,Z5461,Z1894,Z1894⟩,⟨(R u126 Z2790 126),(R (R Z7270 u18 18) u82 82),(R u126 Z2790 126),(R u126 Z2790 126)⟩,Z3767⟩,⟨⟨(R Z810 u76 76),(R (R Z4956 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z2131 u106 106),Z5714,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3050 127),(R (R Z7826 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R (R Z4058 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4410,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u94 Z1320 94),Z5088,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2342 u111 111),(R (R Z6856 u40 40) u104 104),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3318⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4664 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1750,(R Z5352 u86 86),Z1750,Z1750⟩,⟨(R u52 (R u49 Z2544 49) 52),(R (R Z7049 u18 18) u82 82),(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,Z3619⟩,⟨⟨Z680,(R Z4861 u106 106),Z680,Z680⟩,⟨Z1929,Z5524,Z1929,Z1929⟩,⟨(R u127 Z2850 127),Z7368,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3817⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4981 u12 12) u76 76),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2149,Z5741,Z2149,Z2149⟩,(R Z3118 u116 116),(R (R Z4092 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4158,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z5008 u12 12) u76 76),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2225,Z5784,Z2225,Z2225⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z238 65),Z4490,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u28 Z1395 28),Z5140,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2382 126),(R (R (R (R Z6910 u18 18) u40 40) u82 82) u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3392⟩,⟨⟨(R u65 Z449 65),(R (R Z4741 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1814,(R (R Z5383 u86 86) u106 106),Z1814,Z1814⟩,⟨(R u52 Z2658 52),Z7163,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3682⟩,⟨⟨Z715,(R (R Z4908 u12 12) u76 76),Z715,Z715⟩,⟨(R Z1973 u104 104),Z5563,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z7753 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4276 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1218 88),(R (R Z5026 u12 12) u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2250,Z5864,Z2250,Z2250⟩,(R u63 Z3232 63)⟩,⟨⟨Z284,Z4554,Z284,Z284⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5168,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R (R Z2502 u104 104) u111 111),Z6999,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,Z3467⟩,⟨⟨(R Z510 u106 106),(R Z4789 u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1853,Z5421,Z1853,Z1853⟩,⟨(R u113 Z2739 113),(R (R Z7225 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3742⟩,⟨⟨Z758,(R (R (R Z4942 u12 12) u76 76) u86 86),Z758,Z758⟩,⟨Z2083,Z5670,Z2083,Z2083⟩,⟨(R u126 Z3002 126),(R (R Z7798 u40 40) u104 104),(R u126 Z3002 126),(R u126 Z3002 126)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4344 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1277,(R (R Z5052 u12 12) u76 76),Z1277,Z1277⟩,⟨Z2295,(R (R Z6759 u18 18) u82 82),Z2295,Z2295⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z331 79),Z4628,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5322 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),Z7026,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3581⟩,⟨⟨(R u15 Z634 15),Z4839,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1901,Z5471,Z1901,Z1901⟩,⟨Z2806,(R (R (R (R Z7276 u18 18) u40 40) u82 82) u104 104),Z2806,Z2806⟩,Z3774⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4963 u12 12) u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2137,Z5721,Z2137,Z2137⟩,⟨(R u127 Z3061 127),Z7833,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4064 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4436,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5099,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R Z2347 u111 111),(R (R Z6865 u40 40) u104 104),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3325⟩,⟨⟨Z390,Z4694,Z390,Z390⟩,⟨(R Z1760 u106 106),(R Z5364 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2572 113),(R (R Z7130 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3635⟩,⟨⟨Z693,(R Z4869 u106 106),Z693,Z693⟩,⟨Z1933,Z5532,Z1933,Z1933⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7469 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3830⟩,⟨⟨Z1038,(R (R Z4987 u12 12) u76 76),Z1038,Z1038⟩,⟨Z2153,Z5747,Z2153,Z2153⟩,(R (R Z3122 u92 92) u116 116),(R (R Z4104 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4170,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1159 88),(R (R Z5013 u12 12) u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2235,Z5807,Z2235,Z2235⟩,(R u126 (R u94 Z3212 94) 126)⟩,⟨⟨Z249,Z4498,Z249,Z249⟩,⟨(R u28 (R Z1416 u20 20) 28),Z5145,(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2389,(R (R Z6915 u18 18) u82 82),Z2389,Z2389⟩,Z3399⟩,⟨⟨Z459,(R (R Z4747 u12 12) u76 76),Z459,Z459⟩,⟨Z1820,(R Z5388 u86 86),Z1820,Z1820⟩,⟨(R u52 (R Z2671 u20 20) 52),(R (R Z7189 u18 18) u82 82),(R u52 (R Z2671 u20 20) 52),(R u52 (R Z2671 u20 20) 52)⟩,Z3688⟩,⟨⟨(R u15 Z726 15),(R (R Z4912 u12 12) u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1977,Z5577,Z1977,Z1977⟩,⟨(R u113 Z2956 113),Z7759,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4286 u86 86) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1228 88),(R (R (R Z5036 u12 12) u76 76) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2259,(R (R Z6724 u40 40) u104 104),Z2259,Z2259⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z294 u86 86),Z4580,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u94 Z1538 94),(R Z5176 u106 106),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u49 Z2509 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3517⟩,⟨⟨(R u79 Z550 79),Z4799,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5427,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2750,(R (R Z7252 u18 18) u82 82),Z2750,Z2750⟩,Z3758⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4946 u12 12) u76 76) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2102,(R Z5691 u106 106),Z2102,Z2102⟩,⟨(R Z3015 u106 106),Z7804,(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4360,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1285,(R Z5078 u86 86),Z1285,Z1285⟩,⟨(R Z2318 u47 47),Z6788,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u79 Z344 79),Z4636,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5330 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),Z7032,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3594⟩,⟨⟨(R u79 Z656 79),Z4850,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1911,Z5483,Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R (R Z7282 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3797⟩,⟨⟨Z917,(R (R Z4969 u12 12) u76 76),Z917,Z917⟩,⟨Z2141,Z5727,Z2141,Z2141⟩,⟨Z3071,Z7845,Z3071,Z3071⟩,(R (R Z4072 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,Z4446,Z194,Z194⟩,⟨Z1355,Z5105,Z1355,Z1355⟩,⟨Z2352,(R (R Z6884 u18 18) u82 82),Z2352,Z2352⟩,Z3335⟩,⟨⟨(R Z401 u104 104),Z4710,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1765,(R Z5368 u86 86),Z1765,Z1765⟩,⟨(R u52 (R u49 Z2595 49) 52),Z7136,(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,Z3642⟩,⟨⟨(R Z697 u30 30),Z4879,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1943,Z5537,Z1943,Z1943⟩,⟨Z2912,(R (R Z7617 u40 40) u104 104),Z2912,Z2912⟩,Z3842⟩,⟨⟨(R Z1070 u86 86),(R (R Z4992 u12 12) u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2189,Z5757,Z2189,Z2189⟩,(R u63 Z3137 63),(R (R Z4112 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4134,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1086,(R (R Z5000 u12 12) u76 76),Z1086,Z1086⟩,⟨(R Z2212 u47 47),(R Z5770 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u127 (R u126 Z3153 126) 127)⟩,⟨⟨(R u65 Z221 65),Z4462,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1383,Z5112,Z1383,Z1383⟩,⟨Z2361,Z6896,Z2361,Z2361⟩,Z3357⟩,⟨⟨(R u1 Z426 1),Z4724,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1798,(R Z5374 u86 86),Z1798,Z1798⟩,⟨(R u113 Z2632 113),(R (R Z7153 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3661⟩,⟨⟨(R u94 Z707 94),Z4895,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1959,Z5548,Z1959,Z1959⟩,⟨(R u49 Z2929 49),Z7742,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4180,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1168,(R (R Z5018 u12 12) u76 76),Z1168,Z1168⟩,⟨(R Z2241 u111 111),Z5828,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u126 (R u94 Z3218 94) 126)⟩,⟨⟨Z267,Z4518,Z267,Z267⟩,⟨(R (R Z1471 u30 30) u31 31),Z5154,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R (R Z2475 u40 40) u47 47),Z6970,(R (R Z2475 u40 40) u47 47),(R (R Z2475 u40 40) u47 47)⟩,Z3452⟩,⟨⟨(R Z481 u12 12),Z4758,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u52 Z1828 52),(R (R Z5398 u86 86) u106 106),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u49 Z2707 49),(R (R Z7197 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3719⟩,⟨⟨(R u79 Z742 79),(R (R Z4917 u12 12) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2019,Z5621,Z2019,Z2019⟩,⟨(R Z2986 u62 62),(R (R Z7769 u40 40) u104 104),(R Z2986 u62 62),(R Z2986 u62 62)⟩,Z3994⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4300 u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1254,(R (R Z5043 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2285,Z6739,Z2285,Z2285⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z299 u86 86),Z4602,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1606,Z5185,Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R (R Z7016 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3534⟩,⟨⟨(R Z562 u76 76),Z4817,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1873,Z5449,Z1873,Z1873⟩,⟨(R Z2778 u62 62),(R (R Z7263 u18 18) u82 82),(R Z2778 u62 62),(R Z2778 u62 62)⟩,Z3763⟩,⟨⟨(R u79 Z792 79),(R (R Z4952 u12 12) u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2125,Z5708,Z2125,Z2125⟩,⟨(R u63 Z3037 63),(R (R Z7821 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4040⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4402,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u28 Z1292 28),(R Z5084 u86 86),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2338,(R (R Z6849 u40 40) u104 104),Z2338,Z2338⟩,(R u127 Z3299 127)⟩,⟨⟨Z364,(R Z4656 u106 106),Z364,Z364⟩,⟨Z1735,(R (R Z5345 u86 86) u106 106),Z1735,Z1735⟩,⟨Z2541,(R (R (R (R Z7046 u18 18) u40 40) u82 82) u104 104),Z2541,Z2541⟩,Z3616⟩,⟨⟨Z671,Z4857,Z671,Z671⟩,⟨Z1922,Z5510,Z1922,Z1922⟩,⟨(R u127 Z2846 127),(R (R Z7289 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3813⟩,⟨⟨(R u84 Z951 84),(R (R Z4976 u12 12) u76 76),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2146,(R Z5734 u106 106),Z2146,Z2146⟩,(R u52 (R u28 Z3091 28) 52),(R (R Z4084 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4150,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z5005 u12 12) u76 76) u106 106),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨Z2219,Z5777,Z2219,Z2219⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z232 65),Z4482,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5134,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2376,(R (R Z6904 u18 18) u82 82),Z2376,Z2376⟩,Z3375⟩,⟨⟨(R u65 Z441 65),(R (R Z4737 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1809,(R Z5378 u86 86),Z1809,Z1809⟩,⟨(R u113 Z2636 113),Z7158,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3668⟩,⟨⟨(R u94 Z711 94),(R (R (R Z4905 u12 12) u76 76) u86 86),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1969,Z5556,Z1969,Z1969⟩,⟨(R u113 Z2940 113),(R (R Z7749 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4268 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5023 u12 12) u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2245,(R Z5845 u106 106),Z2245,Z2245⟩,(R u126 (R u94 Z3222 94) 126)⟩,⟨⟨Z275,Z4534,Z275,Z275⟩,⟨(R u94 Z1481 94),Z5161,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2479 u40 40) u47 47),Z6995,(R (R Z2479 u40 40) u47 47),(R (R Z2479 u40 40) u47 47)⟩,Z3460⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4765,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u52 Z1838 52),(R Z5410 u86 86),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u113 Z2732 113),(R (R (R (R Z7220 u18 18) u40 40) u82 82) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3738⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4938 u12 12) u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5663,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z2991 u62 62),(R (R Z7781 u40 40) u104 104),(R Z2991 u62 62),(R Z2991 u62 62)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4320,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1265,(R (R Z5048 u12 12) u76 76),Z1265,Z1265⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6749 u18 18) u82 82),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z317 15),Z4612,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1659,(R Z5315 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2528 113),(R (R Z7021 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3542⟩,⟨⟨(R u15 Z622 15),Z4822,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1896,Z5462,Z1896,Z1896⟩,⟨(R u126 Z2793 126),(R (R (R (R Z7272 u18 18) u40 40) u82 82) u104 104),(R u126 Z2793 126),(R u126 Z2793 126)⟩,Z3769⟩,⟨⟨Z811,(R (R Z4957 u12 12) u76 76),Z811,Z811⟩,⟨(R Z2133 u106 106),Z5715,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3051 127),(R (R Z7828 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R (R Z4059 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4422,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u94 Z1321 94),Z5091,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R Z2343 u111 111),Z6861,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3319⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4676,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1751,(R Z5354 u86 86),Z1751,Z1751⟩,⟨(R u49 Z2546 49),(R (R Z7051 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3620⟩,⟨⟨Z684,Z4863,Z684,Z684⟩,⟨Z1930,Z5527,Z1930,Z1930⟩,⟨(R u127 Z2852 127),(R (R Z7382 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3823⟩,⟨⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R Z4982 u12 12) u76 76),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨Z2150,Z5743,Z2150,Z2150⟩,(R (R Z3119 u92 92) u116 116),(R (R (R Z4096 u12 12) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4160,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z5009 u12 12) u76 76),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2229,Z5786,Z2229,Z2229⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z239 65),Z4492,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u28 Z1398 28),(R Z5141 u106 106),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2383,(R (R Z6911 u18 18) u82 82),Z2383,Z2383⟩,Z3393⟩,⟨⟨(R u65 Z450 65),(R (R Z4742 u12 12) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1815,(R Z5384 u86 86),Z1815,Z1815⟩,⟨(R u52 Z2664 52),Z7166,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3683⟩,⟨⟨(R u94 Z716 94),(R (R Z4909 u12 12) u76 76),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1974 u104 104),(R Z5567 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2952 113),Z7754,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4278 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5027 u12 12) u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2253,Z5869,Z2253,Z2253⟩,(R u63 Z3234 63)⟩,⟨⟨Z286,Z4558,Z286,Z286⟩,⟨(R u94 Z1532 94),(R Z5173 u106 106),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R Z2503 u111 111),Z7000,(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3498⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4790 u86 86),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1859,Z5422,Z1859,Z1859⟩,⟨(R u113 Z2743 113),(R (R Z7249 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3745⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4943 u12 12) u76 76) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2084,Z5676,Z2084,Z2084⟩,⟨(R u126 Z3004 126),(R (R Z7799 u40 40) u104 104),(R u126 Z3004 126),(R u126 Z3004 126)⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4348,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1280,(R (R Z5054 u12 12) u76 76),Z1280,Z1280⟩,⟨Z2300,(R (R Z6762 u18 18) u82 82),Z2300,Z2300⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u79 Z335 79),Z4630,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5327 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),Z7027,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3587⟩,⟨⟨(R u79 Z645 79),(R Z4842 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1905,Z5476,Z1905,Z1905⟩,⟨(R u63 Z2811 63),(R (R (R (R Z7277 u18 18) u40 40) u82 82) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3793⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4964 u12 12) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2138,Z5722,Z2138,Z2138⟩,⟨(R u127 Z3062 127),Z7836,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4066 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4440,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1341,Z5100,Z1341,Z1341⟩,⟨Z2348,(R (R Z6867 u40 40) u104 104),Z2348,Z2348⟩,Z3326⟩,⟨⟨(R u88 Z391 88),Z4696,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1761,(R Z5365 u86 86),Z1761,Z1761⟩,⟨(R u113 Z2573 113),Z7131,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3637⟩,⟨⟨(R Z694 u30 30),Z4872,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1934,Z5533,Z1934,Z1934⟩,⟨(R u88 Z2889 88),(R (R Z7472 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3831⟩,⟨⟨Z1048,(R (R Z4988 u12 12) u76 76),Z1048,Z1048⟩,⟨Z2154,Z5748,Z2154,Z2154⟩,(R (R Z3123 u92 92) u116 116),(R (R Z4106 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4172,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z5014 u12 12) u76 76) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2236 u111 111),Z5809,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u126 (R u94 Z3213 94) 126)⟩,⟨⟨Z258,Z4502,Z258,Z258⟩,⟨(R u28 (R (R Z1418 u12 12) u20 20) 28),Z5146,(R u28 (R (R Z1418 u12 12) u20 20) 28),(R u28 (R (R Z1418 u12 12) u20 20) 28)⟩,⟨(R u126 Z2390 126),(R (R Z6916 u18 18) u82 82),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3413⟩,⟨⟨Z465,(R (R Z4748 u12 12) u76 76),Z465,Z465⟩,⟨(R u52 Z1821 52),(R (R Z5390 u86 86) u106 106),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 (R Z2672 u20 20) 52),(R (R Z7192 u18 18) u82 82),(R u52 (R Z2672 u20 20) 52),(R u52 (R Z2672 u20 20) 52)⟩,Z3697⟩,⟨⟨(R u15 Z727 15),(R (R Z4913 u12 12) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5581,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2958 113),Z7761,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4288 u86 86) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5038 u12 12) u76 76) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2268 u12 12),Z6726,(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R u127 Z3249 127)⟩,⟨⟨Z295,Z4590,Z295,Z295⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5179,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R u49 Z2511 49),Z7010,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3524⟩,⟨⟨(R u79 Z551 79),Z4803,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1868 u116 116),Z5428,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2753,(R (R Z7253 u18 18) u82 82),Z2753,Z2753⟩,Z3759⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4947 u12 12) u76 76) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2105,Z5700,Z2105,Z2105⟩,⟨Z3018,Z7808,Z3018,Z3018⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4370,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1286,(R Z5079 u86 86),Z1286,Z1286⟩,⟨(R Z2319 u47 47),Z6791,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z346 79),Z4638,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5331 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),(R (R Z7038 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3595⟩,⟨⟨(R u79 Z657 79),Z4851,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1912,(R Z5490 u106 106),Z1912,Z1912⟩,⟨(R u127 Z2834 127),(R (R Z7283 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3799⟩,⟨⟨(R Z941 u20 20),(R (R Z4970 u12 12) u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2142,Z5728,Z2142,Z2142⟩,(R u52 (R u28 Z3080 28) 52),(R (R Z4074 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4452,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1356,Z5107,Z1356,Z1356⟩,⟨Z2353,Z6891,Z2353,Z2353⟩,Z3341⟩,⟨⟨Z406,Z4712,Z406,Z406⟩,⟨Z1770,(R Z5369 u86 86),Z1770,Z1770⟩,⟨(R u52 (R u49 Z2597 49) 52),Z7140,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,Z3644⟩,⟨⟨(R u94 Z703 94),(R Z4885 u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1944,Z5538,Z1944,Z1944⟩,⟨(R u49 Z2920 49),Z7733,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3843⟩,⟨⟨(R Z1071 u86 86),(R (R Z4993 u12 12) u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2191,Z5758,Z2191,Z2191⟩,(R u63 Z3139 63),(R (R Z4114 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26477 ok26477)
