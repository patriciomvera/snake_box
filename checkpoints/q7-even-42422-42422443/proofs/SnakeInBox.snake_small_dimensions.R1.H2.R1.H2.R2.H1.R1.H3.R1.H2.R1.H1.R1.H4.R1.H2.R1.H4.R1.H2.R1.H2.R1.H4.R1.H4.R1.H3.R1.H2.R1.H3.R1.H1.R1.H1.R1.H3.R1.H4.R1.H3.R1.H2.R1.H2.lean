import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s25911 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 113262784528408) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 9297969746852769595420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490495625) (lf 1004400584847409194) (lf 13490495625) (lf 13490495625)) (node (lf 8389566517) (lf 7305739405685070168100) (lf 8389566517) (lf 8389566517))) (node (node (lf 79174032212100) (lf 900827139535339566) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816619602099) (lf 1080973869248479272) (lf 102816619602099) (lf 102816619602099)) (node (lf 981902380672499858) (lf 1004418178912763974) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104664527069) (lf 8707773021182350671910) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 29139004497941) (lf 1135020368882270286) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617327796375) (lf 7600959377255090946100) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369933) (lf 7305676339897124077576) (lf 8389369933) (lf 8389369933)) (node (lf 3227941) (lf 8117513249515194957880) (lf 3227941) (lf 3227941))) (node (node (lf 12684861589) (lf 131948911853592) (lf 12684861589) (lf 12684861589)) (node (lf 139100906021021) (lf 1099000913752653832) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846250187) (lf 972870987932844052) (lf 16846250187) (lf 16846250187)) (lf 3514795))) (node (node (node (lf 1335435) (lf 1080953531236483100) (lf 1335435) (lf 1335435)) (node (lf 58827026571307) (lf 7600977378459460927516) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679437) (lf 1004406082942500914) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 972885282657959972) (lf 2023669) (lf 2023669))) (node (node (lf 10537279627) (lf 1080971125033140276) (lf 10537279627) (lf 10537279627)) (node (lf 33538661834773) (lf 900818886352863276) (lf 33538661834773) (lf 33538661834773)) (node (lf 1540278906820018198) (lf 1062972121699680338) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 2105591) (lf 8117414162626811232298) (lf 2105591) (lf 2105591))) (node (node (lf 5838921751) (lf 810727101253877776) (lf 5838921751) (lf 5838921751)) (node (lf 31339638497305) (lf 1080963973643763766) (lf 31339638497305) (lf 31339638497305)) (node (lf 942181) (lf 9002839845076273135624) (lf 942181) (lf 942181)) (node (lf 3457327) (lf 8707773033276978577468) (lf 3457327) (lf 3457327))) (node (node (lf 1269903) (lf 1080962874132037656) (lf 1269903) (lf 1269903)) (node (lf 11806208975238779568160) (lf 1004411578487455764) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 110016824881924623227781164) (lf 9002839851673342902292) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3219847))) (node (node (node (lf 1351813) (lf 113262784528424) (lf 1351813) (lf 1351813)) (node (lf 59927477723173) (lf 113254932512808) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906480331) (lf 909832140437930040) (lf 15906480331) (lf 15906480331)) (node (lf 8389615707) (lf 1098997067341004836) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956875) (lf 1080966176089964602) (lf 9731956875) (lf 9731956875)) (node (lf 103916265447603) (lf 1135009369000722476) (lf 103916265447603) (lf 103916265447603)) (node (lf 1794139) (lf 6272559592575707807752) (lf 1794139) (lf 1794139)) (node (lf 8658067521) (lf 8707709977384637136946) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 7600869285471334072336) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109979) (lf 1080977167783411776) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 972886380290555912) (lf 7852630117) (lf 7852630117)) (node (lf 3440961) (lf 1062968272469459012) (lf 3440961) (lf 3440961))) (node (node (lf 10805813393) (lf 1080973869248479256) (lf 10805813393) (lf 10805813393)) (node (lf 112713432342661) (lf 1004400584444756004) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175194287) (lf 9002956945263654748180) (lf 16175194287) (lf 16175194287)) (lf 89619861667856))) (node (node (node (lf 11208417415) (lf 109962102112300) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 837769590141796392) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302198289) (lf 1062954528037240892) (lf 5302198289) (lf 5302198289)) (node (lf 68727329366109) (lf 7748461264554416341030) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3422724115) (lf 927851485340483656) (lf 3422724115) (lf 3422724115)) (node (lf 6936804533563976614036) (lf 1080977167783411756) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9224371956933029675162) (lf 972867688592605192) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326217) (lf 8117414170323392626744) (lf 3326217) (lf 3326217))) (node (node (lf 10478020867438799962132) (lf 8855364976076177129488) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570860061) (lf 9298239990318203011150) (lf 68723570860061) (lf 68723570860061)) (node (lf 15503777959) (lf 6789140490831622602772) (lf 15503777959) (lf 15503777959)) (lf 3211601)) (node (node (lf 88255274414894044227608610) (lf 837755296490553372) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7896134315035445444742) (lf 860280998456541222) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852679251) (lf 9002758795676143108132) (lf 7852679251) (lf 7852679251)) (lf 89620666875928)))) (node (node (node (node (lf 155659) (lf 138551552344088) (lf 155659) (lf 155659)) (node (lf 1035927981531652258) (lf 7527109337371195686940) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291179273090748661770) (lf 891817740988891178) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980549813) (lf 8707691955289546227748) (lf 16980549813) (lf 16980549813))) (node (node (lf 109960827576454) (lf 963877534318641198) (lf 109960827576454) (lf 109960827576454)) (node (lf 133603213631667) (lf 1080976068271767592) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241804357) (lf 1004418179181199434) (lf 6241804357) (lf 6241804357)) (node (lf 9445872513900345131228) (lf 9002812842170206535722) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 83417800140907063963435012) (lf 1135039058432458864) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651925142) (lf 7600977391653600460852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 8707628889501600137224) (lf 139103053766813) (lf 139103053766813)) (node (lf 3162407) (lf 1098997068683182136) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615939732) (lf 102258474057752) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1135011022429913244) (lf 1004393986301149204) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1941613) (lf 6936777493816350752788) (lf 1941613) (lf 1941613)) (lf 3244397))) (node (node (node (lf 7158066364012550996100) (lf 13086588968) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267570048622626) (lf 9298077833243826683932) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 51132458688581) (lf 1004418177570586674) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023609) (lf 7748524313849688014884) (lf 2023609) (lf 2023609))) (node (node (lf 13758505093) (lf 107214598045750) (lf 13758505093) (lf 13758505093)) (node (lf 64324987412501) (lf 981883680853491756) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415315) (lf 122610312216668) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056439) (lf 8707746001783609655338) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 918813493921382416) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 1135009369000771642) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 7748479262460251439112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326259) (lf 1098997068951617596) (lf 3326259) (lf 3326259))) (node (node (lf 1564823) (lf 918834384642424856) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705568800) (lf 1004418175557320724) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 139104396091597) (lf 972880883537641492) (lf 139104396091597) (lf 139104396091597)) (lf 3539325))) (node (node (node (lf 13221798021) (lf 131952334995496) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 138546786959400) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 122610043519032) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16980599019) (lf 6789167522324991524902) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222795) (lf 112163272884288) (lf 11745222795) (lf 11745222795)) (node (lf 99517816152213) (lf 119852807749676) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696388745191309338) (lf 7305577260705321746440) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2105597) (lf 9002902918560800620594) (lf 2105597) (lf 2105597))) (node (node (lf 10537361547) (lf 900799095143661584) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 8855355999663247949896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564517) (lf 8707773004689676255240) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 9003074065242245660740) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 1080976068271767576) (lf 319523) (lf 319523)) (node (lf 109964384813188) (lf 1004406082002976804) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040911023) (lf 8707854076080038838292) (lf 16040911023) (lf 16040911023)) (lf 878301992559493136))) (node (node (node (lf 1122313) (lf 113262784528428) (lf 1122313) (lf 1122313)) (node (lf 1425552) (lf 927841584031383592) (lf 1425552) (lf 1425552)) (node (lf 630857) (lf 909834889686761540) (lf 630857) (lf 630857)) (node (lf 114852675792889672658288700) (lf 9002839861568947552294) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570453523) (lf 1080973874818842696) (lf 5570453523) (lf 5570453523)) (node (lf 9002857884217955877012) (lf 6862999539014284247086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761947) (lf 6272640657369000624136) (lf 761947) (lf 761947)) (node (lf 3424537) (lf 7453367412465659838520) (lf 3424537) (lf 3424537))) (node (node (lf 10478164998020038606868) (lf 810733698323546136) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35738221912093) (lf 1004392885984198664) (lf 35738221912093) (lf 35738221912093)) (node (lf 1974473) (lf 972867689397911572) (lf 1974473) (lf 1974473)) (lf 3359063)) (node (node (lf 98967120789636) (lf 927827290380140572) (lf 98967120789636) (lf 98967120789636)) (node (lf 1646665) (lf 882810541465698342) (lf 1646665) (lf 1646665)) (node (lf 7718199347) (lf 972870989006585892) (lf 7718199347) (lf 7718199347)) (lf 13086588952)))) (node (node (node (node (lf 1204357) (lf 85766403620892) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 918820090991345692) (lf 31338833174565) (lf 31338833174565)) (node (lf 129206509478091) (lf 118760074985514) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023667) (lf 7453331372673524531236) (lf 2023667) (lf 2023667))) (node (node (lf 5033517067) (lf 1135002774548742190) (lf 5033517067) (lf 5033517067)) (node (lf 8929061900174174208146) (lf 1135020364117164072) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5570600981) (lf 1062960575552520266) (lf 5570600981) (lf 5570600981)) (node (lf 9335178535360133824700) (lf 972878685990748202) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85771907383428) (lf 918813493921251344) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558581) (lf 9298077846437966217268) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553297944732) (lf 9002812823478508863496) (lf 138553297944732) (lf 138553297944732)) (node (lf 3244331) (lf 7305793462074738245692) (lf 3244331) (lf 3244331))) (node (node (lf 221207) (lf 113254932512792) (lf 221207) (lf 221207)) (node (lf 1564735) (lf 1004400583371014164) (lf 1564735) (lf 1564735)) (node (lf 62129722466349) (lf 6936804515414115024916) (lf 62129722466349) (lf 62129722466349)) (lf 3457393))) (node (node (node (lf 2483200005) (lf 107214597963816) (lf 2483200005) (lf 2483200005)) (node (lf 837765199679471754) (lf 9298140883638609985564) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7315497029) (lf 1004423675128807474) (lf 7315497029) (lf 7315497029)) (node (lf 2007257) (lf 972888581192892452) (lf 2007257) (lf 2007257))) (node (node (lf 112159850840196) (lf 1080971125167358006) (lf 112159850840196) (lf 112159850840196)) (node (lf 31339638464533) (lf 100059853537324) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 134155385634932) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023663) (lf 1062968270724628522) (lf 2023663) (lf 2023663))) (node (node (lf 18143619751945) (lf 900799095143497744) (lf 18143619751945) (lf 18143619751945)) (node (lf 67623924949035) (lf 918844280247222336) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 9002857859474782650376) (lf 1892515) (lf 1892515)) (node (lf 3359035) (lf 8707755023276515573828) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627507527822) (lf 109955995140120) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 680003) (lf 1004423673115541524) (lf 680003) (lf 680003)) (node (lf 138554371817676) (lf 972885281584218132) (lf 138554371817676) (lf 138554371817676)) (lf 3539327))) (node (node (node (lf 4764803079) (lf 95668450738220) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 837768490630152232) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 113813078204559) (lf 882810542942093372) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315707) (lf 7453250308979743342630) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892968591) (lf 119857706909760) (lf 13892968591) (lf 13892968591)) (node (lf 134702859493557) (lf 927851479636181036) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510733439131) (lf 8117233999950018412552) (lf 121510733439131) (lf 121510733439131)) (node (lf 3187075) (lf 1098997068280528946) (lf 3187075) (lf 3187075))) (node (node (lf 14698111123) (lf 7600959357463881646096) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026797) (lf 9298086864632337252424) (lf 35738222026797) (lf 35738222026797)) (node (lf 1958119) (lf 9002956938666584981512) (lf 1958119) (lf 1958119)) (node (lf 3260741) (lf 1062968273408983122) (lf 3260741) (lf 3260741))) (node (node (lf 1368227) (lf 85766202261532) (lf 1368227) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 1004418176631062564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1657395039200723052) (lf 6567788577942053109796) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 900809545336029200))) (node (node (node (lf 40134926016521) (lf 131952334995500) (lf 40134926016521) (lf 40134926016521)) (node (lf 16107552912) (lf 109955995140136) (lf 16107552912) (lf 16107552912)) (node (lf 925769) (lf 118760410701892) (lf 925769) (lf 925769)) (node (lf 139105067245757) (lf 8707709970787567370278) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14161191059) (lf 1080976071694614604) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 6863008549512073887796) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869853) (lf 7453232278088559411208) (lf 6241869853) (lf 6241869853)) (node (lf 3391773) (lf 8707746009480191049784) (lf 3391773) (lf 3391773))) (node (node (lf 12684861595) (lf 2953117720) (lf 12684861595) (lf 12684861595)) (node (lf 68723570810925) (lf 860290892048072712) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315742763) (lf 6789149498030877360148) (lf 7315742763) (lf 7315742763)) (lf 3391835)) (node (node (lf 1368103) (lf 1134992876326191132) (lf 1368103) (lf 1368103)) (node (lf 4899512329) (lf 1004418176765280294) (lf 4899512329) (lf 4899512329)) (node (lf 16443662515) (lf 6936777502612443775012) (lf 16443662515) (lf 16443662515)) (lf 102265520603160)))) (node (node (node (node (lf 1204359) (lf 89620667170844) (lf 1204359) (lf 1204359)) (node (lf 1333096278779019300) (lf 7600959364060951412764) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 8043708269824413548682) (lf 1062954526829281322) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880247) (lf 9002857874867945439268) (lf 16577880247) (lf 16577880247))) (node (node (lf 1663115) (lf 900827139937992756) (lf 1663115) (lf 1663115)) (node (lf 31339638579237) (lf 900815587817930796) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852498965) (lf 118761350226002) (lf 7852498965) (lf 7852498965)) (node (lf 1007735) (lf 7231970447087142141994) (lf 1007735) (lf 1007735))) (node (node (lf 98966516703364) (lf 702640711002193936) (lf 98966516703364) (lf 98966516703364)) (node (lf 35737953558553) (lf 9297996782744185028662) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827023) (lf 7453313342881852227592) (lf 1827023) (lf 1827023)) (node (lf 3391789) (lf 8707746011679214305340) (lf 3391789) (lf 3391789))) (node (node (lf 1319055) (lf 819754091852234776) (lf 1319055) (lf 1319055)) (node (lf 516143) (lf 1004406080929234964) (lf 516143) (lf 516143)) (node (lf 110016824881924623630630956) (lf 7748461254658811691028) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3309941))) (node (node (node (lf 10000343173) (lf 109962102112296) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 102258474057768) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886871749) (lf 1099000916571226162) (lf 130305886871749) (lf 130305886871749)) (node (lf 2105529) (lf 8117513238520078680100) (lf 2105529) (lf 2105529))) (node (node (lf 1171471) (lf 900827140340645946) (lf 1171471) (lf 1171471)) (node (lf 64325524299813) (lf 900822184887795756) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798002144061472918) (lf 1099008064269221996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1958079) (lf 972878686527619122) (lf 1958079) (lf 1958079))) (node (node (lf 10330428900450345598984) (lf 6715425569931664982032) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916399648923) (lf 1135017065582231616) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990851) (lf 972885280778911752) (lf 1990851) (lf 1990851)) (node (lf 3277117) (lf 8117513256112264724548) (lf 3277117) (lf 3277117))) (node (node (lf 270365) (lf 138546787123224) (lf 270365) (lf 270365)) (node (lf 1728707) (lf 1099000914557960212) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 9002902902068126203924) (lf 7449731119) (lf 7449731119)) (lf 10939293760))) (node (node (node (lf 11208302727) (lf 102265520603180) (lf 11208302727) (lf 11208302727)) (node (lf 16040452267) (lf 927840484519739432) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998018190) (lf 118760075132988) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9298289549712696230074) (lf 6936777503711955402790) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10805715081) (lf 138549404860480) (lf 10805715081) (lf 10805715081)) (node (lf 103915996881045) (lf 927853678659469356) (lf 103915996881045) (lf 103915996881045)) (node (lf 138003407855771) (lf 6789140484234552836104) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293443) (lf 7305757431078695960632) (lf 3293443) (lf 3293443))) (node (node (lf 8043618171440365453450) (lf 7600977371862391160848) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 9298086866831360507980) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911047) (lf 9003001974662858768392) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 1098999269853921372) (lf 3211591) (lf 3211591))) (node (node (lf 29140078370853) (lf 1080949679992406044) (lf 29140078370853) (lf 29140078370853)) (node (lf 113812943986823) (lf 1004423674189283364) (lf 113812943986823) (lf 113812943986823)) (node (lf 17248952557) (lf 7305658340891777351716) (lf 17248952557) (lf 17248952557)) (lf 981891930814890000))) (node (node (node (lf 79791760605864921497911300) (lf 878301994572759086) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92484965266054652776169490) (lf 131948912050216) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728595) (lf 1062957277017636932) (lf 1728595) (lf 1728595)) (node (lf 141304224719085) (lf 972885282792177702) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14161240211) (lf 981897981551394894) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 900818886352961588) (lf 101717107957911) (lf 101717107957911)) (node (lf 761885) (lf 9002758780282980319240) (lf 761885) (lf 761885)) (node (lf 3408159) (lf 9002902921859335503928) (lf 3408159) (lf 3408159))) (node (node (lf 121506840682645) (lf 109955994943512) (lf 121506840682645) (lf 121506840682645)) (node (lf 95509714830349899919687724) (lf 1004418174752014344) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15906726091) (lf 972868788909555732) (lf 15906726091) (lf 15906726091)) (lf 3408225)) (node (node (lf 56628540153895) (lf 7527082315773431414812) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270279) (lf 1004423674323501094) (lf 14564270279) (lf 14564270279)) (node (lf 16846315699) (lf 8707664933691781955620) (lf 16846315699) (lf 16846315699)) (lf 109964249595928))))) (node (node (node (node (node (lf 155653) (lf 117658683621400) (lf 155653) (lf 155653)) (node (lf 100617059360903) (lf 6863008536317934354460) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564270217) (lf 860288695306485802) (lf 14564270217) (lf 14564270217)) (node (lf 13724936101522781798452) (lf 7453313358275015016484) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 900799099506311300) (lf 918829992434565166) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 100617462112403) (lf 1135017065582231592) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089988771729391762) (lf 122610043633734) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104664527037) (lf 9002956955159259398182) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1946361877) (lf 1080981571400237142) (lf 1946361877) (lf 1946361877)) (node (lf 135801968320663) (lf 8043681235024925491252) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369885) (lf 7453250292487068925960) (lf 8389369885) (lf 8389369885)) (node (lf 3260709) (lf 9002956965054864048184) (lf 3260709) (lf 3260709))) (node (node (lf 14832345237) (lf 138546786926616) (lf 14832345237) (lf 14832345237)) (node (lf 139100905971869) (lf 860277698713649172) (lf 139100905971869) (lf 139100905971869)) (node (lf 16846250155) (lf 8117333085738890510356) (lf 16846250155) (lf 16846250155)) (lf 3162467))) (node (node (node (lf 1597579) (lf 1080971123422527516) (lf 1597579) (lf 1597579)) (node (lf 32438747488267) (lf 7896125283639350624284) (lf 32438747488267) (lf 32438747488267)) (node (lf 5167996997) (lf 882810542271004722) (lf 5167996997) (lf 5167996997)) (node (lf 16577896665) (lf 8117450188125295378468) (lf 16577896665) (lf 16577896665))) (node (node (lf 13758505099) (lf 1135014320561684532) (lf 13758505099) (lf 13758505099)) (node (lf 64325524299827) (lf 918833285130780716) (lf 64325524299827) (lf 64325524299827)) (node (lf 1540295949585891350) (lf 1098993770618060882) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2105583) (lf 8707709972986590625834) (lf 2105583) (lf 2105583))) (node (node (lf 12282159251) (lf 819734300642836496) (lf 12282159251) (lf 12282159251)) (node (lf 35737953443865) (lf 900822184887844922) (lf 35737953443865) (lf 35737953443865)) (node (lf 876647) (lf 7231970428395444469768) (lf 876647) (lf 876647)) (node (lf 3162419) (lf 972892980850081852) (lf 3162419) (lf 3162419))) (node (node (lf 1564827) (lf 1135006070465789976) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705601592) (lf 909832138022010900) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139104396091627) (lf 7231970434992514236436) (lf 139104396091627) (lf 139104396091627)) (lf 3375485))) (node (node (node (lf 1613957) (lf 117660831105064) (lf 1613957) (lf 1613957)) (node (lf 1351112876580225060) (lf 117653515894824) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 14832738501) (lf 945860937456959544) (lf 14832738501) (lf 14832738501)) (node (lf 8389615675) (lf 8707854084876131860516) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956871) (lf 1135009371618508858) (lf 9731956871) (lf 9731956871)) (node (lf 101716973740181) (lf 109955995140140) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133398278219) (lf 6789068426640514777096) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056881) (lf 9002857882564526833714) (lf 1056881) (lf 1056881))) (node (node (lf 6107389979) (lf 8855247882485865283600) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 1135039055815114816) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693637) (lf 8707754990291166740488) (lf 7315693637) (lf 7315693637)) (node (lf 3473729) (lf 1098997069488488516) (lf 3473729) (lf 3473729))) (node (node (lf 10805805200) (lf 1135017065582231576) (lf 10805805200) (lf 10805805200)) (node (lf 112163609419970) (lf 860288694903832612) (lf 112163609419970) (lf 112163609419970)) (node (lf 16040943823) (lf 990910675210174484) (lf 16040943823) (lf 16040943823)) (lf 107212047712272))) (node (node (node (lf 13355901063) (lf 109964249595948) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 100059853537320) (lf 131403384938639) (lf 131403384938639)) (node (lf 925775) (lf 1098983325056270396) (lf 925775) (lf 925775)) (node (lf 68727329366077) (lf 972878685722312742) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5570207763) (lf 927851487487967304) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759972) (lf 1080983764853276716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956933029609626) (lf 8117306057544056471560) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277077) (lf 8707709980683172020280) (lf 3277077) (lf 3277077))) (node (node (lf 10478164982626875818004) (lf 9298086833846011674640) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 35738221977645) (lf 860268901815189512) (lf 35738221977645) (lf 35738221977645)) (node (lf 1974503) (lf 6936714443421567451156) (lf 1974503) (lf 1974503)) (lf 3244369)) (node (node (lf 88255274378863047984037892) (lf 85766202294300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 860285396503117862) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852679219) (lf 6789167521225479897124) (lf 7852679219) (lf 7852679219)) (lf 107212852920344)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620666974236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 8855274910680699322396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233316286277107722) (lf 909832139498405930) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554908754100) (lf 9002839860469435924516) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 109960827576452) (lf 981880387217866798) (lf 109960827576452) (lf 109960827576452)) (node (lf 6863008549520194945170) (lf 1135019264605519912) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7852499027) (lf 118760813355082) (lf 7852499027) (lf 7852499027)) (node (lf 9445872513900345131196) (lf 6936804527508742930474) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99516339626131) (lf 79167521751056) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 7896125296833490157620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053652125) (lf 9002776794681489833992) (lf 139103053652125) (lf 139103053652125)) (node (lf 3424553) (lf 8707854095871248138296) (lf 3424553) (lf 3424553))) (node (node (lf 270363) (lf 4295327768) (lf 270363) (lf 270363)) (node (lf 138551150198940) (lf 860280997248581652) (lf 138551150198940) (lf 138551150198940)) (node (lf 62129722662957) (lf 7748434233061047418900) (lf 62129722662957) (lf 62129722662957)) (lf 3309933))) (node (node (node (lf 1409359877) (lf 107214061027368) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 8043708243428550230044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710789) (lf 118760075051058) (lf 59928551710789) (lf 59928551710789)) (node (lf 2105589) (lf 972886382169604132) (lf 2105589) (lf 2105589))) (node (node (lf 13758603409) (lf 900827140072210486) (lf 13758603409) (lf 13758603409)) (node (lf 33538930286629) (lf 1080962874132037676) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748119) (lf 129756869156972) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056431) (lf 9002893906963499352106) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 927820693310341136) (lf 14429905047) (lf 14429905047)) (node (lf 33539064487979) (lf 7527172404258653405242) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 972880882732335112) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 8707854098070271393852) (lf 3424565) (lf 3424565))) (node (node (lf 1826967) (lf 927841584031383576) (lf 1826967) (lf 1826967)) (node (lf 565315) (lf 118760074805268) (lf 565315) (lf 565315)) (node (lf 1135039063399416012) (lf 8707709960891962720276) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3359103))) (node (node (node (lf 1105927) (lf 131954482479144) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 95661806960680) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 1004423675531460664) (lf 1695823) (lf 1695823)) (node (lf 16980599003) (lf 6936741474914936373286) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706443) (lf 113260637044800) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573461) (lf 131948912050220) (lf 134702322573461) (lf 134702322573461)) (node (lf 12765696388194831515674) (lf 7453151213295266594824) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249050865) (lf 9002920932959310135346) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550643867) (lf 927820693310537744) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 9298077857433082495048) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6778560549) (lf 9002920909869565952008) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 1062968272603676742) (lf 3178821) (lf 3178821))) (node (node (lf 352291) (lf 1135019264605519896) (lf 352291) (lf 352291)) (node (lf 112163408068740) (lf 882810541331480612) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040714415) (lf 9003001981259928535060) (lf 16040714415) (lf 16040714415)) (lf 837759150552727568))) (node (node (node (lf 22541666164741) (lf 117658683621420) (lf 22541666164741) (lf 22541666164741)) (node (lf 1966254) (lf 1080963973643681832) (lf 1966254) (lf 1966254)) (node (lf 5167980561) (lf 1004413780731969604) (lf 5167980561) (lf 5167980561)) (node (lf 114852675792889672121417788) (lf 7231970444888118886438) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10134659219) (lf 1135017068199903304) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 8043600166933097791534) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241869901) (lf 6936723444023752441864) (lf 6241869901) (lf 6241869901)) (node (lf 3490073) (lf 7748515317645549535288) (lf 3490073) (lf 3490073))) (node (node (lf 10478164998020239958036) (lf 85766202163224) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 68723839311917) (lf 860278797419986952) (lf 68723839311917) (lf 68723839311917)) (node (lf 16108011720) (lf 8117306064141126238228) (lf 16108011720) (lf 16108011720)) (lf 3408215)) (node (node (lf 11074289796) (lf 963856087935975452) (lf 11074289796) (lf 11074289796)) (node (lf 4899528773) (lf 891817740720455718) (lf 4899528773) (lf 4899528773)) (node (lf 16577896691) (lf 8117333094534983532580) (lf 16577896691) (lf 16577896691)) (lf 107214463729688)))) (node (node (node (node (lf 1335429) (lf 783715955829489692) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 1080949679992602652) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455051) (lf 122610043404330) (lf 113813212455051) (lf 113813212455051)) (node (lf 2023655) (lf 972880884611383332) (lf 2023655) (lf 2023655))) (node (node (lf 1171595) (lf 1135014320159031342) (lf 1171595) (lf 1171595)) (node (lf 8929061901273685835922) (lf 1135039055815114792) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852417045) (lf 1062972121162809418) (lf 7852417045) (lf 7852417045)) (node (lf 9445872510601273245884) (lf 8117396148228301717546) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 98966516703378) (lf 1134986279256260624) (lf 98966516703378) (lf 98966516703378)) (node (lf 31339772813353) (lf 8855364995867386429492) (lf 31339772813353) (lf 31339772813353)) (node (lf 138553297830044) (lf 6936804508817045258248) (lf 138553297830044) (lf 138553297830044)) (node (lf 3260715) (lf 7453367414664683094076) (lf 3260715) (lf 3260715))) (node (node (lf 221199) (lf 131948911886360) (lf 221199) (lf 221199)) (node (lf 532543) (lf 860288693830090772) (lf 532543) (lf 532543)) (node (lf 68726792429613) (lf 7231952420594004721684) (lf 68726792429613) (lf 68726792429613)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 102265520603176) (lf 4630683653) (lf 4630683653)) (node (lf 1053944579064422562) (lf 95660598984744) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7315628109) (lf 1062954527366152242) (lf 7315628109) (lf 7315628109)) (node (lf 2007225) (lf 8117477209723059650596) (lf 2007225) (lf 2007225))) (node (node (lf 112160656195722) (lf 1135007172595253302) (lf 112160656195722) (lf 112160656195722)) (node (lf 64325255864357) (lf 900819985864507436) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571270) (lf 1062972122370768988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023647) (lf 8707854088174666743850) (lf 2023647) (lf 2023647))) (node (node (lf 31337759285257) (lf 918813493921415184) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 927851479636181056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 7305793433487435923464) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 9002902928456405270596) (lf 3391803) (lf 3391803))) (node (node (lf 2214830105) (lf 112155286831128) (lf 2214830105) (lf 2214830105)) (node (lf 1614019) (lf 1062954525352886292) (lf 1614019) (lf 1614019)) (node (lf 138554573168844) (lf 8117450179329202356244) (lf 138554573168844) (lf 138554573168844)) (lf 89620667195420))) (node (node (node (lf 4765048839) (lf 95662008287276) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 98960341893160) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998051014) (lf 1004410481660166204) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846250203) (lf 972870989140803622) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187857) (lf 119859854393408) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 981894675969933356) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733373595) (lf 8707529810309797806088) (lf 121510733373595) (lf 121510733373595)) (node (lf 3219847) (lf 9003001997752602951730) (lf 3219847) (lf 3219847))) (node (node (lf 12550627467) (lf 8043681215233716191248) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026781) (lf 8855419050058031251528) (lf 35738222026781) (lf 35738222026781)) (node (lf 2023655) (lf 990910674404868104) (lf 2023655) (lf 2023655)) (node (lf 3293509) (lf 1098997070428012626) (lf 3293509) (lf 3293509))) (node (node (lf 1400995) (lf 900805692213231644) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 118760074936356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194349) (lf 6789149506826970382372) (lf 16175194349) (lf 16175194349)) (lf 900827137522073616))) (node (node (node (lf 40134926082057) (lf 138549404860460) (lf 40134926082057) (lf 40134926082057)) (node (lf 1966224) (lf 112155286831144) (lf 1966224) (lf 1966224)) (node (lf 598033) (lf 122610043617348) (lf 598033) (lf 598033)) (node (lf 139105067180253) (lf 7305793449980110340134) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12013723795) (lf 1080976073842098252) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258023) (lf 819754092523339828) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605853) (lf 972868788104249352) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490077) (lf 9002893914660080746552) (lf 3490077) (lf 3490077))) (node (node (lf 14832345243) (lf 98959536488472) (lf 14832345243) (lf 14832345243)) (node (lf 68723570810909) (lf 882810539452432392) (lf 68723570810909) (lf 68723570810909)) (node (lf 7181262891) (lf 6936723450620822208532) (lf 7181262891) (lf 7181262891)) (lf 3490139)) (node (node (lf 30239724216359) (lf 6715398554930970476572) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 118760074952742) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577880275) (lf 7231925407792333471780) (lf 16577880275) (lf 16577880275)) (lf 107214866432024)))) (node (node (node (node (lf 1335431) (lf 107212853215260) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 8043681221830785957916) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 1098983323848310826) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781975) (lf 7305793448880598712356) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476787339) (lf 927840490224205876) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579221) (lf 819754091852234796) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852302357) (lf 122610043732050) (lf 7852302357) (lf 7852302357)) (node (lf 1007727) (lf 7305757423382114566186) (lf 1007727) (lf 1007727))) (node (node (lf 1237015) (lf 7526974222785304559632) (lf 1237015) (lf 1237015)) (node (lf 31339772715033) (lf 900819985864589366) (lf 31339772715033) (lf 31339772715033)) (node (lf 193522637176864) (lf 972878683709046792) (lf 193522637176864) (lf 193522637176864)) (node (lf 3457325) (lf 972886383780216892) (lf 3457325) (lf 3457325))) (node (node (lf 1564833) (lf 98960341893144) (lf 1564833) (lf 1564833)) (node (lf 1564859) (lf 882810540257738772) (lf 1564859) (lf 1564859)) (node (lf 110016382146554406048989228) (lf 972878684514353172) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 109964249595944) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898341) (lf 4295327784) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980293) (lf 1004406083345154104) (lf 13758980293) (lf 13758980293)) (node (lf 1777849) (lf 9002956954059747770404) (lf 1777849) (lf 1777849))) (node (node (lf 3154255887) (lf 918836589504331834) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299797) (lf 918836583665713196) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798001593970114710) (lf 1099008066416705644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445859000902036996286) (lf 8117396152626348228658) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10330428900450345582600) (lf 810727102059282448) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138001394393259) (lf 927853678659469376) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990819) (lf 8117450172732132589576) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 8707809066472044118084) (lf 3350935) (lf 3350935))) (node (node (lf 4362346521) (lf 918844280247222296) (lf 4362346521) (lf 4362346521)) (node (lf 1613893) (lf 860278799299035172) (lf 1613893) (lf 1613893)) (node (lf 16175194347) (lf 9002920916466635718676) (lf 16175194347) (lf 16175194347)) (lf 119857706909763))) (node (node (node (lf 13355786375) (lf 102259078152236) (lf 13355786375) (lf 13355786375)) (node (lf 11745419407) (lf 981883680853491752) (lf 11745419407) (lf 11745419407)) (node (lf 8781650092016033906830) (lf 122610043551804) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2072701) (lf 9002812839971183280166) (lf 2072701) (lf 2072701))) (node (node (lf 1187977) (lf 138551552344128) (lf 1187977) (lf 1187977)) (node (lf 134702859460773) (lf 981896874993221676) (lf 134702859460773) (lf 134702859460773)) (node (lf 138003407790235) (lf 6936714436824497684488) (lf 138003407790235) (lf 138003407790235)) (node (lf 3178761) (lf 7453331383668640809016) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 8043699229632225706000) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 8855419052257054507084) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911015) (lf 9003074032256896827400) (lf 16040911015) (lf 16040911015)) (node (lf 3227975) (lf 1099008065946943596) (lf 3227975) (lf 3227975))) (node (node (lf 55528357437477) (lf 1134992876326158364) (lf 55528357437477) (lf 55528357437477)) (node (lf 118210990497927) (lf 1062954526426628132) (lf 118210990497927) (lf 118210990497927)) (node (lf 1974509) (lf 972868789983297572) (lf 1974509) (lf 1974509)) (lf 1080971122617221136))) (node (node (node (lf 79791760605869319544422404) (lf 837765199141748782) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92487031319406406334308386) (lf 138546787123240) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 6107619411) (lf 1062972120760156228) (lf 6107619411) (lf 6107619411)) (node (lf 141304224719037) (lf 8707745999584586399782) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14161436819) (lf 1080977171206242382) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 918833285130879028) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369933) (lf 6789167505832317108232) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 972888582535069752) (lf 3490079) (lf 3490079))) (node (node (lf 12684894365) (lf 112155286634520) (lf 12684894365) (lf 12684894365)) (node (lf 95509714816837451367415836) (lf 122610043125768) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15906726059) (lf 9002758786880050085908) (lf 15906726059) (lf 15906726059)) (lf 3440993)) (node (node (lf 30239724199943) (lf 7600869292068403839004) (lf 30239724199943) (lf 30239724199943)) (node (lf 13490512009) (lf 1062954526560845862) (lf 13490512009) (lf 13490512009)) (node (lf 16309182643) (lf 9002812838871671652388) (lf 16309182643) (lf 16309182643)) (lf 112161125400600))))) (node (node (node (node (node (lf 90119) (lf 117660831105048) (lf 90119) (lf 90119)) (node (lf 127005875364007) (lf 837755296893321244) (lf 127005875364007) (lf 127005875364007)) (node (lf 972888033719779464) (lf 860290894329774122) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16980549875) (lf 972878685588095012) (lf 16980549875) (lf 16980549875))) (node (node (lf 900799099506311300) (lf 927837191689322542) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 133602945179827) (lf 927853678659469352) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089990970752647314) (lf 1004423676470984774) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104664395965) (lf 1062968270456193062) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3556974613) (lf 1080983768276009050) (lf 3556974613) (lf 3556974613)) (node (lf 7010591510958326464662) (lf 8855337974269622157364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766861) (lf 972870987127537672) (lf 139103053766861) (lf 139103053766861)) (node (lf 3309861) (lf 990910677626093624) (lf 3309861) (lf 3309861))) (node (node (lf 121508719730837) (lf 98959536521240) (lf 121508719730837) (lf 121508719730837)) (node (lf 103916332548252) (lf 1004392886789505044) (lf 103916332548252) (lf 103916332548252)) (node (lf 15772246187) (lf 9002776801278559600660) (lf 15772246187) (lf 15772246187)) (lf 3342691))) (node (node (node (lf 1335443) (lf 1134996726765027356) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 8043699236229295472668) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241755211) (lf 1004411580500721714) (lf 6241755211) (lf 6241755211)) (node (lf 16577896633) (lf 8707745998485074772004) (lf 16577896633) (lf 16577896633))) (node (node (lf 13758603403) (lf 837769597188259894) (lf 13758603403) (lf 13758603403)) (node (lf 29140480991253) (lf 927840484519739436) (lf 29140480991253) (lf 29140480991253)) (node (lf 1540295949585793046) (lf 1099000918718709842) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 2105567) (lf 7305793452179133595690) (lf 2105567) (lf 2105567))) (node (node (lf 14429642899) (lf 79169132494864) (lf 14429642899) (lf 14429642899)) (node (lf 12416639157) (lf 918836583665762362) (lf 12416639157) (lf 12416639157)) (node (lf 942183) (lf 7305757404690416893960) (lf 942183) (lf 942183)) (node (lf 3227955) (lf 990910677894529084) (lf 3227955) (lf 3227955))) (node (node (lf 1826971) (lf 100059853537304) (lf 1826971) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 1004413777510744084) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132507057873101) (lf 7305757411287486660628) (lf 132507057873101) (lf 132507057873101)) (lf 3391869))) (node (node (node (lf 11074183301) (lf 119857706909736) (lf 11074183301) (lf 11074183301)) (node (lf 1351139265865949226) (lf 119852807585832) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 15906480325) (lf 1004418177973239864) (lf 15906480325) (lf 15906480325)) (node (lf 8255135803) (lf 9003001990056021557284) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745239183) (lf 109964249595968) (lf 11745239183) (lf 11745239183)) (node (lf 134702591025331) (lf 112155286831148) (lf 134702591025331) (lf 134702591025331)) (node (lf 12765696388745191374922) (lf 6936642379230459625480) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8657969217) (lf 972885283597484082) (lf 8657969217) (lf 8657969217))) (node (node (lf 85232590957988797898440714) (lf 837748699823554576) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9224227824150620029098) (lf 7600977402648716738632) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693605) (lf 9002902895471056437256) (lf 7315693605) (lf 7315693605)) (node (lf 3506497) (lf 8707854102468317904964) (lf 3506497) (lf 3506497))) (node (node (lf 1335331) (lf 927853678659469336) (lf 1335331) (lf 1335331)) (node (lf 918844288368394372) (lf 1004403882979688484) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040943791) (lf 1062968269248233492) (lf 16040943791) (lf 16040943791)) (lf 878297594512916496))) (node (node (node (lf 13356032135) (lf 112161125400620) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 900819985864507432) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 647185) (lf 1099000917242314812) (lf 647185) (lf 647185)) (node (lf 68727329235005) (lf 8117396146029278461990) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3422740499) (lf 981894683016511560) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424759956) (lf 1135039055815114796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956382669815962) (lf 8707601867903835865096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293461) (lf 9002857885863061717048) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736280084) (lf 9298140877041540218896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221977629) (lf 1004384089891045384) (lf 35738221977629) (lf 35738221977629)) (node (lf 16175128777) (lf 7231862348601457147924) (lf 16175128777) (lf 16175128777)) (lf 3293521)) (node (node (lf 88255274414891845003001860) (lf 900805692213264412) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 860288695038050342) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986896947) (lf 6936741473815424745508) (lf 7986896947) (lf 7986896947)) (lf 13086556184)))) (node (node (node (node (lf 1106053) (lf 107212853018652) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 9297996768450533867548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 945860936517435434) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 7231970443788607258660) (lf 2023543) (lf 2023543))) (node (node (lf 1138699) (lf 981891932828155950) (lf 1138699) (lf 1138699)) (node (lf 8929061901273753084066) (lf 981897974504865832) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6241804309) (lf 122610043666506) (lf 6241804309) (lf 6241804309)) (node (lf 9445872513900345000124) (lf 7231952432688632627242) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99516339626117) (lf 79167790186512) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 8043699249423435006004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553297944780) (lf 972875385174114312) (lf 138553297944780) (lf 138553297944780)) (node (lf 3506473) (lf 9003002001051137835064) (lf 3506473) (lf 3506473))) (node (node (lf 270359) (lf 109955994976280) (lf 270359) (lf 270359)) (node (lf 1135011022429913244) (lf 1004396185324437524) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 68727060930637) (lf 972875385979420692) (lf 68727060930637) (lf 68727060930637)) (lf 3342701))) (node (node (node (lf 2483101701) (lf 98966985670696) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532266470469812234) (lf 8855364982673246896156) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59929625469003) (lf 122610043469874) (lf 59929625469003) (lf 59929625469003)) (node (lf 17248985305) (lf 8707755005684329529380) (lf 17248985305) (lf 17248985305))) (node (node (lf 85771571773572) (lf 927848737836482614) (lf 85771571773572) (lf 85771571773572)) (node (lf 33538930286613) (lf 1135006070465789996) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 129757339123820) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056415) (lf 8707755008982864412714) (lf 2056415) (lf 2056415))) (node (node (lf 963870385950048390) (lf 1080943082922639376) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064422427) (lf 9298059835337991585850) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990887) (lf 8117414143935113560072) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 9003002003250161090620) (lf 3359031) (lf 3359031))) (node (node (lf 1564815) (lf 1080963973643681816) (lf 1564815) (lf 1564815)) (node (lf 581699) (lf 122610043224084) (lf 581699) (lf 581699)) (node (lf 138554573168874) (lf 9002857866071852417044) (lf 138554573168874) (lf 138554573168874)) (lf 3383707))) (node (node (node (lf 1543577607) (lf 138549404860456) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810471) (lf 900815587817930792) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302214727) (lf 1062954527768805432) (lf 5302214727) (lf 5302214727)) (node (lf 16980598971) (lf 7231889380094826070054) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745222791) (lf 113262784528448) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447589) (lf 138546787123244) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510733439179) (lf 7748299118475156291592) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105585) (lf 9002956961756329164850) (lf 2105585) (lf 2105585))) (node (node (lf 14698127515) (lf 1134986279256588304) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 8043708267617806041160) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 8117513223126915891208) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 1062968272872112202) (lf 3195205) (lf 3195205))) (node (node (lf 417827) (lf 1080977167783411736) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1004410480049553444) (lf 1630279) (lf 1630279)) (node (lf 8855513644349823500462) (lf 9003074038853966594068) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 89619861864464))) (node (node (node (lf 22541666230281) (lf 117660831105068) (lf 22541666230281) (lf 22541666230281)) (node (lf 16107552912) (lf 102258876825640) (lf 16107552912) (lf 16107552912)) (node (lf 925773) (lf 945863686705791044) (lf 925773) (lf 925773)) (node (lf 114852675792886373586534460) (lf 972880884745601062) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10403094675) (lf 927853684363739212) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 9297996778346138517550) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 7231871349203642138632) (lf 8389369947) (lf 8389369947)) (node (lf 3277083) (lf 972885284000137272) (lf 3277083) (lf 3277083))) (node (node (lf 10537361557) (lf 918820090991050776) (lf 10537361557) (lf 10537361557)) (node (lf 68723839311901) (lf 860280996443275272) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925227) (lf 8707601874500905631764) (lf 1925227) (lf 1925227)) (lf 3424599)) (node (node (lf 98967120789636) (lf 981870486713892892) (lf 98967120789636) (lf 98967120789636)) (node (lf 40136939708425) (lf 909832139229970470) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846332147) (lf 8707628904894762926116) (lf 16846332147) (lf 16846332147)) (lf 100066497314840)))) (node (node (node (node (lf 1597573) (lf 819744752848519196) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 1134992876326354972) (lf 31338833174537) (lf 31338833174537)) (node (lf 129207314800843) (lf 990896932791222314) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023639) (lf 8117414159328276348964) (lf 2023639) (lf 2023639))) (node (node (lf 1269899) (lf 819754099167117364) (lf 1269899) (lf 1269899)) (node (lf 1482805) (lf 819750793317302316) (lf 1482805) (lf 1482805)) (node (lf 7852499013) (lf 1098989372571549770) (lf 7852499013) (lf 7852499013)) (node (lf 1056891) (lf 8707691958588081111082) (lf 1056891) (lf 1056891))) (node (node (lf 98966046916740) (lf 702640709660016656) (lf 98966046916740) (lf 98966046916740)) (node (lf 31339772813337) (lf 9298086853637220974644) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827035) (lf 7231952413996934955016) (lf 1827035) (lf 1827035)) (node (lf 3309867) (lf 972885284268572732) (lf 3309867) (lf 3309867))) (node (node (lf 10551816850932691550222) (lf 138546786959384) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 516155) (lf 1004403881905946644) (lf 516155) (lf 516155)) (node (lf 68726792233005) (lf 7305739396888977145876) (lf 68726792233005) (lf 68726792233005)) (lf 3539313))) (node (node (node (lf 4630814725) (lf 107214866432040) (lf 4630814725) (lf 4630814725)) (node (lf 1053937981793255562) (lf 98959536521256) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59929625468997) (lf 1062972119552196658) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443449529) (lf 8707773020082839044132) (lf 16443449529) (lf 16443449529))) (node (node (lf 112160656146564) (lf 102265520652346) (lf 112160656146564) (lf 112160656146564)) (node (lf 64325255864341) (lf 1080963973643681836) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191327264458147414166) (lf 1098999268176199772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023615) (lf 6936804531906789441586) (lf 2023615) (lf 2023615))) (node (node (lf 10330428900450345598996) (lf 927820693310373904) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94905178124558541550600218) (lf 981894675969933376) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 7453367386077380771848) (lf 1925315) (lf 1925315)) (node (lf 3473723) (lf 8707773037675025088580) (lf 3473723) (lf 3473723))) (node (node (lf 2214830097) (lf 113254932676632) (lf 2214830097) (lf 2214830097)) (node (lf 1630403) (lf 1062972117538930708) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 9002893894868871446548) (lf 1957999) (lf 1957999)) (lf 100066497421366))) (node (node (node (lf 9597689991) (lf 98966985670700) (lf 9597689991) (lf 9597689991)) (node (lf 11745452199) (lf 900818886352863272) (lf 11745452199) (lf 11745452199)) (node (lf 999912930287337614) (lf 945860937725395004) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846250171) (lf 8117333095634495160358) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187983) (lf 131952334995520) (lf 1187983) (lf 1187983)) (node (lf 134702591025317) (lf 1080973869248479276) (lf 134702591025317) (lf 134702591025317)) (node (lf 138003407855819) (lf 9002677715489687502856) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260675) (lf 9003074055346641010738) (lf 3260675) (lf 3260675))) (node (node (lf 14698111115) (lf 8855337954478412857360) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311931) (lf 9298239987019668127816) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892551) (lf 1062968268442927112) (lf 1892551) (lf 1892551)) (node (lf 3342661) (lf 9003002015344788996178) (lf 3342661) (lf 3342661))) (node (node (lf 1466531) (lf 918820090991149084) (lf 1466531) (lf 1466531)) (node (lf 118211393167559) (lf 122610043355172) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194349) (lf 6936723459416915230756) (lf 16175194349) (lf 16175194349)) (lf 927831143100301328))) (node (node (node (lf 79790579942186610048679940) (lf 810743601377476654) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1466419) (lf 113254932676648) (lf 1466419) (lf 1466419)) (node (lf 925713) (lf 990899682979577924) (lf 925713) (lf 925713)) (node (lf 139105067180221) (lf 7453367402570055188518) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14161207443) (lf 963883583041880142) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 837768491032854580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761933) (lf 8117315064743311228936) (lf 761933) (lf 761933)) (node (lf 3522845) (lf 972886383511781432) (lf 3522845) (lf 3522845))) (node (node (lf 121508719730843) (lf 100059182333976) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570745373) (lf 1004410478170505224) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040960235) (lf 7231871355800711905300) (lf 16040960235) (lf 16040960235)) (lf 3318163)) (node (node (lf 25841275035655) (lf 6862999529118679597084) (lf 25841275035655) (lf 25841275035655)) (node (lf 13490512069) (lf 122610043371558) (lf 13490512069) (lf 13490512069)) (node (lf 16577880243) (lf 972875387053162532) (lf 16577880243) (lf 16577880243)) (lf 10939269144)))) (node (node (node (node (lf 1597575) (lf 927831143905607708) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 8855337961075482624028) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058123378647646346) (lf 1004403883919212594) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577781943) (lf 7453367401470543560740) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476885643) (lf 927848737702264884) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864371) (lf 837768490630152236) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 990907379560972370) (lf 1761367) (lf 1761367)) (node (lf 14093889000144529899582) (lf 7453331375972059414570) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 3691192343) (lf 9297861653864642740240) (lf 3691192343) (lf 3691192343)) (node (lf 35737953542185) (lf 918834384642506806) (lf 35737953542185) (lf 35737953542185)) (node (lf 843877) (lf 8117396129536604045320) (lf 843877) (lf 843877)) (node (lf 3359023) (lf 8707755018878469062716) (lf 3359023) (lf 3359023))) (node (node (lf 1826977) (lf 900818886352863256) (lf 1826977) (lf 1826977)) (node (lf 1564855) (lf 1004410478975811604) (lf 1564855) (lf 1564855)) (node (lf 110016824881924623630434348) (lf 8117396136133673811988) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 112161125400616) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 109955994976296) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960629963) (lf 882810542673657912) (lf 130306960629963) (lf 130306960629963)) (node (lf 1153056760913395896) (lf 990910676283916324) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 5301739535) (lf 927843788759089210) (lf 5301739535) (lf 5301739535)) (node (lf 64324987297813) (lf 981886979388424236) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384969) (lf 6051198663690790535176) (lf 14564384969) (lf 14564384969)) (node (lf 8658067569) (lf 9002839868166017318962) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 7379508356586416799760) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 1080976068271767616) (lf 138001394393243) (lf 138001394393243)) (node (lf 1597603) (lf 8707745983091911983112) (lf 1597603) (lf 1597603)) (node (lf 3375425) (lf 9002956971651933814852) (lf 3375425) (lf 3375425))) (node (node (lf 270361) (lf 927851479636181016) (lf 270361) (lf 270361)) (node (lf 5167980613) (lf 860280998322323492) (lf 5167980613) (lf 5167980613)) (node (lf 16175194343) (lf 972892978165727252) (lf 16175194343) (lf 16175194343)) (lf 107212047581200))) (node (node (node (lf 11208351879) (lf 10939269164) (lf 11208351879) (lf 11208351879)) (node (lf 16040452263) (lf 1080962874132037672) (lf 16040452263) (lf 16040452263)) (node (lf 647245) (lf 990896933999181884) (lf 647245) (lf 647245)) (node (lf 68727732019261) (lf 6936804525309719674918) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319057) (lf 918844286085726280) (lf 1319057) (lf 1319057)) (node (lf 134702859460757) (lf 1080976068271767596) (lf 134702859460757) (lf 134702859460757)) (node (lf 9224371956933029675210) (lf 7231862342004387381256) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 7748479288848530505784) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477269) (lf 8855355968876922372112) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064438813) (lf 9298140910026889052236) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577781959) (lf 6125057704176870785044) (lf 16577781959) (lf 16577781959)) (lf 3162443)) (node (node (lf 55528894308389) (lf 810733698323677212) (lf 55528894308389) (lf 55528894308389)) (node (lf 118211393151111) (lf 1098983323445657636) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105585) (lf 8117315080136474017828) (lf 2105585) (lf 2105585)) (lf 1134996725959720976))) (node (node (node (lf 110510650499207) (lf 95668450885678) (lf 110510650499207) (lf 110510650499207)) (node (lf 92487031301390908245950482) (lf 918844280247222312) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605361377491) (lf 1098986074036666436) (lf 133605361377491) (lf 133605361377491)) (node (lf 141304224653501) (lf 9002893904764476096550) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1220629) (lf 1080977173353726030) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 1080962874132135988) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241755165) (lf 6936741458422261956616) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 8707773031077955321912) (lf 3178789) (lf 3178789))) (node (node (lf 14832378013) (lf 113254932480024) (lf 14832378013) (lf 14832378013)) (node (lf 103916399665309) (lf 1004423672310235144) (lf 103916399665309) (lf 103916399665309)) (node (lf 16040943819) (lf 6789167512429386874900) (lf 16040943819) (lf 16040943819)) (lf 3473761)) (node (node (lf 56628540203047) (lf 8043591149838238384156) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270277) (lf 1098983323579875366) (lf 14564270277) (lf 14564270277)) (node (lf 9224480056519836713138) (lf 6936804524210208047140) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 112163272884248))))) (node (node (node (node (node (lf 155655) (lf 131954482479128) (lf 155655) (lf 155655)) (node (lf 819750800901554310) (lf 7379535384781250838556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 882810541734133802) (lf 1663051) (lf 1663051)) (node (lf 16443662517) (lf 8117396144929766834212) (lf 16443662517) (lf 16443662517))) (node (node (lf 109960357789828) (lf 927848737299611694) (lf 109960357789828) (lf 109960357789828)) (node (lf 102816619585683) (lf 981896874993221672) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 1099000917913403462) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104127525053) (lf 1098997067475222566) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3557007381) (lf 1080983770423492698) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651925158) (lf 9298059832039456702516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733389981) (lf 8117333079141820743688) (lf 121510733389981) (lf 121510733389981)) (node (lf 3326245) (lf 1062968271664152632) (lf 3326245) (lf 3326245))) (node (node (lf 14832607389) (lf 100059182366744) (lf 14832607389) (lf 14832607389)) (node (lf 138551150198964) (lf 860278798225293332) (lf 138551150198964) (lf 138551150198964)) (node (lf 9224444023324234301610) (lf 6789203541226405904404) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178861))) (node (node (node (lf 1597587) (lf 10939105320) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 8855355975473992138780) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7315497035) (lf 1004413779524010034) (lf 7315497035) (lf 7315497035)) (node (lf 2023641) (lf 9002893903664964468772) (lf 2023641) (lf 2023641))) (node (node (lf 10537279621) (lf 100066497396790) (lf 10537279621) (lf 10537279621)) (node (lf 64324987412517) (lf 963869282075574316) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 120960776134748) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105535) (lf 972885283060613162) (lf 2105535) (lf 2105535))) (node (node (lf 12282159239) (lf 900799095143464976) (lf 12282159239) (lf 12282159239)) (node (lf 12416630964) (lf 1080966172667019322) (lf 12416630964) (lf 12416630964)) (node (lf 942187) (lf 7453331357280361742344) (lf 942187) (lf 942187)) (node (lf 3277107) (lf 1062968271932588092) (lf 3277107) (lf 3277107))) (node (node (lf 1237135) (lf 900819985864507416) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705601568) (lf 945860935041040404) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139104127639757) (lf 7453331363877431509012) (lf 139104127639757) (lf 139104127639757)) (lf 3416479))) (node (node (node (lf 13221666949) (lf 119859854393384) (lf 13221666949) (lf 13221666949)) (node (lf 1351139265865949220) (lf 131948911886376) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 15906611405) (lf 118760075100216) (lf 15906611405) (lf 15906611405)) (node (lf 16980599027) (lf 9003074047650059616292) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892722831) (lf 112161125400640) (lf 13892722831) (lf 13892722831)) (node (lf 103915996995733) (lf 113254932676652) (lf 103915996995733) (lf 103915996995733)) (node (lf 12765696388745191374874) (lf 7231790284410349322248) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056833) (lf 9002893911361545863218) (lf 1056833) (lf 1056833))) (node (node (lf 10537361555) (lf 9297996761853464100880) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 8043699260418551283784) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564549) (lf 972888579313844232) (lf 7852564549) (lf 7852564549)) (node (lf 3522881) (lf 9003002007648207601732) (lf 3522881) (lf 3522881))) (node (node (lf 303139) (lf 981896874993221656) (lf 303139) (lf 303139)) (node (lf 918844288368394372) (lf 860290893927120932) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911055) (lf 1098997066267262996) (lf 16040911055) (lf 16040911055)) (lf 878300893047848976))) (node (node (node (lf 7305658333200028598407) (lf 113260637044780) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174669969) (lf 918834384642424872) (lf 16174669969) (lf 16174669969)) (node (lf 7583948817) (lf 1004411581708681284) (lf 7583948817) (lf 7583948817)) (node (lf 68726792364093) (lf 8707691956389057855526) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422773267) (lf 1080973872671359048) (lf 3422773267) (lf 3422773267)) (node (lf 9002839869819446395028) (lf 6715425586424339398702) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810525) (lf 9002749773083725561864) (lf 1810525) (lf 1810525)) (node (lf 3375385) (lf 7305793459875714990136) (lf 3375385) (lf 3375385))) (node (node (lf 10478164998020239958042) (lf 85764859985944) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723839311925) (lf 860277697908342792) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892553) (lf 7748371182666264117268) (lf 1892553) (lf 1892553)) (lf 3342673)) (node (node (lf 88255274414894044026257412) (lf 918820090991181852) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466157489704943750) (lf 860290894061338662) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255332403) (lf 7231889378995314442276) (lf 8255332403) (lf 8255332403)) (lf 10939105304)))) (node (node (node (node (lf 1138821) (lf 89620667007004) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 900805692213428252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 1004418177033715754) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986667575) (lf 7305757420083579682852) (lf 7986667575) (lf 7986667575))) (node (node (lf 2885902347) (lf 1080971124630487086) (lf 2885902347) (lf 2885902347)) (node (lf 8929043885775664726162) (lf 1080977167783411752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852417093) (lf 1004423676739420234) (lf 7852417093) (lf 7852417093)) (node (lf 9445872513899808129212) (lf 7305739408983605051434) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 810733704834072708) (lf 810727101253746704) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 8855355988668131672116) (lf 1515577) (lf 1515577)) (node (lf 121510666272924) (lf 8707664918298619166728) (lf 121510666272924) (lf 121510666272924)) (node (lf 3162411) (lf 9003074058645175894072) (lf 3162411) (lf 3162411))) (node (node (lf 270351) (lf 112155286667288) (lf 270351) (lf 270351)) (node (lf 138551150149788) (lf 860285395295158292) (lf 138551150149788) (lf 138551150149788)) (node (lf 68727060930605) (lf 9002812830075578630164) (lf 68727060930605) (lf 68727060930605)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 107214463729704) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649227) (lf 8855419025868775440412) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241755205) (lf 990896933328093234) (lf 6241755205) (lf 6241755205)) (node (lf 17248985273) (lf 7748542328248197529636) (lf 17248985273) (lf 17248985273))) (node (node (lf 918820095555354756) (lf 981884785264377910) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 64325524332597) (lf 837769590141796396) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311441649815) (lf 134154915668084) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056383) (lf 8707773023381373927466) (lf 2056383) (lf 2056383))) (node (node (lf 13745439023113) (lf 810727101253910544) (lf 13745439023113) (lf 13745439023113)) (node (lf 32439015923739) (lf 9298077849736501100602) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892547) (lf 8707709954294892953608) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 972886384317087812) (lf 3424567) (lf 3424567))) (node (node (lf 1826959) (lf 918836583665713176) (lf 1826959) (lf 1826959)) (node (lf 614467) (lf 990896931314827284) (lf 614467) (lf 614467)) (node (lf 131957302051020) (lf 7748515297854340235284) (lf 131957302051020) (lf 131957302051020)) (lf 3506559))) (node (node (node (lf 2617319431) (lf 138551552344104) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852390) (lf 819754091852234792) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131405532717255) (lf 1099000916973879352) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315739) (lf 7305676356389798494246) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706439) (lf 117660831105088) (lf 13892706439) (lf 13892706439)) (node (lf 103916265447573) (lf 918844280247222316) (lf 103916265447573) (lf 103916265447573)) (node (lf 138003542139091) (lf 972858892499451912) (lf 138003542139091) (lf 138003542139091)) (node (lf 3162371) (lf 990910677223440434) (lf 3162371) (lf 3162371))) (node (node (lf 12550627475) (lf 7527172381168909221904) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026805) (lf 8855365006862502707272) (lf 35738222026805) (lf 35738222026805)) (node (lf 6912794663) (lf 8707809033486695284744) (lf 6912794663) (lf 6912794663)) (node (lf 3227973) (lf 990910679370924114) (lf 3227973) (lf 3227973))) (node (node (lf 1351843) (lf 85764860084252) (lf 1351843) (lf 1351843)) (node (lf 47834058006599) (lf 945860936114782244) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974385) (lf 6272640672762163413028) (lf 1974385) (lf 1974385)) (lf 107212047908880))) (node (node (node (lf 40133852274697) (lf 119857706909740) (lf 40133852274697) (lf 40133852274697)) (node (lf 16107552912) (lf 900822184887795752) (lf 16107552912) (lf 16107552912)) (node (lf 630801) (lf 1004418178778546244) (lf 630801) (lf 630801)) (node (lf 139105067245805) (lf 8117414160427787976742) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12013707411) (lf 927853686511222860) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 7527172397661583638574) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869853) (lf 7305658325498614562824) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 8117450199120411656248) (lf 3375389) (lf 3375389))) (node (node (lf 121506572230805) (lf 1134992876326060056) (lf 121506572230805) (lf 121506572230805)) (node (lf 33538661785629) (lf 860288693024784392) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315742795) (lf 9002749779680795328532) (lf 7315742795) (lf 7315742795)) (lf 3359067)) (node (node (lf 98967120789636) (lf 1080949679992438812) (lf 98967120789636) (lf 98967120789636)) (node (lf 4899528713) (lf 945860936248999974) (lf 4899528713) (lf 4899528713)) (node (lf 16443662547) (lf 6789203550022498926628) (lf 16443662547) (lf 16443662547)) (lf 107214597963800)))) (node (node (node (node (lf 1138823) (lf 837759151358033948) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 7527172387765978988572) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634058124478226456770) (lf 1004423674591936554) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2023607) (lf 8707709969688055742500) (lf 2023607) (lf 2023607))) (node (node (lf 1400971) (lf 98966985769012) (lf 1400971) (lf 1400971)) (node (lf 33538930286643) (lf 837765192095219756) (lf 33538930286643) (lf 33538930286643)) (node (lf 6241689621) (lf 1099000918181838922) (lf 6241689621) (lf 6241689621)) (node (lf 1056887) (lf 9002839863767970807850) (lf 1056887) (lf 1056887))) (node (node (lf 810733704834072708) (lf 6862891436130552741904) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558569) (lf 837769590544482358) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827031) (lf 7305739390291907379208) (lf 1827031) (lf 1827031)) (node (lf 3375405) (lf 8117450201319434911804) (lf 3375405) (lf 3375405))) (node (node (lf 1319063) (lf 918829986595848216) (lf 1319063) (lf 1319063)) (node (lf 516151) (lf 860290892853379092) (lf 516151) (lf 516151)) (node (lf 110016824881924623630630988) (lf 7453313349478921994260) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3277173))) (node (node (node (lf 1122437) (lf 10939269160) (lf 1122437) (lf 1122437)) (node (lf 1053944578863022218) (lf 100059182366760) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793849541) (lf 1098983324385181746) (lf 121509793849541) (lf 121509793849541)) (node (lf 2105561) (lf 972892979239469092) (lf 2105561) (lf 2105561))) (node (node (lf 112160656195716) (lf 107214866481210) (lf 112160656195716) (lf 112160656195716)) (node (lf 33538661720085) (lf 102258876825644) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571222) (lf 1099000919389798492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1958111) (lf 7231952437086679138354) (lf 1958111) (lf 1958111))) (node (node (lf 10330428896601853558792) (lf 1080943082922672144) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916399648939) (lf 1080973869248479296) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925283) (lf 7748515291257270468616) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 972892981386952772) (lf 3506491) (lf 3506491))) (node (node (lf 4362346525) (lf 131948912050200) (lf 4362346525) (lf 4362346525)) (node (lf 1663171) (lf 1098983322371915796) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 8117459186528457113620) (lf 7584210991) (lf 7584210991)) (lf 102265520676922))) (node (node (node (lf 10134560903) (lf 100066497314860) (lf 10134560903) (lf 10134560903)) (node (lf 11745452175) (lf 918833285130780712) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998050958) (lf 1004418178241675324) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846119099) (lf 8707628905994274553894) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956873) (lf 131954482479168) (lf 9731956873) (lf 9731956873)) (node (lf 134702591025301) (lf 1135017065582231596) (lf 134702591025301) (lf 134702591025301)) (node (lf 120410684874907) (lf 6272631650169745866760) (lf 120410684874907) (lf 120410684874907)) (node (lf 3285391) (lf 7231970454783723536440) (lf 3285391) (lf 3285391))) (node (node (lf 14698373275) (lf 9298059812248247402512) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 8855365009061525962828) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892519) (lf 1098997065461956616) (lf 1892519) (lf 1892519)) (node (lf 3162439) (lf 1062970472834891868) (lf 3162439) (lf 3162439))) (node (node (lf 1351717) (lf 927827290380107804) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 990896932388569124) (lf 127007486189767) (lf 127007486189767)) (node (lf 1974511) (lf 7231871364596804927524) (lf 1974511) (lf 1974511)) (lf 927848735286345744))) (node (node (node (lf 79791760533807327459983364) (lf 878300895061114926) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 32439284441139) (lf 119852807749672) (lf 32439284441139) (lf 32439284441139)) (node (lf 12396716463577138528272) (lf 1004423676336767044) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 139105067049149) (lf 7748515307749944885286) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12013756563) (lf 981897979403911246) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 9297996781644673400884) (lf 101717107957927) (lf 101717107957927)) (node (lf 1024093) (lf 8707610875103090622472) (lf 1024093) (lf 1024093)) (node (lf 3359007) (lf 8707755016679445807160) (lf 3359007) (lf 3359007))) (node (node (lf 10805813397) (lf 4295295000) (lf 10805813397) (lf 10805813397)) (node (lf 95507501207548606221221916) (lf 945860934235734024) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16846266603) (lf 7748380189865518874644) (lf 16846266603) (lf 16846266603)) (lf 3375457)) (node (node (lf 56628003282983) (lf 810733699129049116) (lf 56628003282983) (lf 56628003282983)) (node (lf 110514274869385) (lf 990896932522786854) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846315731) (lf 8117369123332002562084) (lf 16846315731) (lf 16846315731)) (lf 13086752792)))) (node (node (node (node (lf 1204363) (lf 981874339434151964) (lf 1204363) (lf 1204363)) (node (lf 25841543503883) (lf 9298059818845317169180) (lf 25841543503883) (lf 25841543503883)) (node (lf 8634058124478159274122) (lf 860290894866645042) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577650871) (lf 7748515306650433257508) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624500363) (lf 1080962877555081268) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834789) (lf 98960341893164) (lf 33538661834789) (lf 33538661834789)) (node (lf 1540295949585891398) (lf 1004423677276291154) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 2105595) (lf 972880885014036522) (lf 2105595) (lf 2105595))) (node (node (lf 5838675991) (lf 79167790317584) (lf 5838675991) (lf 5838675991)) (node (lf 35737953542169) (lf 927841584031465526) (lf 35737953542169) (lf 35737953542169)) (node (lf 876645) (lf 8707691939896383438856) (lf 876645) (lf 876645)) (node (lf 3408175) (lf 8117477222917199183932) (lf 3408175) (lf 3408175))) (node (node (lf 1269911) (lf 918833285130780696) (lf 1269911) (lf 1269911)) (node (lf 1564847) (lf 891817739512496148) (lf 1564847) (lf 1564847)) (node (lf 110016824868412175078228012) (lf 8707691946493453205524) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3187075))) (node (node (node (lf 1220741) (lf 113260637044776) (lf 1220741) (lf 1220741)) (node (lf 59927477723179) (lf 112155286667304) (lf 59927477723179) (lf 59927477723179)) (node (lf 14832738507) (lf 1004410481391730744) (lf 14832738507) (lf 14832738507)) (node (lf 2056315) (lf 1062968270321975332) (lf 2056315) (lf 2056315))) (node (node (lf 5301985295) (lf 981886984287633466) (lf 5301985295) (lf 5301985295)) (node (lf 93091568025198314593222676) (lf 1080966172666970156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564376776) (lf 6124985639985762959368) (lf 14564376776) (lf 14564376776)) (node (lf 1056893) (lf 8117414167024857743410) (lf 1056893) (lf 1056893))) (node (node (lf 3959660571) (lf 7527082309176361648144) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 1135019264605519936) (lf 138001260109995) (lf 138001260109995)) (node (lf 1089999768120737954) (lf 9002893888271801679880) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3408193) (lf 990910678431400004) (lf 3408193) (lf 3408193))) (node (node (lf 532513) (lf 981894675969933336) (lf 532513) (lf 532513)) (node (lf 97926681079912863791333380) (lf 860285396368900132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175194319) (lf 8117513229723985657876) (lf 16175194319) (lf 16175194319)) (lf 878287698908119056))) (node (node (node (lf 13355835527) (lf 4496818220) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 1135006070465789992) (lf 131403384971431) (lf 131403384971431)) (node (lf 647241) (lf 1004423675799896124) (lf 647241) (lf 647241)) (node (lf 70926889492541) (lf 7231952430489609371686) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10805715081) (lf 918844288233209928) (lf 10805715081) (lf 10805715081)) (node (lf 134702322458773) (lf 1135019264605519916) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191345281055680184474) (lf 7305649318299359805448) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293449) (lf 972880885953560632) (lf 3293449) (lf 3293449))) (node (node (lf 51131384569877) (lf 9298077826646756917264) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860077) (lf 9298140911126400680014) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577781927) (lf 6567779561946705330196) (lf 16577781927) (lf 16577781927)) (lf 3195211)) (node (node (lf 88253503491431971867082756) (lf 819740897712635932) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489772093634) (lf 1099000915631702052) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990771) (lf 8707610890496253411364) (lf 1990771) (lf 1990771)) (lf 1135014318145765392))) (node (node (node (lf 110510650499205) (lf 107214061174830) (lf 110510650499205) (lf 110510650499205)) (node (lf 92487031319405306755432466) (lf 927851479636181032) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1089990970954113218) (lf 1099000917779185732) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 141304224522429) (lf 8707755006783841157158) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 29138736029715) (lf 1135020366734786638) (lf 29138736029715) (lf 29138736029715)) (node (lf 135802102669479) (lf 1135006070465888308) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369885) (lf 7231889363602151653384) (lf 8389369885) (lf 8389369885)) (node (lf 3195173) (lf 9002920936257845018680) (lf 3195173) (lf 3195173))) (node (node (lf 121508719763613) (lf 119852807553048) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021045) (lf 1062954524547579912) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040943787) (lf 6936741465019331723284) (lf 16040943787) (lf 16040943787)) (lf 3490145)) (node (node (lf 88858040197222780681601030) (lf 8855247889082935050268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119310502109321) (lf 1099000915765919782) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007157) (lf 7231952429390097743908) (lf 2007157) (lf 2007157)) (lf 113260637044760))))))
set_option maxRecDepth 524288 in
private def p25911 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1162183c39d060d0c2e1ce830a861b0e74186447f877211fa1a5c39b06950d161cd834486870e6c1a1420d83a20832104c1d10411083e0e8820e846f074c11b428b83aa0a2a147c1d5051d121e1dc848689030ee4240420783a2081a1f2c3b507c912ee28b84ba8973145c25c44b78a2e12da182c39d06090c261ce830885270754149428d83aa0a32148c1d5052108e60e9823887cf0ed41f343e3876a0f8a1efc3b507bd0f861da83e088370edc20d441d876e1072242c3b9090912ce28b84b2896b145c25a50258b7e3dc2272c51509c9138628a84e089bf145426f44e38a2a138a7b6c3b71ed903361da80cca0230ee48124fa183a6404229ec53d1f413e7628b8f9c9f9307547e44fa9873a3ea22cec1d10b39414e0238758a0a30614089504f826a1dec374c79d0dd141366ff849b1c15412e2ab820c8417158410546f98df206526bbcd771d0d3a0e27b90328e171e74385472f8f3a1cba3ccc7530f3135d66ba8e8284c71aec13181b0819b01942b083e6819303340648028a09300540f550478a5e00747f150418d8e146a7f3c46d1fcd39de36384f9020640f4378904096372c6c249848f1b612c6e6de849b1e6d269e58d89a712f20c6453249a78646269a6bcc64b0a121a3258dc9b116360c6c53844838772120a6bbce79093635e26bacd751aee126c73b4d758926123c6ba504586d213e48195043839e155c0f5800d041941060db8353027e059279cc4931e711bd63a486f4a06706fc819503f8286191480ec47b098d16f632683448793407470f8d65091a388a01ec03d079116ee2de85bb0a7d40f60dc84f90a3540ee01c8080a07309541194f5584ba175c1354f479b963d1c2488f54a06f1a843548688890717ec2414e839af63a0c2488e7c890703ec24150358d963f2c811853ea0671b1c28d8fd7074d40c61db85850a7d3e86297801d04190f2e0218fa0868f0e6c1a3404980920f2a817c0f1090940b600a801d010140ae00c8080a0531a8c2ba868ea04f016410650258a2a145c23f50238abe156c35d427d839a09f2810c3b901e2120a80fc64d068d407680e8d67091235aa80ec497092238e27e5c6cb1f95406e1dc8482934f269c18b89b08dbf1dd436f50199082200419188cca02f00e4043501583a2155c104434987360d22809c39b0c9a0d22808c585013e08da2e2c5c90b8a14fa807c1cb012208b2020c1cf00811d4e3ba87528dcb1dd437241ef8bba175c35d4041808207ba806c04903d535366a68d59091e34ea805c52b0a5a19627b9c5611ee540260838164a00f155c05b50058d820e920f6c1cf05be07b2801c3ab0862150c1df4fbf8a8200b47df50018a82198c2cf4fff8e1e1bf27fec0b70d921aea7fdc3b50a32145c1f34ff98c5218e435d4ff7812208aa391c79f0e4507b602281ec9cbf397c10b82151bad397e72f82131bfd3fd67fa85490a8a3d227face250a82389a7f9c0fb090d01de01783bf00ee1b7636e874c9fa30e4c7e84ff1805e0efa105c1d100ca09741054fef85ee3dca7f6c09908313fae0a6814908313fa628b8f790052051c0d84fe788ea118c4ac4fe58e7a1c763d6871c8de31de4323c7a70de102de32486470a7d02ce059800f016d3f8e0e8820a9fc3026420d4f7383a23dca7efc5810836105c010864f0a7d3f760a084c888af146406884569fb7026420e4fd98af216ba7ebc7450eff1e043bf4fd5808207aa7e9c397062e3f460df83a89f9f00fc7c680289f9b0e6c32a8fcb8b761aea1e3c047078d3f262fd80fb051d2c76191831b16393f1e1098fc583c63f0e03c86ff8dfe1b763d086dc9f83036c0404fbf838e3ef615c824103cd3eee077803f0302043a7dcc64d0d753ede36586889f6b1e243804fb38da21d2a7d8c03701b602c27d7c1c7057208ec0f34fad815a05b40bb81b09f571d3c3c4c79b0f1103660bd80d901593ea630f812b06111d763ae879f0e953e9e00b800f01093e96011800f07913e8e0c181109f43110c1e545d98bb2174c35d4f9f8a920af40f34f9d8c3e04ac25b4f9b8372065428d86f70f5a1dda371c7030f1e1b8a7ccc6210c561aea08cc4030111044e08c80110225022e04b80ac8113022c00680889f2b189c31b86ba8b430edc7ca459d8aae0bf4030820c8a3f168428f859c9f2f3e340874f958b0a027c20d4f9387660ff41e44f91812e095411a4f8f821e007c7c680dd01593e3607680eb0361115e2e584568d2708fc6f543c587660f12348c6910d3e1a4a7c5c06300513dbe0ea82cb1edd3e2628c84569f0f09541364f858b9e15aa3abc79f0eb91b4636887568eb30ecc1e5470f8f3e1c3a393c01f022d1b4e369875e8daf1b5c39346d38da61d620f4c1cf05a607a27c1c3b307913e063ae879f0f0d3dfe07781168e131e7c38441eb839e07aa388c7250f361c427bec1cf03dd3dee07881169ef3049409480289eef049c09180289eeb192c0a684e09ee701941064f718a2a103c22b43a787260e9a7b7c0ef0be20a3a7b6c149029a10727b5cf0d0572381a7b4c49509123c0a0f1c1c703c53ad67b38eb51ed2386414c8ec29ecf3d9c1578297055637ea7b4c29d056637c275aceb51ecf3d9c15182b91bdd3d9e705829f1d793ad66fe8eb5054e3b927b2c475129d3d8e23789549ec3017403081b09ebb010c7ae4f5f807e045a7aec43b0795) (q (ReplayFast.packedGroup 6 0x11c7c94003888a0f12000c001000608b4388827ea1e73f545dd8241047643ca87cc0db04d143de1cd839f21cd43d602281eaa1e72fec5f0907f87360e7c83f50f183020e12877c5f1051943b61a98af6a1d7060c7af50e98bde1a0430550e193ee27d41aa8a00a1bf129c8104be3894e0fe4573c55507c90ffe0788114807b0ffc01e429b95ce2f8c86f829a95cf01045dd839d21c20a6e1ce839f05362b9c1cd8af1153608745f090e7812e08c25f2c40100790a6e1ce832705362f94872d0e5062e0c6c4cd50e592e60c6452950e3873a0c9a14dd0df17c60e7414d8bbb21c30a64870429ba1be2f8c1ce829b17fa0a74870429ba1be2f8c1ce81ed170e0a6c870c32717c9437e1cd839d051a0a2c85785f100222e1c7be8bfd057a2eea4aac3950c861bda4a8c95508ea118c4a8495592aa11945a750dda0ee078a2fac5f90be919ae321866aa1b700b410b85490566436603d86ff03c93e2e0d880f51f15435e0ab865709c142ae35f90aaa1ab03040618028866704fc3218332a1a7183c09082f4a1030dd410e9080a1a313fc0b350cf88c62642141cf7700520a0c1844fcf812e074c7e750cd88e2117c51650cb88c62872378c1b9028213bc378851aa19313b427f89eca18f04ac25d40f9837a04e207ac0f901ea06c24b7c96f09f613fc4b6496f939613f44b750c58736052c0d850c382960d2284ac6c30b1e1904276866aa04f08d42e190948e37172c0688458866b011c08a4143837e08741a886450286409c19a87330e7d094604b857b0469063e2db8351043a091438b871b0e3a1d0c128818f209543067f28250a0270e0480950bf837e409a264c645099141862829060a17b1174237846912a142ee0a5901ea01305042789008a17300dc05650b3a166054414550b39f9242cc14650b78b0608da85ac6410cd542ce2fc84e0a163047c0ca50af81de0a2a856c12b097142ae28d8fc70cd142a61dc83b709bd429e207869f0d46429627181a11f111ea63d481668e2b00fc056400b80161c5280bc05b202d428e7c68114a1433ca46d4849b1e29427e01c909d9f5a020284dcfc70a3542661b48fe8a12f1ba43a083a8a12b16147c4509387b21152848ce710426385a847c5db0b6542360818162a1171dc43bc508988f613127f4c3a702ce1bcc3a2428784060a1c0144149814e3fa20a3c147029200a2843c1b106020992809c14b2025421635086a90d1d17d62fa86baa10716e4128506b86da41aa840c13f0c860cd283fc57b046541f6360907b874e19ac3c2873ea0f3087419a50618c96053483050778e0e1d5283acf77061541ce32b84e4894b183c09084a4815f00fc05750718c8e1be23d4c6f50f5113260a184c8a0df08d41a5506d8aae3f8a835c6c1074d41a60a684e2a0cf15841f25065828213cc32084c8a0c702ac1395061881e138a82fcfb50b3d41762078456a0b7103c82cc1570cae138a82bc3d508a941560818164a0971b141d35039837e1b1c1d3873f206b1c6412150278d8e0e9a378c6f102cd40760639024a00f04fc0b34795813202d23a3c7470f2940160d9810302d51bae37587449fef3eb40424ff182823f7e320901c9fa716e41294fcb8aae409a7e3c7850ef13ebe0228f7c9f5b015402b81b09f3f065437d4f918b7e11627c7c01701011ec61ea84b88f5f03ec2fd82908f5b074481a47ab807e3e3a131c39f04c51e9e01f8fac8f4b07448254077875601da3d0c02d1f8d1e7e3248fca8f3b074481c479b83a2401a3cbc39320091e4e1d58ff08f2315cc7fb478180623e7a3bac5491f5d1dce3638fd281b300dc06c4749876e3f7a206c1d31f2109e60e6827883bf071c0ef43a987260ea2128c39904a108a60e58228845b072c116422b839608aa1e9c3af08190eb61d683d285eb0e5c17a4201839208020ffc1c903fd094e1cc825288130ebc204424f8732093a0f2c1c703c907860e381e0844f072c11341e7838e079a13fc1cd04fd09ee0e6827a874b0e4c1d243a387260e8a1d0c39307410efe1d583be87a30eb41e847478e921d1a0cac78103291bce3c086f28e771e043b946eb8f021baa383c73b0e0d1b8639d86e08e531cec394400b8eea002a3b2c7750ec91e3e3c987908e431e4c390471b8f261c6a395c79d0e551db63ce876c8f0b1e9c3d247718f4e1dc2399c7a70e651c663d387188def1eb437b46d98f5a1b623b7c7ad0edd1da63d687688e631eb4398472d8f5a1cb20a2c78f02891e0e3c787968e731e3c39c47638f361d8a3b0c7a10ec114a63cf85288d9f1e7c367469d8f621a7237dc7af0d391bde3d5869c8a531e0c29446ed8f0a14a20cac6fb03291b6637b8194828b1bb40a2400b8db2002a36ac6d500151b3e367800a9f7b071c2a08fbc86670e541994335872a0cd2205c3af081541060df90408b7b0e6c2de403d876600f2814c6ab2051409e0e8902687970ecc1e5404987660122818c1d32061407e1cd901ea05f0ee48174fef8ac23fba7e8c6c71fa1403e2b9900e9fd70edc7f54fed876e3fb27f9c5fb1fe53f6e1db8fda9fc30edc7f043c787660f1a7bac5091ee907a602281e884cb0e7c132445b8a32116a118c1d3046108d60e982348467074c1194f5d876e3d7226ec51509b90f0e1d983c2883f0edc20f4419876e106220bc3b7082d115628c845488a7146422944598a32) (ReplayFast.packedGroup 6 0x7ec048800b201d0b165cd839b0336068c32d82c518f241fc3408c0718ea062411d832b02be2782162c031053e15141208b730dfa1c0c380870f0e461ce43c4815d044f43dc603415d81c20a6c1c8832b0ae208a4116827f06f20dec13c8599049a092c04785e50bce1b140ae82f11f3d051657482e105d2051431a8c2a828b00d42a5829516e61c043c487030e721bf4391870f0e0e2e0c0a2823b15e10516578832b028a08a41138527001209fa0a2c32b201e2e8c1d582c5176615c40a2822d001209e2162c39b0882132c55d8681085e2eba0a2c29b03fa0bcc178824b049a0cac0e483910ae208b4376808f0bce05142cc837906f61b140db8f9e828b0a6c0f9832b028a0b141bb44cb888215e42d842c58d820a6c0fe82f3049a0cac8078ba303920e6c1c885710cce197411686ed175e1bec04785e90e762e9c26584cd157905161cd82c481cf0cac39c837703761b041d487450e7a065437b80e7011e19040a24b83806a152c14a8b730dfa1c8c38780e1170608ec195827904fe149c5de8228977f0a541cd82c502112ef614d81f3073628e25c1d0f717052dce1cf81e503ce2dcc1344ae995d22e3c24d8c370c6230aa5c9c57122192ba614d839b073a0a7c5748af10922126c24b8b9305de3e8a5c9cbbf0a9600d41cd8b93177a09042b7842b03ce1c043c4859f153a2f5e1aa8a9e977f41fc60d8c0d21d230525deccb9189a18d46554b93972608e464a8c8b0c6a31025c9cc1b18062e0e31a8c1095e343dc5c54ae9853e0a6c1cd839d073e29461958ae914a22bc258bc26f17962c5c5c98bc717862efc5c182a317ad2e0e1cd8b93178e09bc5df8bcb162e2e0c87b8bbd06560e74578829b073e2ba4528c1f314a12e0e80b8b8317860b5c5ee803f1885405e5e180fd05d218d45e94c9d887e441a394c27f0e521bb2636ca9703e628e25e7c36d15812e4e1378bcb162e2f0c6368bcf17260b3c1688b8309362f72636c48f17af2f4c31a8bdc96330b741c44b17962e2f5c1cd8b191706125c6364b19873606041c54b1797ae2efc14d82ef07360e745e390f7177a0cac58b8b1906d62aba5ebcbbf061e2f5c5e38c9d052e0a6c177839b073a3e8e5788af306a22a6a64ec60905c52f5e64e8bcf17ae0e0c304830f05ce00fc7bdc0f102212f5e64e8bcf17270e6c5c98bd7030e0e125c9c497170600fc5c94c9d891e12245ee868517ad310e2478495179e2f5c0788fa294070e6c1ce8b1716320db45014b9383023dea137d10304de3f545e58bcf188632745ee82cb1725327613791031faa32745e54ca3884202d264ec48f179d31b688b8bd69887440c1cd839d215e2f3c5c98bca97db1c241004b9389222e0a5b5c3fb07c909be137854b0a9231f43188c7084df09bc5b54a6d8022007c0584a4b8ae2166a162c36d14d909be525826f22060b145d38bed16ef18c45d542c585360b1410880d3149600d488182b103ca1c1436f8c9d0922036c5bb42c5949609bc5c99103058a124462142c5a2060b1431d8caf092632625c9d103174e2e4c1628bed891e2eda162c39b073a17c4162828c96e743dc14d8213073e036c1358b6d0bb608f45bf4a4b84de440c6368b9b16d6124c0698275149600c414d8bed18fa0b1461e821103ca1c1436f8c9d01b62dca64ec04f026601d2525c295057a2fb2137d10305360e6c1ce8f6f202e42bc2ef8533052a0b0c1638c9d18da31f461e8c5119460ec41088c070476078437e87050e061c0436f87830f1243e45b9802d1496314411d8c7d073e09bc2e785db224631e2525c29b009e1c241cd839d01a601d4525912506322abc1aa8602a24b0a6c0e4839b073a2ac455b81fd044a14a2525c29b073e07fc18c8a4aa247198c2b88598993b0e740778f6f22063272651c39b073e08ca64ec03f194600fc24784951f463272651cca309123e8c65a4b8788822e1a87cc39f21f144860f08fb59f6a166a88fc051089a1b441e8511d812215cc22684088da71b4c204511b801a3e0a882c1e520ee0efa879c18101692eee1cd839d073e08cc5dd8230a1df14ac2d550e58a6616aa80bc39b073a3e4e077829297fb15e47f04bf7899a11fa527d0e5149d2fce0188133042e43625f7c051026601ea5f6c39b073a31f48778c2284730e6c1cf8585013e08e25f5c4270b350a6e5f0829a97d315cc20446ff8dfe078a5f3c0bf03292f861ce839f20292eee2958017041d2e1e2bc8fda853744145c3829b1f252dae1cf826885372dac5fb842f1faa2eec01a854b16d62fdc8828b8705360a54244849517e62fbc5fe82dd0bde2f9c86f90f317d6079c382875307d60efa5b5d105170e3f545dd829b052a2f8488d8be90a9600d40f387050ea62dac88d8be9202e44145c3842317da00fc0c18794a237405c8829053170d405e80b844317d1405e2108be1220a2e1c7ea8bbb05360a542a5803503ce1c143a98b6b877e0fa41f583f117d6405c5b55107899a3f6a882d10717fa12648828bf697f7016c1f2440b812215cc2054be19faa2eec1cd90f321ee2f9c5f0823d17f644663439117830e0e2a88ac1870736444e342838aa2230d8455b510f888a1d62886c4310b3d442e1fe910980863e0a883c63117e5441624d83cb17d1440e1cd839d220303ec2fd8292a1ff0ff41e150fd80861d6287dc5db04d53e4e5f98be90e23))) (q (q (ReplayFast.packedGroup 6 0xec652489cf06da28ea03ac02d00e903a61d880e88bd3151489041958bd20652143c1d5050d2fce1588bf2a1a306e486851338aa244ca402c1b91009444e2779112a28f036c85c46ed87361bb28a1c50b20a5438e16b90e2811f150c0474be787322f9a7f8c4f11fe141ae2a5914286670d841994791836e41aa0e5c1cb0f211e060e38780a28b1b1c1d14f91818e3e427bac5151ee9450e01a83bea28345048a188c306a620928a1c35506da205a8a0c8b511b20d8440c513f83aa074c89ec387071e052c1a54dd79bc2357424d8dd685b3010c21d8794822f01140c282d9022d44ee2749040a15b187c85651318aa2154c35d43d38aae0f4a4a8d13112a144e60a684e0a26f01cc18d80f8a26b018c1f04f2fa26a0fc41f78f2ea26b35041f58d38a26715d429f513188e611c422f8960a25f017c0d8495988d211cc22f8958a25b11cc238846912b9030e0e080c303611bfe192820880eb084c37f8074a25717d414851298a32031c0d85127837604d2402c4ef0a35200e40188050a7d449627c8dc29a1b3384686829f1a55448e2e1853ea13306e43639098a233025c11b51178d461aac34451138282444a88ac1b902c9444e0dc8166a21f178c13e510d857a0aa45e051079fda32325b4c3bf0f2600d45b450f988c62b42874c2b11469436616e901685b70b6c020507b8af641ea866c46313ad432e8658bc1056e3082865c2a505422f22863c25504612e7e28b8515090200447c1443988722e7a860c48d19352fbe0158beea1070e04346507b8d0616b2833c1810e2940be1f48f82807700ec0f546e58e460734294827f0ada1b9280fc45f151d405e0c0811285870b0c5c55011812e08d27fdc57b08193fce6188fbb18bd318e0c08c62983b307414c82ab1841307661d829f18392d7e27b8b5e9fd3013c86c4fb980b23e8e01b8fc08007010c0014f9f84aa09a265cc5150a3210ec7f643a5863e04d437583a481d303a42f487288deb007c00781108d3b1bd434e47a1809e1e8265ac295022532562268c1a98e31c8c13d4c69859e044a5d3c1850a2a2e9a631c2cf071d31762bd823698ab28ec626c1bf0d8e0ea47eb90409887145c25f4c418a2e14645fa80cd190530be3418c5e8be315ec2d642cb8be203bc165829083f3152c0fc43798be20de2528c43d14a1307e21f8fec9837014c2a783d0982b010c8874c0d8a2e14542409011003214b47fd4c03830e1a2a1fbc5170a32016c1fb83e0977f09240698268882f145c28a85190832105c00f8533090d2ef628a85191767027c2c2841e975f17c41484ba78d0a14425d1c01701592e7e28a85190832003c3ac4b9b88ba118c4e44b97938a11b44e64b8f8a2e145454b4b8b81de04525c1c0bf21052dde05f85b921812d8e36283a295e3145c28a8abc95d317bc8084abd81e2120254bc3b91fe5294628a851910bf15e420b485b80b60f82336c6bf0cd90d2632b81570691214e360864120f5204603290668df70dfc80f46f7a19a432c50c46ed8d963ee2372c329046d080602982008cbf15ac2df8ff88cbb155c17845e78aaa0f8a2f2c64b09b916662bd85ae8a43161420e43d384aa3f8a1bcc33705210dde1c0829085e30bdc10642c58c3e431a0fcc03503cd0656074829f04fe06540f34001800214840f086fd0e1e1c8c0fc400184f6000436b870303bd08b601f8117044b007c05a42238bde07ee266902e83f309ec13c8527001208b20aec54b006a2dca0a2c39b2231039e05585b280172c5c137800b01ce308c5cd8031054a0384638814502ba07e43188c7c83f315242f181e504fa065639186fc82bb0a6c108863b1879051658b8c7104de308c14d82ef187a05140ae863518f9057687b8c070bc6126463a8187093231d42a4829b03920e6c1cf838b0d0e31e411e85710f02214c37e852903f228ca0a2c26f18460a6c1778c3d21ee301c0708b17054a00c41a681c9073607cc0fd863518fa15242f1849903ca31d437e8701030e1c8c3c4838b04fe196c343832f044608741128c790d9e1664408819510bd039e0058b1704de0e6c0738b8f092e126c6178145186d039e0738497092a2ddc5db40e782ba039c24d82c5196a18c465342c58936061c88a8caf0c760e6c173838481cf0a6c5d7911501ce2edc162821321f22d8a162cbab091e2e9c2a580350536079416286fd0a4615342a78757173e0fe425383df07ca112c00c8481098213345d1809107a50b162a5803507560a6c0e485e3054e123c0f28ba70dfa14a42b68573193a2e8a0d9c1b71fd106560db86c51fd1057687b839b1716125c24d8c15183605160c3911281cf0a9c1528bb680172c5c137800b18a2039c87b8c0481cf2e5c24d8c6318b2039c63080350a96307c1528b730e021e2411e8571221a196c0a2863505c1051624d8c63092231542f7860a81cf2e5c0738491092e126c62a8c5d21d2318a073c2e10c660ba2047c42b0ade167a005cb1704de0514005826f18460a7c14d839b073a0e7c87b8a51180d002e5cd803118460a7c17082e9058a002c63c854504822dcc37e87050e061c0438787230dca1e241138739061e038414d8391065615c40ae827f04f208a4116865f0cba179417881f3049a092c04786fb177e06540d980e680170384018829b03920e6c1ce839f20fe301c11d832b0996216c5578a9718d2) (ReplayFast.packedGroup 6 0x49de93b849b0922354293bcd3f092634da93ac4911c754976109925ca4e710c490a4225802208923aec75d081149c670f8d650926389a92dc21324b549be08882e880eb013c03a526d8d721aac35b86b103de47c2935cd1b1c0a084c73148e7a4d2237423688e6a4d311a423888f0a4cf40cc51d5265a06629e2931c5c31fb648622eac45d169d17262ea85c90baa09aa2e4c5c90ad549862ea91daa4bf0974135525d809e3f0a92dc04f24b5097e12f920ca4b715147e152599ad204cc7024fc3805a3f0c0f252579c4a3aa492ac23b1e31494e11d8f26a4a33d047ad848f1ea148a60ea9228a49f01440278e7ea44b17ec91246858a8a0792170c2e10d0a0b9a926c5431fe9492e67d823d19b13a36746823d1bfd49262a1802f0f2648543aa8051009e1c1c0f28dd8940f281c5078ac306ba2c8a923c57f0b992cf659e846d08e22cc255cc71d1705281e503836906a62ae2503c9e506a2281a922c35306d22aea921c35d1649490635c86b7157f03d42404a0b957e27bc1a88a0aa2e7004c01080b49b7f36fc2478db2966745cc5998b36a2e711c48b9523f81ea17f291ec8cd2477118c46b52398e8e208c48384ef206548de22688e2a46b1b141d452338a961a72918c463168948be07781109667118c599522d9d320fc467e51258206449259ecb3d08d22cda915c6c50ba1412e304863c8e8f1b142e8874720952afe1b48353157d3c7e05180a91eed3c5e78b842f084a3c4a78bcf1f08463c5a90ec3b50766101282ac6ab029e48741a5494d922e25324a2c94108be24f248cc4651665140e2819054922f245c48c836112890d6e1ac835b1429245e1aa836d122d48a690e8028a44f05ec0e1522581f61212911d0bd12b2253a902c281240a0d1a4b1c45f12c5488667083ef1c55487e333837a937b11c44de521d8d721adc0799196a4370d5450343e78ab20f9a90cc0c708a93f160168fc492d706fc0dc81bd12d52c0e58384ed1605485e2ac83dea37b47348de4b41869e0d941b38a0c96772d04231846d167548562a19154a42715f420d5211812a024c0d8492b88be24aa907c05f07c548362bf8234813b02740d8520b9eb60acc71f520982da02d2903c0250a76121237dc2810df648160cf8308a40715f47f05201801a005c05a51b3a3662cec22f8b30a3ff117446651fd8256472c18651fb807e02d400f8110a3f3005c1f14f9b89de05047cd49bd88c626f28fbc6ab0d461a2c223868ca0130d9480451f590c6218429f51f3a02628e28f8c5510ad547be23991b6a3db006c1f151eb81de43aa8d8c4f723611e5e29685330b99059608181bb06da140c3cb87410e8a1ba4379816490db0ee41da82c510d947a68f489dd06a62a723d6c5a9089116ee35c86ab0d6e1ac42dd87ad03a607548f251e986ca0d3c4f051e786120c1c0938fe2a3cb479418640e9839a03a28f2c19f0695478e2ba85aca3c3052c1be91df85020d1a8eec1d103aa0c1a0b2c1650269476e2ba85aea247171c89151d993de0db457251d7802a008c05a51d58d721adc7c68110a3a70dcc4f151d1807e04428e7c4b7096604a41f151cd87720ed425951cb83aa0ee42fd853ea3931f9c3f4853ea38f05cc05a4285850a0c228e2c2bb1c81470e1548df4a09f06f4081904f20794706031830ca37f0c9431e51bd9ef212e28ddc47d0a1d46e627a84f715bd46de49a845f126146d61c0868aa33f12e48cf84b2a26f026c11a4b59a26e11a422f8b58a26f2d2c22e8b508e67047489b46f98e661be28d9c45d08d22cca8d8c3671fad46be8d7846908be2b628d7cad108ba2b3a8d6c4fb037a19b28d5c50920d1426e095830c8cdb426c33651a98242128a8d3c47508c624d28d2c6bf09ee146a8d1c1c12251468627f836d1fad467e0928484a33b0a0437d519b833e0c32803c1b906ba401a8ccc6eb224d465e07b81b0a32b031c04a8099225212bc22a51938cce198c78642018e1208028c8c12b061545b601a81e48107006404150dd87021a3a34ec0350d394346016803519fd08062a782008f5303dc8b6469da1ba41aa1c6c1410f5242d20c6c45d1511062e1c684e282d70cdc173416982d2062c0b5413b8d3a434209bc13b031a04da0b2c19102c9250e58984651285463e19b838aa31b061c1c7518b88c629d28c4c6c30de1461e030820c94d7260453c831914d5461622180b4a2c702548b15183830e11228c0c449016145fe3d7830ca2fb163c2c88b4aa2f71414344517999c20fc47104b41967a11745a0517782ae0d2a216c42d1c6a38942148e42a2eb01947f1517388be2d0217ec06105f945c62c78591151545be027915492c3258422e895c871b055c0a6838c895f018c25783e4a2db0ce4148516b801e005c0434ba3801a2e8a8b4c31f1475459e7b98404a2cb00348b0516382e202b2087c03f021d0bf617e820ca2c302540b880b4a2bf1d0439790d29487290451e83cf148545760828134a2b703bc1475145830e02ca7ebd0411fae4512087c181021e007c0564e3381ea121a216ce331c4610b470e4e33885610d47195155805e45528acc3fb00b6179a8abc46515c1455603c86dd8dba1e4a8a9c43f1fc145462318ac6958345441b3834f1581454655b835b1599453e04b80b0a29b060c116514b95be2aec1aa8ac4a293291c54485951525448653d837513a1)) (q (ReplayFast.packedGroup 6 0x32a26c5c6ad0d4a317c3468241196630be2bd87718bb616b23b5c23d047630bc659469781c6038434b45e18bc6178434bcc31171e327a336c6bf0cd91a5634a8d8f091e362a34ac49b09223b32251c4e92276422c81f41558d2e1a5423d84a3098e1dc43b5415182aa054295dcf83257300342f352b78c9e14fc20a84e2a56b17b42f79138a567055c32b834682a30544014527da4fa14fa272c64b09c94ac62df91f0a0e7055c839464f8c9e194c29f52af8b7e3e22956c0c708b14aae0238f82a55315541ef4b8b80260094088476384aa42ea3adc7630eb50b261648b8a8ebf1d843af52a780320442228c451241d40061209000a54b003c04041df807e077a951c09901614a860c18714a53f036c08c529d80b20f4a94dd1bf0221488e00c901a9d9f024c04c8f888ecf01e4370876698e30fa488441df83023b3a000c21105de077c00086fd0a4e31c285ed223217a11945a252998c0a448a94bc39d0c2e1aea290c09f0a4142de03290b6a52b158c29f4f6180260084058420f9ec2083a4b9c92100de25ca949c99d00da24f285bc56107c5186e0398071121d12e630d84b886770cec85b52918bea0a32947c5f70be61aea70fc48b1c3d38e62478e38a51b125424d8d6a859b0b34020494f9376253c0368a7c8bd71d8c3a741b58bda17ac35d4167836a0dd40b3528b8c9a0d2a944c36b074d3f4e085810d0191312605f8fd2988f312462381b08c27184c308853e8dd70c8c37552878af644623d8c61507aa1ec40d384588dd701b407c86eb1fa14a163759234a507159c05b52818d921a2293fc3d50e3549f6010841c980715a406385bf1f123e4428c81c10156029c60181eb0a3216fc93f86cb0bb60f0c93e4c038d6a15746018f6d1fb606c492f8f7498071aa436585790c42300c344527f8d961e7c35d864b1fb549f6357800b03060604347527b9d723c241538e04a4f30764123527583e60bd292fc4b100c60f92928c615097149361f49249a2123cba922c579083d49062ae86ba8dc7074413243e180be0f82084c03103ca1b8c0845239a472114a91fc5ef08fd47b629891ec90c321844318028a47b0f7c91cc3e500be3e225ebca9d17ae2ab202dc05b010948c62bb85aca2ff04ac8568f9d217645fa917c563016d2dde5bb90bea45315dc7fc4b438d861afc5a14a2f89f213a451751ab8b124932142c6190509464632591aaa2eb187c8c850bb8ac245d27c5c38121751ca61da8f8a839b0734394465f8a32197a843c39f210d47f62e585bf04d5475e1918ac4a3ab39e41088e209dd3109c77451bf802200640434795887e1e527adcf5b1e82126c6e251bb95b2118c56e5167958a49144f35133950211b453e511fa3fa3e72882c47108d2117c5ab50f987aa42b283bc54b006a4412717ce2f148d359e54292751add2a16247849b1acd06360c6846d1509080606d82009d9f026422080b496432c8418d89b69d0f397468982131bf939a687c8ad494cf25ec539831914cd39867348e091cc23392734ce691cc2084467b4e699a3e084c7334e61842e08546ef418d831a2a3a717c46314812a162318a849c5329fc2318a809bb326f44e04d99a4622d225f4c09117d1359669c8d519aae126c6674d3b94162b2a663c495091235423ccc4991de51ade10b82131cd1080610086b90d561adc35881ee8bfb013c0288dd88bbf364c6d0848f1b3117360fc907720d51546175922f05c50f9e17582f705d1080630483e704021aac35183cb0d110f9e35182010d56177c304838306fe08042a885cd24da1a8c7ea83e9052a1aac35886890c7a0b04167921d080a0f9c05180a90a0a09ac35186ab0d12034c06280dd24f617f4012853b090a494458d8ccd1aea496c72045fd8d721aac35b86b1005248fc2e243e7a2e648048eb840504d61aac35885cb0b8a0f9c8dd85fc8bbf182434545cda4da459c30486a30d6246fa2a8d26d07fa18242ef8799087e141493680a9015608042108fd507d2196c14a8f5507f218ec25e826b01a6031406e91d5248233342a89271198e151c2e687930a4a17843a58e29223e38ba663ce0b1c8e378410a92488f33080435586a30c121a222efc6090bbd1e0e21184311a911d462118e808c07156c7f145df8d561a8c100868b0d120d3413584e70b9640cc59d45518aa2152c93c45519fea49e226ec55b04ba3f8a100cfd524da0fa432d82950d461ac48ed8421015611142238201243a1014304863d23ee0c9416082cf069a3dcc4b5858901a6137489985df0c0615442e68e410a96497474345518aa21d1e6b28e270932388a2a8cf430a92497473c44dd8b6a13742a88603998e180c720849519c5180e835854b0ea21e0c6ab8603092a178c76745518aa2388472085cd0bc637d22e6c5470c061e643c94551842635da26ec8490e8e20da100d1db088e110422280a9014602ac21085750b123f5493683e9052a034c35585b524be037406a855107f2182431d921923ee47542e6834d05ce09248e584dd1a7648a40258ccd079208042a5915524ba085c7328d71091a3982100c02d1cbe3f0c03c85490db63ccc1008e7c9a7725ac91c923c998f34ec66384991a7d3c0e93e849b09223c0a93ecef309263baa93dc6b90d6e005c00c8063240206c42828158a4f349746ba52779cce08f47244ccda4ee331c666848f19a9) (ReplayFast.packedGroup 6 0x28da0fec29b035206b40cd81a305de311c16790ea811f045c5e9803509362eac24a8ca7091e3264078910318562a542f185ff0a8616241d5829b03921abc1cd86a7073e0d3433182411f7a1a2c37e87010e461e240478c8b047230442b8832b04f614a40fe8aec822f123c64c91031856126c5d580f1092a329c2ff8589053606a435781ad0d4e066c0d181170d16316487b90eb03063044169832b188e0bbc5014a95854e0a8c5e9811718b129867ea8bd293e7123c24a8c99099a329a4c8c5f505251ff612d8fe28f170ce41494787838206222cfc56f084e167a3b5c39f04d51d965cd8b968ddf1b040a084f303651b8e5c2910d17bd0276296860a813708c404d809c84f7178c195827a8d9f133c23f45df9e06177a34ed2250589178646488c7005115363fe87fb005104de09b81bb212d132e8fe92ac87ef14dc2d843af875e2b7c1aa8aba875f0dac1a88b2e8723473425b81b101e243521bcc44d0bc1089e0e986e283c342b485d917483bf0e74091919702c3185c18440e582c203941fb8fd5073609bc00590f71846301c19583ae82c30fdc7ea8bcb0d5e068c1ce839f06f23144005818121ee132c603823d043a31e44f981df028a31d427184ef15d5039614a83f71faa2f2c14d8391073a0e7c1378c23044e2a54558800b21ee03f4603832b065e092c62882cf05ba060461e8c7d13be08442a485e3036e07840b086fd0dde1c8c36c80e504f9089e1378c231faa0a6c1778c3d044e3144167800a844f0fdc195822687ef3f5400583f705360e6c1cf8c6d09970a6c1cd837918a209bc0c08c23070a0bbc1678c3c87ef3f54005839d07362abc1bc8c511faa2f2c14d83f7059e30f41088a6087ef0e741cd8aaf06f20ebe8788c5086f33f545e58241047631e483f8c0683bf077c00540ff9b8a3d042488f50807b15c42cf403180622f6407f8c77007a010207fc031201a2f6201ec03117b200f465b82df15d22ec42488c9e806303fc1bc8c770a320ebc642803116fa100406d8950875f145c28c83f5255100c61bc8c771972323c22683ef01fe146401883f7169d00c61bc8c7707de0ebc07f803108ea1e845fc85570ad60fde1fe8ca8875f0de463b8545182a32ca07fc3af0a8a03fa1d7c5cf06f231dc65c8c8f00620ebc1fb8b7d005a078c38087890bb632cc2b78bea87ef0de463b83af099632e4647851907ee1004642844d14fd132e1bc8c7118ed0ebe1bc8c77008640bc2ed837918ee173c65c8c8f008600c465984270ade166c3c3878b0da21d941d78b7d07ee100406d8c85010a113402c8c1b17f10ebe1bc8c771972323c01885170a32084c5fc80cd190a113423b806d13210de61d7837916fa2da42a580310f261a743aa82170e0e312c0fc82950c6632dc15e82b9054e3fcc5d843af8a2a146421084231fda323a1bcc54d0a32152c01a80310a2a0de46478bbd1fda2e1c60b842119660efc3a5874f0da21e2452584630a3245646428c1b1f722fe21bcc54d0a32456486c8c84838f005c95240ff8bb632ca01ec49b091e3b345d840318062431c5be80ff038e32cc1d7824118be132c647803d18ee10ac28b851908920de40ec8213042e2fe462580cd05a232142268b08875f012c02783d317f10de601e8c770996323c0e38cb308563eec83b8295218e2df41208c5f01fe00c490a80d3021e29b45d882a506f230c20e3c0ff04a209242658c8f218e2df47dd803d18ee152c01a803104aa2fe4109804f084640fc3c9874b0eaa1c2437081ff00f60c541d740ff8996323c8638b7d1f7600f463b854b006a0eac0e385170a32305c11e823b012215cc6598c5f084617843c9844d0e961d5464286e1019a2fe46c5804f207e455403d86cf052a034c07f810f1761132e0188bbd182e08f43b584cb1965431e28c90c722b23212863cfbb007a31dc28a90c719662e1c64790d988461134835874b0da21d5c60d8bf90aae01647f18be904aa305a863c037007a162411e8c17177a025c06d91809f7700f42a68c7696d30fa428b851907da4aa4642454d8a320fac1f88c8522b22df201ecc71008600f464283f51f0500f60188c151966090462f803d0a8a153486c8bb08ebb0b74089454d96fa01445f983af989618d4654403d807a32a2018ccb70062305c11e823b1966317c1d78295057a0a9c5d88fbb18610ebe60b8515170e323c2b98091196e145c28c83af17f20334642844d0a9a00dc06d8059010a0fa42f0840118ed1786211875d20d5153628a8b87191e11342a481d716fa0fbc60a8c7708461d745b443af982e14545c38c8f0ae60ebc65b85e10a92071c6c5903f18ee000c2008b7d005a079437e85290a9a451a81fc5170a32108c83b83e907d60fc4642885b16f9362e1098b7d0dcb176c34bc0db04e500c665b8d8b057a1a5c5de8c8f075e17842a48097207e4af461880310e461b9413f854d228e0ca48638bf880630af401885490dfa079496092bf081a2fe2960c549057a00c437e81e5257a06ac359852b257e2fe412a8209061218ec65452bf84262f945be52bd971e124c64f51478a2e14642a78c8507ea0f7a81fccb71b16126c63b4ecd95e2327a6c5ccb70a92362c5d88ecd0af6176c2d784210af6025c0c0840d088a451c38a8bf918ee2df4069804f04260fc48aa4ecd9b162ec45de8097007e060405a84490e22)))) (q (q (ReplayFast.packedGroup 6 0xd0c10d824e8f930ed41db8879017602fc3e4921911592e6e30b830a972f1afc28d46dd805e1b725c9c6a90d192df61aa903296e708f47ab4b6988f646a25a0c6bf06d641047e390b491d3119423a88e3169e23a24c0c3b5076e260258dc7bd118a2002576c4ff206523d6400811f11e922261da83b910f20b1444449f386da1bba4c0c0c708b5236e323873f217d235e0d286ba91a7130c06d902c919f152c8b648cd8c2e0c1a464c14b068522e615c82b71b8d0dee1bd8eec916f27cc4c048a99d720a9c7844899918a227243fc02d0a8a3ed40f1481b90860f3c420453d8ade10ac2cd44c387660ed4797921d098622ac29e8fd5243a14bc2b585db103620ec013801d004614d400a87f900da1f4c1338861110208d40f98e531bb608f474244c38986206e1db8d47076a350490e852f1035130e2619049064a487443f883b076a0edc77d8ef524d6411c575923690ff20ec29783b5076e085c7188e2b103715ac5a79236898748741d988991036130c43f8e20898748744548899098648743fc83211075130e1dc881b1c6e123c40d83b91c6e0edc7188899116e05541a78c4d098622e245bc81b077238dc44c815509220afc3958741217d22a690e889910ff20ec0ec8862903700547be47f78a96078a36ec6dd00f51f3e354869f0c791efe364904a8bcb130c20545e196363d0c6e384911ea5140e27384ff09da1efa0aac7cf035a21fc1cc8027003a008c00a88c5119a47fc05f85e111ae140c055881b0372055446788a916821fda0aac503116e1ddc0aa45038a06236c00e8015004e008c3e788c523fe17842f288d309de23220aac7f7023e007400a802700461f3c46291ff0bc2235c28188db0bca234c0aa851a916f007400a802700461f3c46291ff0bc2235c0d6887f119a02fc1cc88b70db1235e28188db0bca234c3e78141119302ac40d45e58a0a1792462c3b5076e486245bc11f0fed13961db83b909c91f3e3e7847508ca235c5a788cc8a07232446288d70a06206c5a788cd08ca22da464c8c9118a235c5a791fe918b23141da83b708c62bb2462c4750f9d22de05587ce91530ed41dc82c5115204743fb450389fe06e435f83b70772231483988b7027e0d8428d87790c8e140a462c4ff02b6196c01383b3002a0ed4469851116d2233c30a91cd0fee044425e81031b6e36cc1f588c496d313fc0dc86bf1fe2422c28d4b4f876a0edc5304aeda43223320d6caeb119a2bb4133923a835306b40d448e585fe083245cc3b7077222e483988e4968341c4846466b8b1e19aa597c52f0ad51f6627c84e90f7f1efc54587d88bcb0edc1dc85e48a07140c3fb4b19897a18548e64af785020b8a576caeb119a11943e74aeb8b960ed41db80d108b52aee1da83b70b7e116a557cf4f1e7e123c7ac4a958d263cac750823d1c291a4e54a86931c852a5611d82411d652a2e0a690a894c71aac22d4a618b7e114a501c28102c127ee08f86e90eda449c24684a082d705ac17549f386da05124c0c145168243b2498c931057206a2498c9311ade0a8c6af493185420aec6fd44d58d7613540e445eb8bd611da486c9d523422a2a3bac46314fd1dae2ae861517f51ce618f831514c51c4e2ba85770d751c0e30f911e8bdf18042f7466d9b8e35a41538d8c8ccf0acc1558f288bdf13dc3364529930244944ec44d3a2ae24da25bc431084e38721d5c6050a7d0dce1b98b28824b049425b438d88822ff21bdc4311e0d030606380c108350b7e06392ae85a70b4c16f891f00e6243216fc07100de25c2169ca3d126201b44c642cb8c3e426a13dc4cd244909e61ea92ac84a3134c0ac4223813e161411a41c9a51e12120d6c2a705720af46c441a983520a9415b8ec2835336b414f8d8e833713cc1c64001800203940218f830ad21daa0cac46313f505168708b4106b6281208bcaf715fe0d44556408f84822ab2004c44320a500067ea83bb028a000400582dd022d00060e48bd3011e30ac62c829f001232ac0a280350a960eec14d81a9035a066c0d1839f00160944608832b047606540008c99188e17bc16b860a83932f4c0478c2b18b20a7c0a280350a96002465583bb053606a40d6819b03460e7c32d800b04a22dcc6088703065608ec39c819500020dec64c8c4702b603c416b8f5e828b32bc5e980091956072462c8145092a329a0e4c00919560e7c1288c11011e30ac01a823b0eea0cac37e870f201e322c4f98b86822f0e6c878408fa2063264047848f195d023e8818c9907360b2c08b400987360024657808f1856440c1658c99022f12445d5408f801232bc87b8c11022e1c4c36b808f17a607240fec2950081072616d8c5906560a6c0d481ad0336068c02082df05aa2eac62380e105de09e2047c1170e1e1bf487b8c110a8600d411e808f03cd045e53090f71822150c1dd81d7006a08f4005808f03ce1c0c39c811702b606040c18c59194e0cac90f4117a1ee304411e8543006a023c0f387010f120eec0eb800b001232bc5c9823d0cb6045c62c832b0cce06548078ca71932088c645411787362c62047c3bb03ae002c0048caf035206b40cd81a30532438c6234009801243dc6084009811e316408b8bd3006a126c5d58495194e123c64c80f1220630ac54a85e30a860eac14d81c90ae208f40f386fd0e1e1c8c29481fd221e002411581f7073a) (q (ReplayFast.packedGroup 6 0x2d8c3a0872b0c5a118c433889b03b20afa316c3b50772118c40e889b02021ffa311c871113e42fc39f871924f116de34780ab070916c61da83b9015613942db85b10c1f232c23188d48b6f13e4274881e8b6316c441089050282426443845b1876a0ee485f874508c61bcc40e911311ed14e640786ef10dd13961a684e50a6a217440c835d116914d629a880f06a6216229ac35106d2205a297c85d11b20d7c45a44e583aa074c1a1834503421aac11344c38a6215aa1e7c1a704c90ee606885cb044d0ed61358015079e220c1da885110fa14ec29b853122e63d840df845d110a0b7c601927d1122008c2ca84fb077221ea1e7c3b510fa236c2518813076a0f3c42844a3815609a21e7d1131116008c43d84f9200d0ed6428887d06a20dac1b1887b11220ed443a43b98c8641f21dbc6bd0cd5008e0ab8022876b07540e9837f0b790ece00a922f03dd0e5e081810513f10d1e2e5921285eb152c1f8925c858b0d1c1a18583202106b612a826a832726842c789a282ab188c31686ba8243060c057c099015d02e623a846d1265021e00a86510caa4a52013c36115fd008e0ea81d30cae0d2a00ec4bb097d00560aa808711a6009c58c8023002a02e41d983b91fa200742318741118a1ba447a86311e06449a07cc1bb250a449a043c63b11a50216700844d1c05009e2978f850029008e00a802308c62c6a011c4750029007600a80b9189a11d42db401581f215a407c8085004e008c16281550242007400a8087032504861da88ab0fa63e4413388e3110202fc2dc81f304a61c7439e877281f32cbc16288b1004e008c05c8b191206201c307812101f21b9c374872d0e820bd40f9888f0ee606b2042c0850ad20e5c0428b19004e008c05c8903100e183c09086eb01f206b4373888f0e5a49d21cbc085058a15a4458408591d2008c00a801d01a602140c9c4c301720ecc1da863b0a71009e01182c5109620c401387c3076e20ec2308192804f0e5c05c83b51f22099c420882b017e009c58c88430fca047c30780f9037a1b9c37487690db21dec5b4813d234a211c272884e804f0ed47c88841003a005404384c30c7616c2011c0690172008c1db83cf0ad2009c47984f5189a0552013c4c30172009c1d98015077218c431d85df015604421e7c569100e01b43ed43b78ad2212a011c2c5076e0f3c597802307de1bea011c01d0a5e083413380b9004e008c29a8015107622ac44081f32092218411a8dd30bb649da1e7c06909450ede1e787e50f7a1fe2162c3b7002a00741628087094718ec26143cf879e1f4c036883a879f01cc03787c2858b15a41db8155064a0ed41dc82c5100e240c450811f017204148cc8fd0876f0ed41dc82c5017205541db88071206047c3638c4d209e139c27488231516241a1dbc7ad079e2e6c8238aeb205a0ed41dc82c50ad2128c1db87c500e61ef603887bc8f8b02e41d983b50a7334541f58d16876f0edc3fc43cfa05a0ed41dc82c5017214e429a852f034e2aec2b484a3076e200c3de88010ff201c41e743b7876e01cc03687d2876f02e41d983b5076e345468b8d1907d648da251d02d01720ed43f287c31076206c25147ad8f5a0ed47c880b9003a00543f4886d105221a42b4808710c601cc1e747ad8ad20ed41dc82c502aa005400e808720923e4405c80230a6a0ecc1db82670bb608d4823825f0f5a20ec7308e5f0862237c22484e718991eb61d986fb07da397c40d46fb81720ecc1da83f11dcd16de27387d88b6302e41da83b71a2e113468c44a380de345a1e7c3cf1a2d097e9258d1e817715a404340b984be02e429c85350a5e128c05d85b1239102ee0aa80bb07660edc819845f08d2139c5a787ad11dd16c60aa80b906d20d8c1a885b1062e1f922d8c4a301721fcc32687e30fd647843f744a38172128c40481550a070dac74144a3817214e429a852f2391116e1f4856a872702ac286425f81760fa45974193969e210205dc0bb01721fe42b48192849f1a042d8419381721ef423a8806817702e43fc88c50ad202e44008463100d02e605c819309860ed41dc80bb058a12fa05dc24f02a902e605c8569118a097c0d683230176406212fc56904d5064e06d80b9a05a130c0c984bd01720ee40aa8323106a210c73b84a3101a211c5458f7509ce2df4427424f86320c8c418419384d22bac0d6832320321f0c230883a817b1aac34640b982aa0c64191883102aa0c7c191882f0172055419181bb061e0a04501811b0c2e1bec1dc8393076e41cc423884f0d8219047cd84ed101a0df4824882905c60dac2ff90aa8173055418f8323063202e45758193017a21020c9c15506320c8c18f80b915d640643e182670177118c42540b9876e0c3c1da87c90c2e02e40c986fb10ee1f1c05f9219113902e605c80230a6a0ed41db80bb017a21dc4438a030502097a0c9c7c9061e093c0c9882b01722aec05f884084bf067c22d86ab20dd093e011889311461f7c05f8a03050224040cf825f1199064e3e4830f0046093c0c988a1111e280c14080bf033e233447e825f93021aac12f834a849f185c05c83b5076e1f143e38503206602fc1a687d714c648120c9c7c903260ee41db9073061e093c446888909da41043bb876f1fbd093e05f88990b6e0ee41db907314060a040cf88cd03e2231447c84ed208240cc3bb834d0e3a) (ReplayFast.packedGroup 6 0x300c09c885d16ee219a09cc08118060e0c09c81d9180602041a682270276232c5c190350e3d04ee040834d207104e6040834d044e225c5bb889a8103089c00d80130372020439682f3043a04e40b3860f0c5904e60ee8139049a1f0209cc1dd107a11743e0872d027604e4601883e83bb11bc129883c81031cb40ea81d3027216f442c81dd0f9606e400d8013106602043f8806d0c45077609d80ab03aa074c09c85bd03ba230445d81b90a6e21642d785910dcd07760ea81d3027216f4198813a837304ec0ea81d3027216f418382f3015606e41a881dd0663300c19741b9860e04ec05581390372231c601845d11950cbe45e845d11750bce179825310c90bce09d8139060e11b422e88711806219a129c307049b02ac09d4247818e3e220eec8c108da22ea0dcc8d508da231a09fd0bf1fca094a09dc1dd027607540e981390b7a14d442e413b83ba203c0dc81d503a604e42de8859027e04ec0e88307048e3964198880f044e217485f87450e7a1cec38e8c4910ce031c39682df080e092c437902522e5092e2778fdc848f217441390bf04961d120eec13b0042004c0ee8247047a02b40ea81d3027216f439685db0dcd091e0ee81d503a604e42de8227043a205c8b98247217e22d2123c1d503a604e42de87450e7e1bcc38c9113048e22fc2c4864b0a0a1a3c36590a71182118c45e41dd83aa074c09c85bd044e087440b8369116906ce0e781d103a639541098dea827704ec0ea81d3027216f4113824903a22174413826904d614d472590bf0c1e07cc39e8cfd10ae1c741658b8303ba3e44433413b83aa074c09c85bd027622d429a82f303a6075409c85bd02ce20ca09dc13b06ba0bcc113824904d6059c41b90bf02861cf4422871d170620fc80e917282cf074c29c413b85e6089c39581d503a604e42de8227039e074429888190a6a42fc0a18c051c96379439e881f0e3a192c4058b830422183c40e8e8b19fa3e441fd865e82730cbc27b813b065e04e4113824902ce06cc1268595094622ea126c167066607540e7802103a2004c12683f71c2e3b047388f2b03063d847d88dab01a634bc15282f50eb23c62126c13b036622d40b38333065e14dc12687711e55093628388bf037e214a0d9c167066604e4113853703a608740d987711d4506ce113824904d204e41998227043a0cbc2ca80db01560ed4307883c82cf04ec199832f0272089c010801302ce205c10e80ad01b60ed4307880a82cf04ec199832f0272089c0e98343116a087409f90811d421cdc39a87310de61c843d18167076e1f3446a824d03650d0e1999032849b004c3ca82de83672e0c465413b86660cbc0ea81d300460d0c36c814b027606cc45786ef102906ce0ea81d30686052c011832f036613fc12641b383aa074c1a1814b0272089c09d832f0d8204f41a2863f0666073c0e881b30732202c0f986fa873341f40dd87e085e7008400980ac849b13b440f413b83a61b6445383330272073c0e8813b0cd6089c0f98836827707540e98343029645cc40c832f0046234427986d9114e04f41a2863f0666089c1cc81d1088e3afc7508e6f05e6093435f813a86670cbc09c81d503a60dac1ba852f11922062197c13903aa074c46c832f06a20da446188c910490cbe19787dd0272089c0e9884d066607cc45986d91186087429cc60f01b633f2199c139039e14dc0e881d31baa392c11e87711ce10cbe5df8226860f089c124826882730ccc29c8227049214ec0ea853703a214c442e8873104e203c42c86c106aa06fc85f87410e8a1cf4374871d0e5a09a409c8c4910ce3e4418382cb07aa215c8fa873323910c1e00d81d10a620f940ee80ab19d60fdc43283f50c8619a20eec01b0a622daa09cc0d30e3a089c0ea801b03a214c40e981f310ae0b2c09c860f170633f44338b6b1f2104e60ea81d1044e07cc42b81cf049a2554306830d060e046c187824b064a1f9c1978855027237c40ee80730f4119a60e781d121210cce29c815b22820ccc4394643886239aa199c1d5039e217442c86c10f22190c09f84ff0e8a1cf439f86f30e621e1488a83330cd203f415485ff05d22152125c227073207540e881f30496215c165886b21621f9a396c2270e570924135453990e607540e983430296203c29c836d10b914e60ea81d30686052c011853910b91bee725823d1ba91b9e11381cf03a2074c7388e171d46036c10e8d2f042620ca36cc1d503a2074c1a283430d52466a335ce4b1baa08f4738462d8102188e0e781d319fa336c11e85db1a5d183e0e781d103a6392c1098de4876b089c0e9835f043a33f215fc2151bb5089e1da82270c1e0afc23287c08c1f0ee4133883f08c621222d8c0d304e50afe1dc883e844f0ed4113826707720afc3ea845f0ad21f4215fc3b5044e0ee415f44e5a5160e1215fc47308ca15a44704227844e0ed41dc82bf11da118c47842bf876a0ee4236845d11f5089e13983b50a6e16c411385ad09ca0afc46a8e8312110afe1da83b9057e183c23188668c1f0ed41dc858f08c623fa15fc60f057e139605584e48c1f008c2dbc0ab07150afe0e781d11c2e39c410980db1a5d089e2d88023076a031411386ab0d460ee410085050b6e162405583850d1a17fc30783b509ca031411386b103aa074431182bf061e0c7418b830711290afe1da84e50772))) (q (q (ReplayFast.packedGroup 6 0x7c08a442583021092371c49518dd1b5605f85b9027d10962128049015613a428a85190daa11945af46d589ee2592212c1a509ce01240ce81890d5a1a9434784450d1a109437d84e70d5a1a94318868c884b2bc43188c9a8093012436a4395872a02fc37c90788093012437787208093145421287250dce1cac02480410e1a145c28a8af1171e48fc371404989ce1ab43528049182a1a24574905317a212345c2472b89d22b6c0ec8a868e4b13a45864721884a1454373470d97a212245e646fb891231ca377c4e70d5a1a941c186090d191bb62748b5a8dcf13dc2748b5c8db3329415e8bd08daf1b5c5dc8b85054e2e4236bd10d18720a945ef46d5884a145427c84e914491b3e29985ae884b1b3c21286d5085e31aa36acc150866109464946cf8a2a14647f646bf8d621a8c2e385c30cd7193c31e4669a436283a2d2c5a50345197e01b909c8c9f181c0d146458e0642ec856464382f6022a316c43f2289188e15e8d868c27192c8bd460f8c2a18f2306c023107900f601e8f810815178e01188268b8b018c89745bd8ace068a2ddce19055237c22cbc0cf0051164e27c8c4c8ab30c7c7eb454da176115c85b4541808610ec1fa83c48a7f35541f88f408a73021c28281588a6f02549044535a1ae454c8394531808e0ffa297c55703a218ac7cc81b50b06068a1d5c5592481005600a83aa8a0f005495b4505802a193a0a8c01502a1052600a8148828f00540a344f3802a4a0a251c015245d121e00a8612887b00547e943f7802a41d21adc01525310a1e00a92948507005478f427f802a448a110c01521a9087e00a828283ef00547e741f5802a17120e7c015050d073600a879a838b00547fe40b7802a02da0dcc0151eed06ce00a8f788053005401441a3802a14fa09cc43d10bd004e01280130229008e113824904d206cc010853b0a6e14c4011831b239102ee20782468047008409c81a3004621640d9829b01020d34113824904d6217405d81b9101e1b2c10081b707421d043a2873d0e5e1cec38e90d3189221ac433851705be071432586150d750716203886f0c8a092a011c08106fa0dfc011880f10e621bc4f9885c834706cc0108081069a089c1248855062609ac134885d01760e144078023036e21bc1d081a30e8906ce01081d503a2215c0d983f7119906ce01081b310ad06e604080bb071506ce0ea81d1064a23320d1c6f3037104e611381f30042215c09c83f706b504e601081d103aa089c0f98857119a008411381f3064a215a074c54300ed0086183802107ee089c124808103aa074c13580bb0bb60e141c7802303664a2c0d1813d027222bc40a802b89de4262010c1cf03a603a424380210c7637a2010c227043a09fc0fa81f303ee121c124826b04d202ec0748021064a0204452837f116500860108013016a089c124826901b6087c04082d1059e128c14a865b0716008c27981cd03aa073c0e28df91c8e35b4070910f0dae339401586d4839b089c10e822101020b3c14a81cf0b2614140e6863b1ad1141604082d1039e18ec72041cd83aa073c33081cd1bee110c24d8df2839b03842f181cc89e71ecc3dc89f30f7509fe040848705a20b3c1878227049209a413580bb0b9e03a4251829503aa073c01081d103a6004c10c8dcf1ba2377c6ae8de10e1a088410e80e10bc615043bf827f016a1c9421087890b2e12644b58b96890f03a425181cf03a2121c6e9835b034604e419187ec890f089c124826904d602ec251808103e6121c1bf80230366068c40a88b313e622ba0d9c227049207540e8853103a606ca243c22703e603a425181d503a2233411381cf03a6068c45287ed043a0c8c6f140e9844e092413481db09460a5411382490102075401081d103a6004c06d84f3059e0b4413580bb016a14142438d0f1ab633dc6848cd301d2178c0fb81f30442087407082cb0f6a0732243c1d3047a3304685849b093233fc2218d0681d3089c29d81d5004a07440e98d0f1ab633dc6848cd30bc607dc110821d01c2073407487b71a9e008c243450583a2084c282823d0c763a12282c1d103a618ec72944f3839e07440e98e61047a13cc109821724ed13ce0e881d319f6084467444a3844e092487d43f7844e0924134822704920fdc05d826a87ef00541138249010209ac29d81d503a20c9c1c2838f0c2e16ec18681ab0dd90d6e0ea81d1119906ce18291e7033e1aa41a54139844e073c0e881d303e60c5c09c41a3844e073c0e881d3114e1fd40f9831b0271059e3b08476827349dc6e940bb8272004c00d80ba8277068c46b41398ad204ec09c808103aa073c010853702ce18ec31880ab03020b9c1c3835b00461aac20e824703650ede1a68930876b256485e4399897a1ec21add13f01010d3e01a87f6868b0c9450143438bee1b3a199c0f70f150cc63638b42865f025c19d40c9802a092411380c885e71afc8d64253a4c64ab2126c3e923dd07761a7835a837306dc804416781560204012801b039e00840e9801307ee0f140c3816708d245e42a680731aaa08f4682416787ee237447584fb02cd06ce040834d23663a0c5ac4167839e38f46a98b73036504ee42e813901020d3485f87450efe06fc8d288728273089c09c8307180604ec10e886708ba02ac432413b860e07547c58c0301560cba09cc227049209a4040834d044e) (ReplayFast.packedGroup 6 0x7f40d5810920d63f545e8429f81c214640039159190206ac07e86d10e46325413e8bf104eb0bb47e541fd821210c421182a103d307945748c8882731d5c3688519000e45640d580490062145c28a8275152e1a9464081390d5a07f464a81e9253a2fc214bc49b021107f628b85150d5a2fa41f9844d0e410016204800507a107a60f48c0e83cb012401885150a3232ec09c8c96835f32c45748c9a8357042400385170a320fa41f5885b190618c424d8c8682130a5c084419d9f1e02c2084c007253e31ca071c52d0ad5001e0038b7b0c62310c0038b8107fa2dd40718af109362d92071c29f000f038c1f48c43000d038e0ce81ab042e038c00385170a3212fc2b4818c81c701240188447033a06ac10b80fd084241dc084802d01c631fc2a481e50e021e2438286df000e01240188c7b054231ac2b786e32002319c629805117de061c7e18b9d0dea034c9504109884a001e0ce81ab042e03f40248031000e10840d79077079631ca003c19d061e038c0d5821701fa012401885150a1a143c65881af02b615240fe84f1175a436c003810883fb01240188af12286326c2478c7281c706740d5821701fa0124018851501c60a5c31881af18e641dc21081830a1d038e024803103fa0f2c07141fd8a2e0fa425f81ae81c701240188ae9033a06ac10b80fd0a2a10e42a5907708421434287868102b60a840fe813301c6042221cc63118e506ae7ea8bd51faa012401881ab07962f34318849b17bd06ae7ea8b85035618c4388875c882f3f5c54f42a1809200c428a8519183d06760ce863b033a0a8420b829718e5105e0d78b7b1faa2f5407e83bb080a0f3462082130c6a41da150cfd517aa2dec02480310a32105c382843912a20a8407e88cf03f2084c5fa85db195a08f47cf8c128873105c3828fd517aa2dec0d786fb190600b402480310a2a146406981a518e6152c3198cb10c6a0efc3a687610872111c055843f195a32347df844d169a28648c484768873145428c8fed08722d1231ac5150a3210842119106882f3f545ea81af009200c43a9863319620694639906b091e10842118c9b082e3232150c1a518e506be1f486fb0e4a320a0d5cbd115e22e120d2c443078506760ce81ab035e06941508c43188d0a8615081af035606740d28635187e0ff4623463589223114574849b189d0a860d781ab033a06941508c46866b005c95042a3805a084c7f442a1972a2bc462286310e22313c2478c3e853f2e045bc848f16e90a5e02483cb0061038e07080e30d5a10ac65041fd973a2e942158bb483d32e3c60040fd83d207f4166829f01fa0a540248031185a0a5c8f58bac852f0a5c65882bd17a907f60fe82978c6607a20fec1fd01fa0a540248031052e2f7c61c8c65056e47ac5dc429f8c7607a214bc1e9052e18ec62d429d805a013c109807a852f0a5c0fe82b90e6e0ae415d8b8501fa2f04077829506690a5e0fe829717a2329415c8c56852f11e45748af10db108de5c78c3883d30a5c14a81e9189e08dc61d82b905762f147d78b94846f0a5c0f48c4f03fa2f1415e8635172907b600f823683d30a5c0d281af0356067435940fd852e03f415182a1053e07a431981ed172907a60f48bb881fb09d414a829d01fa010486540fd853a0aa414b81af035606740d280fd189e1ace3188c4681fb0a7416680fd04ea1aca14ec275052e0a7431a8b95059a1ace31986d683d3313c0f48bde8c6b0124018818519690a7614b8c3b17320a7437c81e917910a7614b8c3b0c6a316a14bc1fd053a0a5c318872a852f0a741878295009200c40d586b3052e47ac184429d8ed20a740778295009243ac018429d853a1cbc61c47698ed22f7c15a8b848ed30ac41598bb88ebb2f7c39bc48f17991cd62238687211d0a5e187804900623dbc5d38c1d17820a5c5e4473389fe13b44fe47319faa2e12397c2b317810a7614e829917bd1cb63968321063a26c2396c979063e29c2278c1af035606740d284f08e572f541588bac8e4b0fbc5bd4721952e320237cc6f918ca0a7c61c470d8aae15aa37dc5170a324aa237cc2a705723082377caa909da2ab236cc5150a2e1b5c54b86d917511b8e28b851907f24aa2356c5170a2a309c54b8c888d4b145c28a8c35152e3282334c669143d13c66238b7b02662eb20f6c1ed178910e62268c8c884b0ff4621404988721be421284e70d5a1a94371868f00921234318875d17590fce613844d1849012635686f90d4a139c371868f08722ba4212804918de125c1f9404988722ba437c842500921ab435284e70dc61a3c1f9c75d1751012621c842509e22ba402490c10876010c6448f83089a0fcc64046e38df201242d4842509e214542318a2e88731be427386ad0d4a145c28a85190d121bbc9228439003e12043718ca5091231fa371c48b0dc51be621284e90a2a13e427b8a308ddf109437784f1089a1bec27484f90a2a117c50d44f18df213c438646ef992e122c377470d8a2a146427c8a2a8df71bec2458489190e32c41f98c7e8ddf322457886ee8df71bec24a86ef15e2326c64083f318dd1bee6528c0d190d1be628a851909d228aa377c4990df62eb2212c4250dde2ba437c90c117591be631886ef8dde109437d8499091a125c65286f918fd1bee5dc848b092a2ea45ce86f987fa2e7a377c425196212645d646e7801e)) (q (ReplayFast.packedGroup 6 0x121a427c5e722ca00ca426c6270d9a074c87b86e30a2e160c88c484b94aa1f465388a7f149a0d8c5bb409b84621f4404d4849840600a2423c35106d628321d7c3af164a0d7c59f484586d20dd41ae8b28846708cc118852b23f121064208b3906be2c8a421c6cb0d1521061b58351165920f61f89214907706d419a82e8906f0d8c1b78371142920d62fc82e282872d1c5778b3102862caa1bcc0910ae60de2419c6f520cd20c619a8286905f1b8c1c3482b866e0a342999118905307040b880a70186051a32ac6550ca216f2412c5570cbe051a411c81b071d20862b186e3038a0e2a3f0c5470a9646ac723434b869619443f0481f8af617c483d84870cfa18f240ecd0507e23a9a29bc03f0a6d206e140838a81c3038408448198132161a40bc6b10d4618f240ac54b22a91f1e3e38d1e8fcb0e6c08481b10fc9204e1f78d5490171aa4405480d8a4616b20a4c0a10291202e2c386188caf195c8bb4809806e458c29748078b4e18620a7c14f01fa03cc1a5480392460c5448547d1802e1f42400c43920351ffe00283e48ff3197c103467f8cee19fa3fbc05d04191fd61c5820107090aa67058def055235823f9c0a7028d1fc6296901a8fdf1b241f947ed846e08323f5c2ff02111fa624b85948fcf165424d8f468fcb19440d146df89da2d02336c66d0dbe470c72047e39276243c18c89388bdf06f42f747e18caa068a3efc7b31aa91f7621c87db81ea406a33fc67f02111f6638d8bb28f331f6424b87988fb33bbc24d8f0c8faf12546ce461d8936126479f46198c3a18640d147d39fce1f4a3eac58102111f4e23789608c5f189431781088fa3007c09647cd8cea19f408447cb8bf219623e4c7c91a4a0fac69147c987de0fc478847c787e23bc23e2c51505c91f0e10091e28f83344c1f88ed68f7b284c1ae8b268f773b6c64a8ed88f73052c8ef47b78abe23923dac7950b591ece0998dc48f6334ac0998da8812b02548e347ad8c3e04ac248821e841f07c414d80fd0372083a3d5c6090f4f1b243454147841a051c0dc80fc8f0f051c3c347a38a8610c40d0c5eb0f25066622f894a831306840cc81888eeb1e843ba8a0e8f430dac1b48a1e8a6b05f40b980fc8a3b00bc027851c83ef025c0fb8714883f025c2c28fa10a6a107a36dd12106d20dac4ed451d80f2455436d851d17d909f63ad847683ef025c13e817700c207da3cfc12d01f91e6e77282bd1b21059e3a6844d02cd1e5624381c48f1738442268e0e8eeb0dd459c4699856a3862058c4910161131e07780288943037406a80fc893f1dec3bb876d0ede127c25086990322131a3b9cbaf051a048c5cd47698d9202de05b86888ecf1414391424d849a46da25dc1b309751d7610081c48e6f0ac415a8e408e6303cc096424d849a1194568472f8a8a15246e646b5814600a2353c6b50d4e18f2395c615239d1ca615e8f288e4b0cd414745398032006c00b85630a711b6636c845f0db211c458947238b02107a26cc4d902751c8626d841e8e27249c2328a7e8e0324644a446fb88e6258a37cc50509c5038628280e08dc70e6c04381088dbf19b415e82a51da11b66582846316011b5e11e8e0082a7054c0a780288d7711cc49546b383820bb22ddc1a90b76358a356c3f11cbd1a963528471124e4ab43ba46a5950224b422f92ad151d032606482648d030954111465f80c2017407e45e583423fac7b685c308b116ae02b807d00aa09f2214c4290bc916562ca85ab1b8212546d745ab8912122c6da45959b7e372a20dc41b15aa2b3c2c68ad6883745f45a4859516a9106620d84190b0213820e6c1cd0b5518d60e692308beb496467045c5951a13b45484005800a17122ecc005213914be002865e8a4f001429743ab800a0eaa1d9c0050765055600281548a4b00149484523800a1c4a26ac00509a9072600281c88a3300148514517800a3e5204dc00501350e4600283908a2b00144c841df800a077a286c005157d13c6002912a892300149084439800a4a3a0dac0050369083e002820e884b00147fb4409800a48a21f9c005252d030e00280c287c7001489841ef800a07ba19ac0050be90bb600290c483ef00140fb40f5800a03d2150c005213d0a7e0029086852f00147d64263800a098a13ec0050f4d09d6002879e846f001481141fd800a3fe20e2c005038907a60028f9883cb00142ec41b1800a3f320d7c0051f2d06ae0028f8c827300143d54109800a1aea07ec00503610386002928f1c6503066fa82ef1bb501261f78048813f115c8134049889a01443b38476806700142e283e2806300147d082230b0a027c0e9804308763f6c16c914f0b42030486b815703821ca438d40078a461022002c0050212001c28c82a122b200c45d28ba108460fac226803320d61d2c3688757192a2fa45c4929d171900ce00287308063001c01b80490062036c19a8fc0800b04242488297000a18c40d740058542042401981ab01c2400c3a5829703fa325c6528005046d038614b8049006203840f281e915d2294465040e1852e07f40d58109000e04e46528b8f187200143a5906b00762f7a002c0e1052e14640039159190e11340d580fd0da21c8c3ab8c95000a2ffc13a827c82730a5c0fe8519000e45640d58ae919021134176874b0da21d5c0028139053e30a2002c5270a4a0012176cae9052e) (ReplayFast.packedGroup 6 0x99c03c82df017e42ec0248fd501a6037410e823305363244072842310dd08ce2b4856307be18542f3803303de14e40b981710d2621c210ec0dd04ce01e416f80bf0ad2179c8ac80490ac62dfc42281db006608ec29c81711a5d083e03c80490bae15a416f85e7001a3e0c09fc0dd0ad2158c1ef861523da179c8ac853f0c62129c09f83f101ca3d2479d803303de071424585050a720e4c7a2413f9a7a356c2478d4e817f15a42f380170d9a483411940798092099c2b185690d9a3f540698f9108ee036c2eb80790132059c3b080210ece0fcc80a81590476076c05f829b18c20394005886f007e060465140bf9faa012423b80db0bae15a403c81670ec2158c04c8f9100421d9c13386cd07e640540ed80d302b208ec28b81fd1cc229fc5268a71017e16e422e813f10de3d020edcb7f0a2e35520accc191d52342472b871703fa0bd41558e9480f303742eb80d5009211dc06d82670ad21b342e780d30da6008403c80430786108405580a303b621443e8885d0426293410e8a6f0dc6021c0ac41db8ac61b342f540798ad21b4c01080dd0bae0354024847701b6099c2b186cd0b9e034c38f823b00f24054836861707e6003400b806106f220a410740798b9e1b4c02480db01a6076c2b48f9100f21d44109845d14fd076e3c181da8e3f3ab47548d091d5e152c226842303411b4e23b874c8bd74054836820f0a720fca23bcf910092099c2b486cd1faa173c069821b21ee025c111920d2022213406d858307e607a40fe90151cc2204c53f8a4d14e22e0c22e871f00f229f438c81a5015609147db87a082b3161c243404984ce034c11e80490da6150411180db02b20a6c5b680e507e2211a0acc541047a088c06d90d101ba175c12085cf01a611dc2258159067a3a640128ea6867b10c42f5900282b31504916881d004b02642b185690d9a189c28b84af22520cf40b884db104200940ac46d3809208f413385690d9a034c16f91590bce003402585d7046611dc14d8c0b16da084c213883d1f06039223bc6cd0bae08cc06e85690ac60f7c30a85e7001a456485d8241047a034c00281ef0a7202ac0b883c519fa392c91686d28093099c2b18f91009211dc04c81d103e240543b3829b0c2e07ba3b0c86b107111de2b4804902ce08f406d8fd501a6099c111883908ee0a6c5b6884701c911de0698fd50ad23e4406d804902ce099c11188390132158c23b85d700421d9c0f481fd0f761b4c429447784ce088c2b48167013208f42b18fd519fe21842eb802108621d9c0fe924b0422212a0b3c43b0785012611e80db0482158c2b486cd0b9e034c06a82670bae03740b3804903a24054836861707e6003400b80610cbe1b8c29c90e7015605c41e287c91015059e14d90f71812302c5b683ef10c901262eb823d01b609042b486cd1faa173c0698167009218c4313863b109a11dc3b080210f760f0c21080ab1042218a3ddc545047a39347468eab056649723b0c5d7109a1d3606d85691faa442441c44779f22090411e85690d9a3f549258cff10ea33f44308211078620fc05588208093059c2eb8267047a036c7c882410ad23f542e780d308ee1d3401686d3221239347358e731cea0cbc213804903fa397a3a6c0d3221234d467688651a6511de06d85692491059e2eb8267047a036c7c885691faa173c06983bb006a059c42688390862400c3a6876108ee21d4369887282cf175c13380db1f2215a42e780d308620eec7978241047a3f54835874d0ec211dc4258167042e084c43990110f76160c0fe8e5c90e7393c2268e508f77084c10b832f03fa398a0b3c3bb1e5e41ac3a6876108ee1d2c3688167042221d480888730b0607f43dd48759a0611346804873865e07f4935484b90960a5483b485b90b634f2438c8710476215c4378f1890e33aa472b886f8a96084c8b7486da4a63ac2349cf1704761a4c2178ea88ea31d4473d47838f0634f242ece7f1d021d7e22684770ebe2fa21bcc3791e31076e6a18d3d10ba352203cc851005a493c0ed80790dc21d548358f311e6a09f473d41db83b6084c73d8e7f1d0211340d0485199ee350c13e8d488f17336c706878b0f45202e0e880d3101604ec4148cfd1d323a6c4288e9c90d7099c11148699bb638ac2b98e3090cf38442b98e0e90cb109c13e48639eba392c74d827d1d39218606d8ce884fb3254226827c82cf33b46778cf1006a059c80147d1805a395c7568eaf04260122369c23d24b6084c3e845738ae61b4a42ac3e510aa0f7a42fcdcf047e3752369c091089a1b4c64a437986f208ec7568eaf08462176226885b8bd641aa1bccea31e3a0de479048599d2a08ec77148579cae08ec73847179cae09141098717149a2ae453f4855a40210fc16f484581b63422414c1f1053620a44229160908f013c4234853847a393c93b8051042e49ca423c21324e5211619e84490cfe0e2a41cc839108a211c1f78e1b047a3a92423ccff047a3372422cd3d07de3cc241cc3f107d6350c66f823d1a01008601088388c33074c1f985830c31204e4098f4a8467074c2b1856904660f7c30a86e28c8b21144238a0506be28520d8c61f0c8a06c48bf4619873a068c30c833523cd214622687a28eb7355410b8e3e810b02146e98e0108ee1d6c60d4819a0662be205ac6cd007e0b3c0c082dd0f9e18f48b980b51032))))) (q (q (q (ReplayFast.packedGroup 6 0x108404d85171faa499c06b8e610a3e06943c68b1701ca1c1c0ae40d78c122f9406b80392535035e072829b05c244042ef8211150a2f7204dc6090bb600842f184a32502158c2b485d704ce1efc35384870c2a026c7c18437001e08c42c3400b83b600842f184a30706175c16880d70a2e43fc7ea91fb0015035e30485db0042178c251928107060dfc2b185690bae1b343df86a7090e1854116809b84ce40542eb85db004207cc04d80d6845b40341e283c70022145417040d790aa3cba04dc0df01ae45ac8df809b045a09442c341db8bae1b3401085e303b6189c371838b01561b342eb80210bc6076c31386e30716158c2b483c306f212bc7ea818100160eaa1bccf91235d076e0ed83790bae1b3401085e30c2a1b8c2db437983b6158c2b485d70d9a00842f18379071604fc1de83df0791150651d8971063228da27fcef524d6290a0f9ca3d15322acc4d381f31cc50f261e484ff17ca493227fc0db1e5d0ef620882de86f302ac0ed42db842e084467941db8ac615a42eb86cd05a200842f181db0c2a18f437186070c9e0f0c1c583790792070416d83bd01c90b6e08485810ca60b7c427919e83b7099c80a85690bb60b4401081db05b60f0c1bc83c906f613fc1de91d483b7099c2b185690bae176c36682d10042178c353863d0f9e076c2434539882a0b7a0edc3c30792076c06d8f2f24020f920edc1c106fa026c2c3853903b63cba29cc1c101ae1dac8df85e5045913fe51d84f52065136e86b84830cad08de14d823685a318ec26d84ff05a1149e85d855523820f9227fc6cb0042178c25b8327040218a4000882089b70b441c180210bc60c9c25bc39d08ef185c1d943ab82e212821cac3ab0ffd0b461688394885b313456143c995ae3a0c56142d181560b442b483c285a300842f183c90c760b421bccadf1d062b12168c1c10d9a00842f180d518c60b340b880a1014e002c07e81b903660c9c16885d70c52158c1bc43c987260e2a1cac38b0042178c1c9c6cd0bae18a4371437981c21782137c1a704dd0d767f180170ecd0d4654184ff13a50c1641b89f706d6280214bc35d13ed0a261a88369141109be05080a704dd09f61a080f7052509de1a8836913e909be1ce81b9005203f407b830c83b7076c1f2423383560442116c2970f3d087627c84f713b5083e27c84f513a9076e00691610009068630f812b1f5247740d1828505120e1a093cfe3001a458432f40c3873a00340939161060a030c411415983e61b520a1c90d14e500862ed8020827f121c371413d873603f2098cd311a46126c66240b5816a3392097c4e9146103a642b8dde817f217c11e82411c9502d61078d08810b3a2c6fe823d1dc501e603c8cd7047e336a03cc23d048233f2025c4270ebd01260d591d0804b05c419c838a8043175c03c80490ac615a43668fd5004a00840258541162e021410e86a90b02141404384a31fb6210405588211c2d02160248fd500f2012c2a08b1704ce088c04c86cd0ad2009401085630b9e034c04280b50d5216043b38505010e128c7ed844b108202ac41087a31c1902d62b185690d9a173c06983f303de07f430a83df134e112c3d18dfe810b3f542a08b170ad2008406d85630d9a335c11f8cdb010a1aa42c08505104202ac7ed40858ad21b341f981fd134e3362025c56900f20b7c2f3800d1f061b342b48025004201e42b182df07be185437185e70096099c06e80db1faa01242e780d3162e00cc0f781c5027a14e431f8841015605c40b6817319b6383470b8d63085a1e8c0748131025e2bbc1ca8b2a804b1b3406e80db00f201242b185691faa02142a08099162e45e43188627095e145c250858109b61c847ed8025015610fc04086910dc6191466d83f11c19021603c856905be179c0068f830ad201e416f856307be18542f380dd01b601247ea8b1722f200cc0f784a70a7205b40b983c880f301242b185690d9a3f547c8807917b638b406d85d719ca0fbc010808501321d9c1f981fd134e3822042cfd5009201e471680db19ca175c2b485cf01a638d404291091c49021622683ef17b6108c0d0875f04fa151c6f68ddf0a4e391a03cc5d700923f542b4808502ce2c5c133822301323e442b186cd01a6036c03c80210ece0fcc0f481fd0a2e40544d38de31bfe3364705823f086217f424a8dfd01d2381c2fa843f030e02d411640858bae15a488486cd0ad202fc01080db0092099c2b18fd50b9e034c58b84b7010a1aa42828087094621043c588210156050a042c4b707e607f480a89a7010902fe06d85691faa442403cc839109a3cba024c5d7017e026403c854104ce01242b185690b9e034c06d813f0042056422581db04660e741cd829b01ca09bc10982f51866299413b8a6e8467034c2e785630092099c03c90bb017e150404c86cd01b604fc2b4802102b2112c0ed8223043a1aa42c085051fb61084055882110e108762b486cd07e607f428b89a71e0d076e0ed885b0b021414210841c82b315a401082230132150485d85630d9a3f541ef87670c2a05640ed81ef0dc608ec14d80e50016318417a8181052a0e1209fc0dd01b6099c05f822300f21504024853f027e08741f880e51d52009492a421d809201e405f8541027e036c29f80dd04ce088c5bf8845004a083e11d8d2e817f01e42b482df0bce00347c185d7041e) (q (ReplayFast.packedGroup 6 0x273239ec27f25591cae7f3895d08ca2d5a390d1051b311c7e5848463161d1c764a1847508c6250238bd16912e11bfe52c846314b90de622e8b1286ab0d54396837915f11b8e3f783268dab0fcc3f646d3838a1f3404046b386ea0da457f46ad922211d44e445a18b42088a349c4870f7d1a3e2f385ae824f049c561468d8d921a32335c7490211194e1e485ae8c3f263c8eb8a3e8a83185c10f40218042150230ccacb0bfb264c2f5c323148d179e295856a8bcb0a142de45b98eca2cec191818c8b431c6c2d0402180422ac418d898a8b6f0bac40d82e68b5713e427b8a1e817302e456e45a59f66306a2bac4891ea5151e4be8a69063229d21b6c36d16450b261648a668a7309fc22c4527944e118c510451f8cf2148c2d7450f802240aa27fcf291b52126479244e59616047c4cf4477857217320fbcbbb03ed10de36686e28473005c2d54031847200c2216c1bd22b909de13b91e8823720dc08d427786c609da204c00b0f8507362bb81cc87ef0fdc2d24121887e048213ec5f904f90fde0058306846f07c411b43a583760e921e4c5750811087e8ee821e878f3ea410291ca856f0adc15c8da0878b10c42118efc877b3cfc7a184991b610d767428f4d1e9615cc758432d86ba0cb21d0c8691bd10e767a084331e7d0b2658e82c886ff0c7419089b886f30c8c4ce4373861247740dc4367891a1fa479e435d885e10cc77843558e5a295219ed1dd07ed0cb678584311ddd0b8607b80fc85bf01cc68d42d18ac61b34243866a859326cc18b89a8858b3c541f88d2a804f009c57a41dd83ba0dca14dc353165909d60de89b284df128c42142679e8e1f9c79c8594846713d4119425181ea0722119c4f709f228a2116c275002906de25181fc827f2ab409f8a9e83632b045eb411b8236474c566415f807e43ca022c0450591052e05080a7005104761c786b3070d021e094814880430c8c18b898680170084043800b149204741ce85e308ed002e08e8021010e28ec133800b069a0d9c1b68355146a273c51c814b05020b1208ec087004228dc4b8811d14760c640dd86c71fa21d1439e871d02be06c482789ce8363008413380871466002c6018a4117062f9c10d832d23e5057e04380211476002c524836d139e28dc4b88319036105760db83a882b30d4c5e7413f86da2772043c5d70bb6002c1a680210bc6021c09f8159159904fe01080870ad22b0c4c581bd004204fc22f8ac6827f17742eb80210bc60b7c2038469158a0ef480e813f15922adc27684c921162e5a043c5d70bb6002c01085e3010e0d340acc4a3108604de318800103d1021e2b4800b0042021c093815900e61b1c1918137189a057c22f822d13e2279c4f4901d2191021e005834d0042178c0d88323063a0c5c0ae8985130e021c3dc422d88d213ec56b41f38d561a3a0d8c021189a059e05591b882bb26541aa8988821b042c086802882b326541b68966824f2b5c1b689e482370d9c1b289f0801700840058569147a00840058a3b217e1b1c3a2846908be1dfc51f8a41018e02ac81289cf100a2912025ccdb0b9a348a005c0db0ad2002c133811b201a012c03a911b20d901d60ac8217042a3752025c0db0ac6175c2ed86cd00ea002c01085e304ce173c0698dfd1a263b8c1098e5d202a42ec1f986191f223b641ae8e8b07de012c76d411b81b615a42ed80750016008413385cf01a63f5408d81270f9242ec356815999b60844675411b9bfa3b5c68987c11dc600d419e82130235049e5618323131903966628d730426358a03ac6cd061e002c01085e304ce175c2b4863b0c52158c06d8075064e06c41ce83f30766141407283df024e34ac1f78f1a824f2b5c56984ed0859039636685d707e60e742b480210bc6099c16f8f910b0220c4293407581b615a4005826700420c94093815900ea40340f592b90f9101d601082670ad218ec192812702b2158c37f80db0bb6002c06980e5257648844098d2b0a8a01cc03a8e6c81cb0a5406d863b0bae002c06980e50f9205740fe415995862a64559815915a1057601085e30ac614142b485d70d9a179c1ef801903921caa093cfd505be15a40b380210bc60b7c063856300160a5406d86330bae034c07281fd0b02049c14380ab0bf20ba406e80a90465039614d8bc716e20bd407241278a0a16047ed411b931a2b0c0938a9881af2a7c55691a113b9002e0ae80211476002c51a8971063e06ec1d0873d0e3a035c16881f3023604745cd8a3683e728d418f81bb07421d04374915c81af008413380d714650696272838e82bb002c168804101b60574061c29b018608541088b6682bb175c366800b0042178c0ae8617076620ba0aec0db0ac6002c02085690bae0b4401085e304ce40540ae822d09461e540e28517077a18540f983df034908b6005815d03b702ac1c741a5a4420b6c27f415d8ac615a42eb85db0042178c0ae84a30f2a07140f49037235e14e4601850e82bb158c2b485d70d9a00842f1838f070e07040a586e30c2a1ffc1bc4127837631247f283a081af07c485d8c491f222902061c29b16de084c5e1409b9cbe3452005c2d10042178c13386cd0bae158c005839d07e6185c25188210156070430b839d0bc6049c5cd80c304dd002e2b485d70bb60a5416880210bc6099c2e7901503b6196c1bf83830c12128c94084e70016) (ReplayFast.packedGroup 6 0x1e9480a918702fe097412d801901ae12e2036c98500da24ba25cce05000209cc25c86c90e4a22a44c28aab153e2a6c55381bd22be48d225cc11d09710b6e061828d0aa50afe16d82be8aa715a4020926b0aa6185c8ee856700023d540f481c50caa0e1c0d88ede8aa71f3c40b87ef04d209cc0d6825b045a12e6784881b1dbe2a7c556866518990c4e18987e31309064e302819303890dfe690831d8d6e382a13fc27f048d0b7e32f906c856b118c4d5422da27a0c0408e42078caa07a20c9c1f504d105fe7b9918724a1035e3158621040d030e06b80c3051a28f468d82d30016182a061c0d701862614550828d05bd030e06b819300160b4c68d80c302fd064e06b828d00821d7a06bc553056a0dfc15a80d709ce064c33389768327154c11684b9056a05fc037831f0082073c40b87cf0e7224943f78192856b08b402088170f9e154c25c85ed063a1a9c00582b48d4f11c44d0431d80e60c6c18e800b0d9a0fcc2398938863b0c7467045ed845a010425c80d703b2073c39b90511ad108b62a985ed045a0dfe239892100160dfa116c5ed0aa608b425c466786c640ca2f6c0c30971154e1aa84b9808212e433380d709ce17b42a98c4d14a5154e020855310361b248c646679c0a346c93581d90aae186c005856a8973010406b84e709723134538455380823814000926d0aa61f3c2afcf0911520fcc15e8335051e03bc6cd44b99c0a346c93581d90aae26742b5806d096b002c49e44b39f3a3dcc25984b50abe461a0c5ce0509723c1a06bc0d703161a9c020866701ae28f40c5875f8ad6155c935472d865e097a333c0d70316199c353c00b0fd9199e06b818b008215ac2ab926b0c1711c452340d781ae062c2f6c0410aa7188431580011c0a49b40f484b91e0e176c3af44b9847a0904748832f1dbd081e0e281b50c15062e06b818b0187010425c8207060e030c2f684a30c15030e31080c303dd12e6020800b040f081c18ec70d05b5081e67082150e1a376a0c5c355040e062c06b822d840e08b4239890a845b1884183800100820c742b1822d0002182c2f681ee863b00048f880e30ad607a430585570ce219343b98d0d119a01bc401420786aa002c2b58555249907860f082072176082409484b8856b11cc487418b88e624820bfcd5705660ad46708faf199d035e06b88170d4e05fc18e8f091a363c140208e05102e1f3c06b92811e0e1984333800b0d9a0c1c169863d07e608f42438e910b0a20ac0c588a91606186c2a946678ad6155c9358a9308e22a0a1fbc5550ad50c76353881701ae05fc18e87cf00824a041fb85530eb6199c10b861b1c8238f43308b068ccf354c6ab866113460c8c57f4553924211cc52a43f78f9e4a0418e828d0082482c1fb81d9064233847208e3d0cc2244c03889c287ef1f3c353872d04e607bc30b8473100505fe2ed817e863b1f3c40b828d0d4e035c005817f2502064a189c31d06420c4c4c3431d92e20c5451b4193902e1a9c005817f00820c741aa837f0eb6064c1918aff0b1e2bf21bfc47114b90c76020831d24150afe15f8ce0863b002c1c783f706420c741bf858f136d0fde00580ab101505fe2f385ad0ad6154c3e640d781ae05fc02086670fda09cc36685630c7a18441fb88208ccf035c0bf86670f611f8e18d8a9a8f63010440b87cf051a0d5413986cd0ac618f41f986110fc6293c1fb80710e673554695824119c1199e02081cf8cce384c1578e4081af05fc3e780410d1a073c05480ab0e66035c75a811b1efe1e6e3cd8dfc8e6705fc05581cf0016179c3e7868d0b5a0104134881b0f621ccc4d18a5f05be2c1a399c73320ba1b623d8ce071dc2090478541cf8016179c3e7868d0b5a038c02086a702fe0a341aa80a90156028c0e780dd01aa06bc7c1853f22f2064c12087b0839f3ad406e80d504d21dac079828f0c2e073c19e481b9c0a3b7c15c8f088ed703cc148417f82fe0a343f6800b0bce16bc14683c3065a2b3c38bc47115b90a36146876b0e2d05fe1e188170f9e010440d882314da09cc366863d07e6184430a828f1d6a05fc2ed832c9047010400585e70b5e20867028edf04823c1a40dc6a7102e1f3c020881b00161b3453683f30e4a269c1648eb508d61f8a40dc5e70b5e0f0c020835522f2204e29f82410589202e8b891488fdb0b4c68d412f89f213dc097479f873e09a63cf82688fd33e8422b47c18f821f9e06d80888fab313459841018e92040437b44e59bca219c6ea417f89ca05fa3e8c0371f7203223e1cd6724e11f062b486968b5316a413947bd8c2a080436484f302111eee25e90ac8f731b24279868a8f47159c3da47a18ad209ca3cfc00b04d51bae17c833901f916ee304880c876f0edc2dd417f927e2bec4cf86eb14ad05d60bf817501f91e5622f8ae08f1702040c08b8a833b00dc0ce454794d6118c2a3478382f605c407e42e188ba2b82079c0f305c1165650587bd1a750d9e11e85cc84cf099c2ca849906cd0c464ba831112ed1ce619087388ebf148c33785ac827b1d7c09e44d989b20942146ca9f130a0c8c51a413d933e0c8c57d40f781ee03cc09e828c883b1d4420e476b86420c744c5476786420c7418989a48afb15f42c081fc8ec326d423189b68ebf0c8418e89b28b4b169483547518afa1f523a6d13308e22a22335d2130cd51d266ec89bd08be))) (q (q (ReplayFast.packedGroup 6 0x135c250400980f6305403d900d02fa0004026800903a21a9c2ab8024801301ec80681e902fa00c440b80090ad61554139808b81a61a92004c031102e01ec80681e9001205f41fa85ed0f9e01ec021804d012e022c94083832309022e03d804302fa0004026808b229e168490c818c81174034831918f0c5500c603d900d03d20024021817d0002013414a86090796062c16e8f5d22121d641f483f520c61084045852901a600c41f9835c8063074c088400980f6010c806817d0002013404082690626044417580090062115c0c6900d03b507a615f926a8223181c2a085bd221101ee03d804d02fa030600085bb102e3f5406081d10c161e8c13985330af2035406e827f080a03347b9806502921ef43d6803f0b6d030600085bb102e030429185ec818316ec40b80810bda182c2bd87a280f7013403d86a70aae07440be80011faa009618980250c12081a012c1d10222009203dc04d02fa0fb40008fd5045a01ec1f485e7096e03046aa823d1a0a0cbc808911904b207a419b862a818301340be822d07da3f5403d84b707d2179c15f8295005a14fc11e868507e23a9c37e8e7920224464384804f04920cdc0ff82ef1d8901ee15f829500f633846aa8d39018241da03dc29500f638847a08e790a8a08f4027925b1d4e2fcc069809720ce36c203dc2bf052a01ec2a5907708420304742925d0546034c3d982c7830202ca060c34d0b2210d4932407b9c7e10c46ed804f0a8600bc15f8793242a1d2c3aa80d30e121b84136807b049217d40ff82c7018108b61f68fd507421ccc1168813096f3f548bc422d845a0afc14a851d0842202c1398e851c7e034c25b43a18742388228ec26904920afc14a90771bb616c428e43ed852a346c7838eed07da398c68d8fd524d63814120855d1dbd0fb61f483ed0ad6155477a455da0ee496c210843501a64514782430ba2ea0f7c89a855d06150fce2c783f30bea260a25bc54b24b90fce11e8e5324b634121d0c6b71e810d6e2e5855e82fb1b340058307000201342b4856305a2175c2ed8fd502fa1a9c134831306b6185c25b84370ea20e2c22b9109030e11241da417d8ad244247ea85db009a002c18382d10ac615a43668001052a0e8415f83f31e5e45e429f823d103a14cc2a090310c7a05f430a83e487e701340058fd50bb615a4000829512f2249c1f98313022217d43ef846f047a41dc75343f38bae002c18382d10ad21b342c183f3134d0c4e189886d048208f474f4313862638fa2afc0d104c90e862ed837b1a3638149358eed07e241da045c04307d20c1c000829505b22e8c04580b308420e841ae855f047a15146c08e531a0a04cc151417d801a2e8c8a7844902fa05cc00246b784823c52353c25504d1199e22480990e4518ae173811105c5157e01f80ed02160294014435b841a461c104825b0f062e8a199c00d254d09ae1ad82ea840f09ac2b58f55040e0e2a012cfd505ce205c3e78557066609ac2af80611746009425046218c42338c1088cf48c43085c10a8ddc8c2308fc1208de28b77188431585ba8c17179c34985ac8bdf205c2f6c26904e60354132426b84d605ec0b8827304b6029c05088248abf16dc3d243338f7e1fbc1398611230e0ccc25045538b7a15062bf858303d1148e0e9881e874b1eec0bf435b807e1542179c79f01db474437a80ed01d6128438a42bd90b23822116c7ab0d521efa088c181007e20cc08880d501ba06aa0edd0630aa1073e10b8e2483271bd408880190a82083209cc6bf2559047605191bc8187035409c404d823a030c2b48567009a00041168193105a073c31081db038a0d6c37f41db8ad2073c52e882d0002159c52f858f08c6296452991fd0dbe07a42828a5a839f29743e78817149e294c3f783f314be163c1b586df08c640cc52d8a5908da139c8538a56832708b4000804d0186159c2b4811d0622185c8ee81cf0c56064c000880d057a17fc18f8a7914f60dc42c782f31e4e29cc0ed8272839f04741168311009a030c2b480410f9e205c3f781ce86231ce418841cf839e0af64bb898309ee199a0e7c1cf069a0c7c53c8a7b0b1e17ba116c04d0186159c2b48041023a0fa4702822d14ba09a437f846d0e3641dc1fa8eec845b3814116862b0d923c2440d82bd071e06046cd422d9c0a00041168621031620342918683010200520c5ce050002062c78381e9047a3a4416dc09705730964906422d80021f3c40b855e809b0a3408e8971018615a4523856700820fa468d8e05009a188451d8001104e08b40e2835b1c5d08b651a91b11491013651a8f0914760af42a482b90d8611d41d2804d1f89047606182db023a08b425cc7670972266c18b899889730c8c18d8af2845b185c02082db0186047415f81d10ace15a40008273035a3d5411681c50c5607a440686550eb60e1c03c8217062737a411f8e12845b205c3e787ef057e074413481ad0406096c11681cf01ba077c0a58f5f0626266c4d1896906d62bb2189c3230bea2bfc4fb821706ea34aa08ec5670ad20104000926b1c0a074418987a5202a461c02e825d04aa3a4411d823d1dbe3c1c3d18783174648042d3811c862707440208e050c2e0c4c7aa862b000207140f4880d03150c4e3e788170fde09a413981ad04b63a44116823b1dbd0b6e16d831305b6030c2b385690082000493581d103e2) (ReplayFast.packedGroup 6 0x254250406380c604b214bd1d9159509de13b835706b20a5a066c00b019912ae25587da80d70cd403581088c3f444456646198c261c8c34446118d461aac345460b89e64a02303c567248e07f2244c489042e0a3a29cc5390e9917d62ef8d7504221f0a2f4c7e9084d179634e8fa88bc713e427b89f08bab01dc11645bd8fc23fd22ddcedd1dca123c76b459b9d26381c11e8f0a8b2f09743f5413f943a11b450b411b823604fa182cae71e5d04fe182813e8b2316dc1c7458d8492089a1accab706b2278a2c3c81104ca0d6c90b435786ae0a5a1bcc71f08da0de229cc46922650b868dd846d05c10f1e3f283c68a3b08f474c451380f234ba182c6b30609137e1b5907c8833106426f42ab8a26147415782ab1c890f5e1eb853885f7441417d437186e22b02067c0cf2125131e360928884c315fc13041d583aa131a2bac1c10fe515ce0e88824828f07440a3455f87e249ca2aec2b90a450f6615d8f7f1d69032e1ec80ca89a7469c2694541817a478a1abc36f04ee0d5c5024529801e1c9a292c2b902110dc61b1835706e22ca2145c0ef051512de7b48ef28517456c25b828a85130a248b3452383da042205cc0b908de11b449b429784ee2bd414b8a9e84c3098489b451d9c2a0acc79642bb85760ac6158851d0d32358a28ec2af055a35ba15dc79b056f0adc70582bb1ac1144e7b58ee085630ac415582b31b5912262448d4c89db13b445c91c51ad10d4e4a68917128e0d4c48e450989163c8a276cda90e52384a17cc45721760be223fd12d08fd124e6e18f5909263d3a14dcabd029a0a6a041c011010505f625584a902f9032e065845889ab14245c3447f89aa11b47b1436d88fe17821b0c113214105be0b7833285f71c8423685d485f3115422980cf0c050a6e8108abd0a5a1be20eec7d30e5504563738115037203bc186413b85f20bec1a0813b01f90516334829b06da0ca41b08668804f009c0a288b703b913665aa846316a1009e45b80270289135e4c184ed12fd032e065859689ab44b47b28b48817b1a8c05e41798d422e4a0b7c17902de03f225bc5f921850d0607e83410ed512ce0dc830c851f12cc14784b6882f105c55744b79c3e389a14dc29b167112ce7228e391c4512266638d37091634fa20bc489092a105a244c5751e8510d67138d3f042639f2147c495091238ea07bc0f7051d109e38d8f7306b5105e2458f36867f16047f042dd85ba166a0f6c583067e07b428a43f38862109c78942898512490c50843ed8a42435c7d043db89221c521e3c0ef09e1049e3ba8126878b10c46d543c1895213521d7c3eb19910e968c98f0f0cca3c2a1d0cb5108ca255a035c33f00d50e7648a846513d102d603c80b4853f18c4000403387d6351200ec0010c4e175c366800b060e1e7c0848269003a23345cd8335033e065c0d382870b060a7a00ec00b060e158c2eb86cd0bb60004313879f021214140e284370c6200740bf8041070e149475a8033109a0212019c1b10dde105a00ec0010c4e002c18385d70ac61e7c0e284370d9a18c4084839d071609a42b48fd5109a489c0c081710abe09941738033034e440400e439d831607ac87a80110f89062e41a818a86eb15c40f4435d8f32364c3eb8da0862316fc767430b873a10bc2188f5685df1aec38942dd9f560efa168c9d706ea2a4215fc64d07090af656c8465126509fe1d7914a845b3a3477842079c02378c6e985731c05021615e86110109049614991010249080e466817e83d315147da81e683c310e423f41db9e523c542478f2283273adc6ff82a71de5062e1718f9305d505fe25c8311149d04e61e28ee91de103066f18e49042633ea035c5830cb1019e85b830a809b080c134403187b6019a012c5550ffd00060008c15009a00940608000804b176c00040098bb609ca000c025000200242f18031009a01ac1fb813880d709cc000c0090bc600940188001009a0a542e7800b0bba175c1698d5500d6403467082d10ada14cc0c581e902fe14e438d805d20d9062e51e84690bd105fe03286d50b021532035c00b05a6173c2f182951a72150c21882d10ada166c3c6870703f23f54670403180120934069800b006240348f8856b0aae15540f486a4806301ac004824d001600247348e2f1e5e01cc85b92a90062346a035c009049a002c3a440259faa15a400485e3009a00941fa87a1027238bc026856703161e8401283f50012178c09c8569019a05fc8a8846d0646381435382951a363c1c77a8e9100d615140f386fd0eae3d7488e8efa82ff0024066804d15c2117456e9063078227bc0c981030bea366c10b8cce819b433c4c940258316159c2b4802507d200242f18001009a0a54202817f00ca033485d8f730416096c22b86170f7e09cc30c81db0c3e037476787f303c2273c0768513224a25c20f0c75b0b1a26541918acc83b70a0c20885e4831700240f48569148e09cc0c5846d147d062e0048a470d86178c0269063139e38bc35f8247080e10442078693148a2924402908b20c905fe7028eed06f6173203dc71b04d1009600485e3000215a42b3807b0d4e0e940f0817f0966082c0128fa880f700242f1807b0ad207a420283d51c5d05f626c80fc823b1164067906c822302a435a407b8ad20fd430a8273008604743ac4031a2ea0082012c12b078e4894282858704e6)) (q (ReplayFast.packedGroup 6 0x12dc6c24091812a1f0466a81e71b6a00bc2ed8dcd000e400c3aa87070862150c0d481e3012212920f3c1e7201a35ba0f3c00b03ce3614021914f0886176c04b8dcd084206a421d8dbb0ade1f0466a85cf10fe09046d6833b1f6e02b483491630c86372c15c8bb70bba07bc1148db904c211342e2422987c60fd491e83950c52183a0f3c1a90bb637342b887c119aa002c2e7900d1ade08f443f846f123d06a63e08cd50352368410b809483531f0466a802d1af6084c04acfd51add00b63e08cd503a209a412a81e71b0a176c6e68fd51ade00b404a83930351079e0f383290f8233545db825504ba36142628009065636b40e58dcd059a35bc01680948397155c0e881ca83cf09a45db825d0352155c0e8856b0caa07f20d4c2551b0a096c12e859d0aae09245db84c51faa35bc0f38dad05d206a41ce41e78f8233547ea8d6f005a089c5db878303960e146e6872f052a15c411e81e71ffe08a204ac23d0ae216745db832904d2097412d84c500120cac6d684bb0f06108421984310166372c04a8db4898b0bdc32e80190c72145225dc545176e36b43c1838507160a5432d905f03cd12de5db82411b5a025c19d82b903f912b6340840d04aa0be42c18606894b33545db8d7b003a084c91990770bae090414a81b71b59024611e86a71b09001e1f887c119a9000e0018db507e211046dd84211faa35bc835886f0e9635ec7fd854d1b0a36e4048800688a7145c0fe800088970a6400443fb8842108c7ec8dba87a311cc4a240078eae1b44028844d000e0f421f0c81106b60f842c343a5807600721c6c38d096e3c321c6c38d1e02123c777438d9ed2122c775437183061a420f9d08503e607121afc0f121d50cd613982690b82099217ac3a51dca3b843308ee2857b1ae435186b10ba620320d8c4c12449045e1b881170cb606c41af836b15e909f615e846f08ba24d2130c45304c21152137c6370c4e203207bc33501ed08de0058a468457002c3b04209842e205208cc6a90d4208dc104410f81021824137408d8b3a128417b901504fa09740fe40098012034c115808d0719002608780091d9102367ea8dfb011a396c08c8d1107e2152c027821304560bd48aa8295084210bc8a68ed2821f08ac087838d9d8e1c447684121888a176c329410f823234441f7808d1cb63f546fd8213045630dc090907720d648cc14a874b0da2043c60d8c951d86112c7658241071a3b52004c08d1cb604646888fd51bf6084c1158c3707f63b1c1f8812120ee48cc14a810f1d8609040048ed487f708ac1fa92aa80b7036c1fd805a824310bc2118ed302423b2a115c22b1a22046606d81191da108ae6c7808d1cb63f546fd8213009e08ac21084ad1d8e0fc425244ada2163b42115c4ad1d9612ec1158ec68977023472d804f1faa37ec1098d8f07e21a5424b84a51da610c42668b871da912b60468e5b009e3f546fd82131b1e08ac76383f1084612962a586dd020a41da115c3c307fa3b42046c08d0c763b420e5c5db0b71023613482551d1209741248c371f723444000808d1daa176c31a8516811b3f546fd8ebd042e12940168545047a15c40f186fd0e0a1c3c3a981cb04563b2c04684ad02be363c17390e8895b3f546fd802d08763b1c1f89002894b3f546fd8ec305c63ad411d8a34821f0604061810e893f150c21883f105b9109601b91631f4e036421242cb8f5e0b2a23dc0810f710db68cf836c88f333343e182131ae9113e74786d71ded01be0378928885b193486e4395895a0e52209c4ab01f9021e040808687531ac435c80bd0a3e07ca1cec23b153904ee80d841681ef04ec07b43219f92435c85941b780160c1c31481b7086e0e1a13cc69106764a020a8c4cf04a1037e005808880fb1aec03e847a819f0c8c1d4407d801627bc03e86b308c6279c4f48279018e13a47b889ec80ff18c4349407d92ce06f4407847b0d66279c03f89ef08ea118c48a89e90b8e170c06380cf0402193c4f885e3234a01f43bd921920ae1db41e689eb094a277c19283f9102d033e03f89ef08ea245423189e90d861acc4f3847b0d56203c4ee80df09ce13a44f6840f09c6033c054815081bf273c19080c7037a146c03e877b20ae1ba44f5811f085901fe00585bf073901f620789ed0b96088c209840712ce06f406385bf13de1b0c407851b0eee1dbc26489e1089e01fc03e80df0c79113e2df89ef0d86259c0de851b0eee1dbc3be878f0876113c35586a30b6a1ac420285d10b1202a421f847913e218c43444479881e27b42098407101e190435b84c513d611e425d447b93ca1994239869c84f31acc4f386bf081e27b435a89ef0d8611d448a92ad04f2259c1e689eb037a146c23d849e8d7f091c35dc91508ea27bc35ac00b122a11cc35a46b7880e103c4f6864121111ad62b489e48d6711b423789ef0d3b002c48a4699989a2cda076c18301d908d611a81088b730f243da4525801616e213ac33b0a4904f609e8a7312f60c7c52b41bf837e09d20f9c6a303e51a4e044800085ab176c02081eb001e31742f8864d0b320b54223868c84130bfc104468b8a161a42315c0ab01d908d62c1823486b30d643158ace8d0b44ec50d46658cca2792334c471144d040600581008ccb11c44f74659888a110c348463da0aa00a2315c46d15a90d66234871686af3f5c56140958086) (ReplayFast.packedGroup 6 0x124e02684b88917002c590800b06460c5c4d642bf8d3648aa154c63300010a9634882bf0d110026154848b00060a94004448b854e188a204c4090926000c2458dbc87371e7c1cd41cb8f3e072a2b5c79f234515763cf857c84df1e7c13741f38f3e07ca0a8c79f02a106de3cf81b68aa71e7c31542758f3e09d2043c79f010d030e3cf80c281ef1e7c07b453d8f3e1baa024c79f009112ae3cf84aa80d71e7c03545358f3e165a1e3c79f078d14be3cf855c8a471e7c291417d8f3e05f20b7c79f02dd0e763cf839c83c31e7c0f045218f3e14d2058c79f0161035e3cf80d68a3f1e7c400451d8f3e1daa012c79f004910763cf841c81e71e7c07941758f3e05d20a4c79f029114663cf87da8a2f1e7c3c145158f3e1d72286c79f0cd513c63cf875089c71e7c36941158f3e0452128c79f04a113663cf87cc89ab1e7c41d43ab8f3e0eaa264c79f0cfd13163cf87fe89771e7c2b944b78f3e2022070c79f01c10e7e3cf839e896b1e7c31744ad8f3e1fe2252c79f0cbd051e3cf814689431e7c25040058f3e001224ec79f0bb1125e3cf852e83cb1e7c0f243b38f3e0eca0aac79f02a907263cf81c889231e7c28c44658f3e145a1c8c79f0721114e3cf851488731e7c28644258f3e1242209c79f087106d63cf81b487931e7c1e443e38f3e46521e2c79f07c507be3cf81ee81eb1e7c07a42a18f3e0a820fec79f03f907163cf81c4835f1e7c0d741ab8f3e06aa084c79f021103f63cf80fc82831e7c3ee402b828200aa1dac79f08250d9e3cf86cb0c960f8a0ccc36703321c021b3c4730e010c563cf816d021a05dc00241d38f3e074c2a942e9892e0d9a158d01b053b1e7c3cb843882b3191403e81590c3d09863cf845284ab0bec00583b484471e7c21242099faa0ba20ffc71b0446098208ec5bf0e360472045c08b1b46442404584a51b45046621d92a2811736a4045929f1989022e045846481cb01a4000408b9b52075c0178069056236ac2a1820907e2400c3a787890116173c2eb85dd03fe085c0728d91023235fc11ac23d149504663cf83d304aa005c08c823483ff082483b863b03ae18c415d408b856236ac10483f1005e400c3a5849d246608f46bf90770eaa1b84384808b04da3e1c1248d73009e0a740ff83150789127610b83c58c7636421b3c4950005082615883c4811b15541fa856a81170ac46d5808b084210c487e8da281171e7c069808b01b633141f48fd51ac612d46d1886f1ae6002c1588dab093a0fe46d2805104123644256808d0c6635fc1db8366893b036c24e8000896b022c252c3fd1b51022e06d84a500161c34005900d23e215ac0728555011512966d184a501b6331400580d31faa358c437870d1ae512966d183f101b63312246c29500820aea158c5db0d2e176c60a8da3091a3f546b18cc5094a0fc46c8821720ee0a7c158448d88421232252c63b093b18cc850448d88463f646d344659faa358a1bbc5bf06ee2982151c54505450b7e5f082de82bb1b140ae405980b2036c81d423f847e495a038c94f00e201cc488445f8bd209a222ecd2b1aae198c6aa44299e82198c7a14409892612642468f5287f70ef430e84971eb10ebe1f883ae875b0eb424e8bf687b73e8411192b30fb10f0629092b31f4108fe11f82410a3908fe6f3823f1c190e6e050816d03721282170c2e1001609f2076c79f01d9053e2a1853c819f06ec06740cb8736053a00dc01b01950d06357834084731e7c11c42d589ee0b5202ec05d0ff9003e005800e873f07442ba41158ad21e8a009c01302290e761e0880085bb150c16e414983820522065c00d01950d062fc8340872b1e7c1ed43778aaa48f2197cb010db2119425a42d5837a2e5a166c46d08ba28b20f6c273001f036c83f82cd065217c4197840906ee166419281fd0d9219340f68c5d05aa02ac007801f24dd0ca6194800086ef09a42bd907f03a609642f884870f990cbe1978329064e0002197c59903a617c4403828304d241fc12c8255061a1b243f7864d18ba007c278432986524a1a195c463163d0ca61348c2f0c9a09641cf8516859b15ec0e9877120fe19bc33c83e30029096e12d85db0b5e476c2bb879f0a2e0a6634b800084b7176c114c79f0ca506a62388794816702cc26c4121801611c480f410182021b62059c45f08e22d8204ac35308e60512016c23d1d2d001e173816b2201000e6e38bb7000637340038fd51ade08f46c28097057209046d6832f0a2d001e0018dcd012a36d421880070f8233547ea802d1add02461fc83f6805b48cc10982171af600b46d040039faa1f0404a8db5000e35bc66a81211b42085c00181a920d641dc3a5829505760a643ab8009012a36d404887351b9602cc2208dbb0452416419b8d85085248946e04229812a36d494387af1b0a10a46e040b38b661b3c5368377016506a604a8db501221084211842f0b6636ec6e584d50165000e66a81a901a6000a0d4c0d31ade04846d08cd5012a36d4003809100020fe46dc805107f60822090c12119a9000e04880030d1d048604880951b6a001c2a58bb7005a35ec329804f042610842d89154812b2edc0f381211b9a079c0d487c119aa44241fa8db900a20fa4048900d1ade1cbc04a85b11f89079e88481e387fa1f0400041a98f8244241fe80010f8233548068d6f042600b46bd4095847a)))) (q (q (ReplayFast.packedGroup 6 0xeac0bd80b082330acc22540fb8db60ec2034c06921fa02ac05183cb1eba442420083fd07ea010c2b380010c5218e42a980dd01aa09a412482270232145407d840907160b0413a843902ae0d2a0c5cd831ad608f46e441619cca3c2c703925b1a39046631491bc81f7082420480fb244a17ec2419059215a0a4a034c7a1221100f60218118805f00bc0f38d92805f3f546b080691b3e1b94661803d0b9e0eec0c5802f1b2208ec0f68d7c80d310c40348cc307e205847ea8d6082c3330c1dd802f1b22090423b829f000501a601e85cf0d2d00f6034803d1b3e3f540c5403d807a35f403484311faa358401a816119860fc424f92330ada084c2068d7082c300f46be8fd51ac200d42188069012e00dc06d90b900b636540ff83eb05ba17342b6856f02c2365c8a98bb30fce4ad40e94069807a35f404b83bb00d2367c7ea8d61048236440178cc3006e036c06c9163093901a6372803d065235f201ec3bb1faa358401e823d0476367c6c886e5005e330a01ecfd51ac200d41dd818b1b3e10c41ba80690079062e6b083bb0dca330c1f8818b0b9a000401786310919062e1dd8421084610bc6cb8d9d0af2327412785de80d318c46cd402f83ca06846be81a903ae364c01780691b3e062c11e87550e0e07e4218803c80d306c40d48069000209bc343835c834306c40d481d71b2600bc3538d71042607940d08d9f0b321084943907703eb0cdc00441e587e2364a0d0c1d71b26062c3aa8707086206820d8cd930a9600bc03485cf0bb600746cf83f1200610c43a78789046a1a9c6be41a980d20a7a0d0cd611b260d3c83b823d02c235f20c5c543077e10840c583c307fa366a0c5c4311b2500f66b0823d0006152400485df06ba00f413d8d96807b18042ef81b10079058615d8009052a0cdc88c8097105614cc0f282910f52147400881230942190a0a3c601000504ce31283730c0a07d207cc1a9076900ce12b83f1006501ae2b08065028d019e2ee85d70ac605cc0058307086e019c2b485db061e1a4c020863104d20c3c0058693060e0424282806b0112043c1c3817f06aa045c14681a10a26017407c8301078e148415d808b152a186c09984d681f30d5418781611d6a12bc30d871b14b21184490406b8212043c187806b0b061e741014067861e043c00585dd0bae05cc1838563021214140c58067034215a43498631050a0c0407c42858ad20c3c00586930ac6043c2ee85d702e60c1c08485050316068414282870b02153417241a1919a2e6c03581a70669019e0c5800b060e158c2eb85dd02e60424282810f061e09a403388cd173601ac1e740678ad20c3c0c585630bae17740b98109021e019c353805d04d21774957811d09e206841f040678ad2002c34983070ac6141403382e58bca12fa0c5c5d700160c1c0b984370ac6043c187818b05ca1fdc8c3834085cb002c1878569011200720c5c00b0ad201fc2eb800b060e10dc2ee81090316410c1d24173801615a404485d70d520982087c01700160c1c08783b30c2e05fa087c3830bb6043a00bc017023e024c187856704d209cc12480db044e0004279862704c214548ed9117009a05fa00bc30f04e605cc1c180db0002130c0bf8627001a005a0b9c11f01261b242f3868f0832184438691190bd9047e08f80ab0b51047e285809301561b243448307094609ca07cc2e521ea0b8a026c173014e02840dc84a0802f0eac091814a801b003400b804d0679033e4b689d501f20f4408f830f142203a45138471142e31341cb891b019e288c87c8399064e080411940cf87a2284407483971236033c51340f9872e246c1e88a27142211c450b80f901d10e5e1e88475144d047e2168a1112da0f4451380e908ea19a409f891b01f312f451189d5019f047c36180cf06461d0462680f913f608cc1cb83cd04024ab2216c3d1144e11d40aa891a87a3002c48d856908e6285a197c4a308c90b362c784de807700ec00042b9890645d47e441e189022a5c0f080190246180c186426d9ad2126c72042579e660fbc69f42318a0a138423e850683e70f4419740e9859a149a05fc0bf01d1079612b8230831300642294093812619bc34180810312168c24381e48313024c3378137012618140c4826d0156476a049c60503e6024c338813683e709a40c4c249044e07d2049c6310d92024c216850b2026193404b8fb1057212d4000415581b60002049c633012605dc0b6829f01b60a82049c0931f7218cc14f40938c660a7c0aa80db0126142c0c483348127036c7d880930669055631980810c0a439c88c809703ea14ac324815503e600042858fb0840b0c9c10285ec86e719ec338810883ab07541b944938c9a420a20cc64d23690fee252820c86e306041b842a79e1a381c1538eba877b0ef41fd82e91b850ed6126800b1cd106661b581988683145c1c540f781ee0eda184c1b503450b26078803f1ef61e2c0b681770296088409480fc83d713441da41b38d520d041844149818e05220b0c16102fd04b606d8023061e029c050812d036606e45cd41b38156122c23682c8825b0c3c00080a1014e02ac06a8023038207ac8b08181030e145c35384a5037206cc0968731073e12b407a855b084e10647ea84b905ce0e0c1be900b02a907ae18780010142029c05580d5038207ac2ab84bb073e14dc249863105d5) (q (ReplayFast.packedGroup 6 0x139c068810f027a02dc0a683c304aa15ac00586ab0b8e44e4834925f0132439423e84bf0616036c79781348133070412a80c70ad612ac28c8099010d02de0a682550ad60704063800b1eea03d409f9191255a1a8c2e383a9016e12ac28c80998256026205bc53b256a1b3c05b413f89621fc492f413d821e002c09e84fd08d204fa09ec4f9019d043e068825509ce0c1c23f85bf021e192c36590a5082a04f40da8367034504f636585db0d11043e087847308de04d627b8b4a821f043c27d846912ad043e27b895e81a3043c00580d108d211c4376410f81a211a423984e912b5034606884e9168d0346237846d09d6254c0058b52818b1dec3bc86e90c8e04d40c8816280ef06c49498a54809f053c4e4804f139626cc0df8077019e25bc3c887430f1e263c2c782bf059901de02789cb136605bc03b821b1366013c4e5814f139242fc39f8719131e163c1224077829e272402789cb021e053c4e48077037e26cc02789cb029e27243fd80c5132e11d448881c1014e0284063898f06d6063c26389af0e7e0bb43c281b9212a271c1a4865706fa061c19040c581a2172c1ad80c50382029c050806b2559043e2c7898e818b053c356407788c62712027c0770126043c364804f070626cc6bc89c709d2313203bc98f019e41144d9404f809e267c4c7897b03b226cc134813d06c6031419386170d92053c03b80cf01261d946bc85cb08ae3b3c20e40c5808237f203bc98f133e26cc1b1814f13921b1409e83a30e8a1cec3b285cb08ae1b8c203863f0c96092c4e3404f80820d340a789c913661b1409e83a30e7e1c643a0870b04e6034c4cf898f12f607643fd80db048649e410d85890b1603140aa90ff19b237fc1f88077009e0862062c26904e60c9c36481330c2e03142f6820509920bf41d580e4818b037406286ab04ba445c02683850a7a47920b7c36b131d053e00589110ad211cc4dd412384aa4ab423f41199f4a0cea07fd14f058e0c4a078c57f0b0607f2077c56503450396152838e81b3313459c4099830e05ec0b8803d01b21144262851709620fb404c40d9807a168404cc09904e609a406a83ab068e461c132403d8016088c15480990016419c316803d0779035e30b833c80e3106c25f80fe80bf437c296807117c6017c0b740758aaa129c1fc8be307be006480d85f725621192025c1d7061e01d4077804b0bb6111c000863504de18c4346404b81de10840eb8075042e34bc06b811901b2053c69181d71a620acc24d804b01ca022c1f4848f1a5a179c0718d2901e2064a08cc1d70231035e10b8d2f03ae01d40a785cf01ae34c415981190309035e0eb85d70bba085c69780ef084201d40a78d23006a155c04083090ada035c08c812281af0a5406b40ef842e036410b81d700ea0c3c0a78d31056603bc2ed81cd23b60982077c1310aae01740eb8d2f01de173c005818503ee02d20c2cd23086200d40eb804b06ea1f243b18cfc81df34bc0988d2303ae03bc1f481190862012a077c1d70bce038c077840d016903be6978d3103ae061417180ef091e34a40c981dd892a34b20c9c1f90dfa1d5c0fd84851a4e1304215840b081a33f20c2cd31092a123c696835f1a51053e0a7830f21fe00020a7c14f061e0a7a0a7cd31056601a421d84450886196469382f91a5e34b43308b15089a34941fa90b68247075c0f4804b0b9e116a08cc6a70169039624a80e19a6203663188d2a81730d6c907405b8b2a11c4503403b82aa002c339844723b61192001c2af055a000a01bc0e51a3600dc5f28eec806f039468d80db04e6175c2ee85cf01ca346c01d8e05006a02e4783854307760dec06d803700b63bd41f590030e9e1e2411a8e91012e07fc07082411dbe036425b40e1a0061d3c3c485cf01ca346c06d830705ba053c1da856d1df6159488c9031083e17cc3f240b981ca1b9468d405988823f62014c27d062202e2004c02900c216740d381970aae074402c906d041a170409583030232002480685dd01c218c42ef40098aae0464038806100b20834180859d0052002408e81230c620b9c00581f28247155c0308059041a0c0c2ee81190256065c2ce906d0b8200a401781a703a20ff407086311e05046602c800b0b3a065c0cf8497000101662ce829900b218d4030906d04ba119202cd29f00c201643d2900d02560c0c836825d0c6e18c42ce8029005e069c0cb855703a20384781405980c20f4c2ab807100520024030859d033e074431881190e360974106826102460c041738185010a016438e418595562a94233892f050643fc19f813915450466030906c80b3052c0d2402980c241b412e8557041a01642ce80010e220464130863500e203ac0e8871b007e03b40148099089207741cd82f2823301842ab820d025601642ce80010ad212fa038c3f9095d00262ab8061041a0c0483682950b3a097406b807100820022038c29500c241b412e80d700e2155c10683010b3a069c0cb8faf0922044c75a8e0b008e06140c98495054d01c62ab8061041a0c04091812b20da0a542ce81a7032e075c12e80d71d6a00248288491008e01c493d40d78aae074406b4071852a3ebc3188071071a046414740718c6e147a037c94f00e201bc4bd41d38226022a0d8c61b12e506a606d8496834302840dc851681ef0a5407b82ba82af352c2268d448163) (ReplayFast.packedGroup 6 0x640cc824c80331bec1d040118f8200cc6bb80110aae01742f083bd003e18e401382ff215a00d412e84dd03c2006426684550561009e31c85e1202a1e9412e8019006a185428f401f8bba175c3148034802303246b281371eb617841de80650ac242ec7f78f730f6e0bf4336820b00ba009c00585dd03de133c0e48011010e4284120806c8023007c00883bd00160f9c0ba80ac804f18e42b0805d04160bf403287b71ee63fbc6b281d10bc20ef408484cf0256009c1f384c902ea1442013c66d004e037403b40278bc20ef41a184f307aa195401381c10e39009e0138389214100d62f083bd08260424267836c806703fc1098033006a18ec3e08d38806b00cc0f885df006e0d7400381890322026c2eb85dd0106037a019c0ff042607c401a83e900661f9c6a84033a53e11e403a8151006500d607f8039042600d431d86971aa100d610985d70bba00d43e08d50806b04dc01a82e9042607c494f8479082601d40ab849b19a6334466484312006153c02985a50e96113436883ad1995055e01a8d451ab635642a780530862400c2d2874b02ae1b441d6403981fe07c401785df006e001c0c4849b00ea00742eb85dd0bb6063c01c8ef9010610c41ce85a5089a3bfa07fc0ff0c76032207fd04d005d0226003801d001617d404482110192100c041816301fe1d1a0b1c2e902c603fc7224163a51a03fe2eb85dd01bf147c0e484a901fd03261368e208113001c00e8089080635da044c0df0039001e2fa8193000e02240c387e70192058c1088ced093632fa064c187019210d20c3c217042a375a064c0c9042233e2044c5f50326001c01781890112061a003c007005e063c24d8190832745d424188cc800f17d400382e70971001e15c8483000e12f42f74191806e100c04d418f806e0c742018d20831300bc06d81878136126c1bf413b869a04ec3d34185870a19dc0c2853d0a6a47920c2c22f04e9060e87a820882fb0c7c017417b83d612120b9c489071905c62a8811282df0bdc0c482f0828f002c034808682170b3c09f40e78016039a082c105028d01b60368a3481df004c7af407f84b2148a02bce651e160a8c703405582e218cc318800b0bb617742eb8307036a01fc077816f000205cc02a85850a1e1f4413440558016071c2248fa300ae015408541738c6218cc000800b033905be0b7807f801618cc03f41718c6218cc14c416f8c66078a060c23d018104a6005812882c7032466e415580ce00220a9c00b060e0cba092c125041102e62aa800b04d202e419a415189360eba0a7c36f013905061918016826f176c09b8272827f004c089413d88e20d4209dc2770c9a046a09bc1370016003c0e585ec826f00c42e44129860e05cc1d94115827a0002086cb031031042e29090b881ff133c0f7402d805a3c3a00bc27314f2005c08589d8802f03fc00b8a930a06291a085d045148d03fe07f8fd10e8a1dfc54484f5208103fe055859313b103f6253922317c503ae00583070c5210da065c0130e2900e63f380390802100c7ad4039807208e47e040c9997a126c6734031806218cc01883c90ee230540648031001618ec3438229015631a41de40c9806218cc018800b079216b4018800b0792020411491f7022900c601880c90076032c05e808104b6169c08a40cb819200c4040803b0cf219bc1e2813720520052018c0fd019200ec005805920b21a0c60a838101d6405c33a867d01b6003c06e80d50196099c903848104a248947aa9261034a00c4054815281fb032434180eb202e00ec60a8385002e0d72075c0c90402036c2b382610d52138a064c2bd0016036c9188260813b2b2c2fe809d15ba13d4626409d9596264c04e85eb18990276064834d013a13a457180eb0d92024c6bc40c995961b1c4c981bd074e1d143bf80c922762b8a064cacb2066027406480eb89ee2b92064d0610156134a04ec07d09f22b2c819809d189902960558358813b2b2c0948aab0b2a0a5c04e819f13260c641a28ab4813b467455a8317148d021e12e81b704e5018e1f98f2108463c62014c46f08da08dc48f4013805218ec0c0816d02ee00fc3148087013a05dc0b681a9005218ec0c1803f0026069c0758491064a01a4031840501c604ea009c629007e02740bb816d005218ec0c180fd014a004c0bb816d01fa0604040803f021610f41108270814b14b42b390212556105a043c2730102021c1c8409d82ee00fc16b8093013a18942488013864e01740094029807e00a41ff863b030615a49558633082d00a6005816d02ee0a8431d82d7014a176c1b8800b1faa0604040803f01fe032401483148193002c926813e814b042c16b816d02ee00fc16181810102060c052810d062a1294064413f827e01a4202413f95ae0b4c22e40c98bb601a422483db019209a205fc0bf047e084c83b40c98b820322006c00d043d04a61b2836300f900c6094803082571a7c0954087832e021a001c003056d04f62b487e6802f002c00b401b8032006a09ac0a1073d04ae3558150810f069c043410f8a5a0f5a068c17d028102de0fa82ba8133103c17c40718b9209bc31384d8800b043c00580d104aa139c09e814d038202dc04c92ad0256001493488eb0a022372002c1c1000a0f0c2b580c70016052425f83e50a3243bc0a580eb01b60c14038412b8a5a14ec11884c48133))) (q (q (ReplayFast.packedGroup 6 0xa34313856723ba145400f812d015600a451f401f8b6e0ccc37a803f03a9003e00780db0002002c8f8809100b1003e0078fd50016003400180db003e00ec130863f00621d2406580f9166606ec166869900e61cb201dd1fd003e002c3a48255166602ac0b286f6803f003c005800d01b60004318803101f202cc12a8b33003e445c100850b20a2021a00fc0db000218dc318800d0c263f54313800304c213242cd801f0ccd00c606d80010016130c033400f8016003c018803b099602ca01dc03b001e002c027805b08e2027202dc03b0062002c1b584cb1665013e005812700f20dac0558b3c807700c4007800b001a000c06d80331db23b8c1f780af06ae163c06c40318016036c0488000801f002c06d80010c6e189c071800d0c6218443d3864b0c9a003c046855501fa16ec02d81c10d160bec1f1841d048d003e06d80010c62003400587a70c9a18440018123255a1a2c59980752065003606d8001001609bc01d800e8007036c00086310016139c027834d0006003401883f70a820162006c04f01b60004318834d09ce1a44038800300fe0214040800d00ca0952006c04f01b60004318834d09ce1a44038800300fe021405480a30c4e01b4006805e810b002c00b8e2f08c60b4203fc00b015604b40c64071800601fc096807080ff036c0008631009e0d3427386911faa01b40ac82690c4e18dc1718af700fd000e027834d09ce036c00086310016000c03a808504de193434640858006013c1a68fd501b60004318826b00d901d61a680db000218c4005805b02b200c423d4003809e0d3406d80010c6e189c0018fd509ce18c400580ab21fe01d404280310d1d02161a68691065a09fa03ac0a10156124c07382f5065a2c4456f82e3050214bc04240039faa0d3404080db000218c414a80031ece030c01f8075215e456c145865105b60982027c04f09ce032406b82e10146033c0f1844901b6000431880d10c6e1862068c04f01a1035e06d800101920fe495680cf09ce18c488b80d182ce178a064c0db0002002c06440cf81b6000400580310193130c03380f8809f139c06d8001001e035402780710016005c0c680ab219a02b406e80a50016063405180a901ba026a038c0db000201c4058c3f9099501c606580db0002002c3138539014602a4055801709ce18c40698071019204f488b82790d4a02c40068f728197002c0908e28819311c452a407181b6000431b80a901563f54318829501ca0f62027c04f09ce01c2058c35b04d101c606a80dd01b6000431b8fd50c62442425f8173059203441ae8f55011101862ab80d51faa04d409680ab014e01840588084805b00b4705404f9faa078c03884e701b6008c02780ab0146112406480cb1d0e1a0404240c983c63f54038804f014602ac01180db019200cc065c4e701b6000431884bd0c4e18dc2b3876904ea04bc26d838a8193078c7ea8071009e02ac06d80010c62032417982e88193085c05580db0002078c7ea84e70c620bcc3a3407189ce036c219842f065a073c69e404f804603740f18fd509ce036c000863100ca013c0508071097a189c31b85670a1a05cc14d835c80e3036c00083f91faa18c412981ff0e360534042825f05be060418e8499005d013e0118065009e037406a80a5019d019627380db000218c4096860b0465003e318800b0062003c038806504dd02f6866836914e902b6005801708c625f2052c103009200ba04dc2690492089c005854703be212406b40798016029202fc05f015901660058059255a1d22033c00b01c6024439e405f86460c5c15a848a800b00143ea40598016034c35292ad06462cca026c0d5014e01340d087868097012c1c64055809210e42ef404781b6011c9258051089d012e07685de806f00dc1ae85df01ea05ea023c0db01a63a342af825e808b036c3e3809a808706ac0774033808600cc66d805503060102021c03319b6011402a81310066403466d40338086348c0258d2f0862011c68986331a6207740218d23009634bc21880471a2618cc698849b0065012e0218d23026e176c689804708460164693404781c2012c0218d23056641dc24a848f09361f246958d2d1a52017c045404383ae010c60a8d2f00ce01e404b80551a6203248a784431a5a02f402380cb1a25032687e805500d234c422180ab1a5a030c05ec4990115019e02180551a621d642a28443087634b469386610b3e1e3438385ff0f0201a404587110a621422023c047061e019c02a817080cf011c3ac806720c502be0578b370d32164c27b8a1d000a047c5aa40af9382050459b4093817a28741878b371fa21d143bf80af01262c141c189c105aa2d52049c0bd143a0c3c59b8fd10e8a1dfc057834d026e27042ac82d522762d540028b530d92024c30940bd861e13e434c40af81922d540578137061e182405e40c9861e13dc34c40af815e287458289c10c6603245aa80130209032609b830f017b1a442738698815f2c140a78b05020e056c0e9407f80fe109a056c00b0a8e08ac245831b0655026e04d8ef0810f002c3a4808702fa1b6204dc0db01a6347c8b78e66810f002c08040838d92061415240758736044a036c13b023501960bc80bd010207142ab85ec80a716ac02a86908073442c7094035802602ba019c0ed0115009e00982f2803f0ff408c84648033) (ReplayFast.packedGroup 6 0x3410483b722120b148bc853f0016023a004c00304d21704000859d000a0024006c0010aae177400d816e801300043198209001100160098005005900260008fd50c660c3c09f83b714aa4424008400380060024006802a8013000c00480010252175c0758386801300047ea8633000601a41678008801b09a401e845680170b1421483f108b9000e000801b000218a42b186cd0252175c0f78003064e002c2ae800f001a00fc0098f7f0041003e1658f9c801b00043198fd5247213b4018400b801e18cc7ea87cb0e060c340cf8197034e0094021845901ee00c2001c0010c5207bc2eb86cd0c663f5409480690006002c2fb84d5002600bc0ed4003800218cc03483250bae18a436685330aba003412a8003006a004c092400d80021574078863300d20c9414a8fd50252176c21080b908be3cbc00b801909ca02fc05a4003800218cc09485db003e08940198453005208240018062800304a42ed80010ad2158c31880270c4e175c23280151faa003c00e805d004601a417582e70f9616047c4825523060032011c0150ad200da006c1291faa008c17986310f4a16442db82bb00720e3c006401f8512007c2358144806f158c02087e7022a1b342eb81530212045c1c3800f00660aec01b810c804314a401040358ad20dda013c027253e007431382f3007e155c0bb816d02aa0fec21284a503a9000e00180348033000c00c4039800601da01bc003036100c600181f2805f000c04a4021804212ca016c003072900ae00182ee8053000c037402380062e8a00fc00306a5006e0108392802f000c1264015804210da007c0210a09002e0108286800f000c13940058386000e00b8421000a0704001800b000e029c05080d511ce09548fe84cb00d617b4123801f01e23db40124007802e10840028003061e002c0098fd5000e003c00d818c801f005c210800f01020052007c01708420014001800b1faa029c00980a1075609a4124822703720054193800f031900862c68268803f00141ee8148802f000c31d80050156005c0028003061e002c1e180131faa14e43198010802f005c0558004802f000c31d8003000a3f54009801700160634187801b8c6643f400840178c1a005600281c10142000c00980a7018e09a48fe84570e36006c035814b009a0d6c07983270bd20df41e04005800a000c09b80dd01aa09a40118015064e185c00b838f0266020a00bc003002a04fc13480051faa04dc319863b00da0d8416c803908ae005c22184fe802f002c1bc81d905c100560018fd5000a0bcc007c30f0c6618ec0348010800b0014107800b002e11b40028003061e313453940058016005c001830f001e001471780ad219a00541348249044e154c081808b231605743a286f302d2139c0998005015a002c00b90cd001e040c2a98e2f00063f54051813704f213e40c5401588c602f2002c00f003e09a422b843f082209a422b82d901ba002c00b82f3000a0ee4063810f24fe10e400a8266803f031c8fe8f70801f25ac007800b00060c3c53d83311fa21d143bf821d0a35003e32d821d0cb6002c00b802108da003c00f40218016005c001830f0b1e3152007c00b002e003c4b5865b01f6118c04b86bd0042274453a819b01aa027c2078a768043000c1878c4c800b11c4002400f801e09a200fc003061e050a007c65b01f6002c00b846d08c61af432d8003061e050c62689d114ea1bc41ad809914ed003608d803280130c3c00840078c76000a002c0030016024c001830f001600143a48b3303761b1491a87450efe118c12a80ab207a2862002c003061e11b400380ab0009001e361800b000e2cf4507800d09de002459a400d800626c4507896b061e146c08180c4800f11b4001830f000a000c18780070b2601f2003c003061e001c62680098176000c09b84e720b61fd4029400780060c3c7e887450efe1a14001830f1fa21d143798369005626fc27c900480073f5400780db00020fe403d80070a4a154c001855703a2001c29280db01aa02ac06e80010c62002417582e701e60444252833901b600041c586270a29002600181d1000e149406e80d501b63d540bf8261050606ca001c0070a4a028c05480d501ba026c00380db0002003c0f180030c6218840768088800f002c003818d005200240d680070016063401480090eca0374006801f01aa018405280e88013003400781e302720024010402981b60cfc90182608013036c00781e3000218c404b8189001e0fa4006800301b6000431880d301da057c1558160800f037400680d5001e0fa400180db084202ac05480290012001c0d780ed052a1a9c02b8d1c8013007c06d80010c62003400781e30b7a0fe41f480d304be113c02885d4800f00a405680db01aa02ac06e800f03c60004318800b0c4e18dc25e80370096001c1ae805506860a7400484d104c500a606a80ab01ba029406d80d50156037400780010092078c31880290a6600da014c0db001a007c06a80ab01ba003c0008049005e078c3188029005a126c1164021803e036c000800f07f2078c1f4800d0042081c06080468053002c88c80b702d606544ff402181b60004318800d001e078c2de8e610089007e00f802100fa037406a8029014a0332014c0db000202c400740218156036c000800f07f2132c170401f801e036c00086310042)) (q (ReplayFast.packedGroup 1 0xf42a6400984d2000400280030c663f54187811d0056042c0a38010800b000c004800521764922002c0090002000c2ce86331faa04a42ed85c1000a) (ReplayFast.packedGroup 0 0x1c3e08569000218ec00280030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25911 : (runProg 6 (evenMask 217) (s25911,get4 s25911 0) p25911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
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
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h40 h42 h44 h48 h70 h76 h84 h86 h88 h96 h104 h106 h114 h116 h124
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s25911 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4092 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,Z5114,Z940,Z940⟩,⟨(R u116 Z1860 116),Z6300,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u42 Z2984 42),Z7229,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4332,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1262,(R Z5274 u84 84),Z1262,Z1262⟩,⟨(R Z2131 u106 106),Z6580,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3220,Z7375,Z3220,Z3220⟩⟩,⟨⟨Z471,Z4648,Z471,Z471⟩,⟨Z1381,Z5543,Z1381,Z1381⟩,⟨(R u42 Z2365 42),Z6784,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3491,Z7674,Z3491,Z3491⟩⟩,⟨⟨(R u70 Z714 70),(R (R Z4934 u76 76) u84 84),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1536,Z6028,Z1536,Z1536⟩,⟨(R u113 Z2743 113),(R Z7077 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4178,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1027,Z5157,Z1027,Z1027⟩,⟨Z1924,Z6408,Z1924,Z1924⟩,⟨(R u124 (R u116 Z3099 116) 124),(R Z7252 u44 44),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨(R u70 Z275 70),Z4412,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1294,(R Z5330 u86 86),Z1294,Z1294⟩,⟨(R (R Z2211 u44 44) u47 47),Z6668,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u127 Z3249 127),Z7440,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4770 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1408,(R Z5605 u96 96),Z1408,Z1408⟩,⟨(R u49 Z2511 49),Z6828,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3540,Z7710,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z748 79),(R Z4976 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1627 u24 24),Z6136,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2779,Z7117,Z2779,Z2779⟩,Z3868⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4224 u84 84),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1094,(R (R Z5200 u84 84) u86 86),Z1094,Z1094⟩,⟨(R u70 Z1960 70),Z6462,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u63 Z3127 63),(R Z7286 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4502,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1315,(R Z5362 u86 86),Z1315,Z1315⟩,⟨Z2295,Z6733,Z2295,Z2295⟩,⟨(R u63 Z3268 63),Z7586,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4818,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1492,(R Z5729 u96 96),Z1492,Z1492⟩,⟨(R u49 Z2546 49),(R Z6851 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3616,(R Z7761 u44 44),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z786 79),(R Z5018 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1751,Z6184,Z1751,Z1751⟩,⟨(R u127 Z2841 127),Z7162,(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4274 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1171,(R Z5235 u84 84),Z1171,Z1171⟩,⟨(R u40 Z2037 40),Z6526,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z3194,Z7337,Z3194,Z3194⟩⟩,⟨⟨(R u1 Z414 1),Z4558,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1335,(R Z5394 u86 86),Z1335,Z1335⟩,⟨Z2344,(R Z6759 u44 44),Z2344,Z2344⟩,⟨Z3359,Z7639,Z3359,Z3359⟩⟩,⟨⟨(R Z692 u6 6),Z4880,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1510,Z5836,Z1510,Z1510⟩,⟨(R u113 Z2636 113),Z7041,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3690⟩,⟨⟨Z886,(R Z5076 u86 86),Z886,Z886⟩,⟨Z1813,Z6234,Z1813,Z1813⟩,⟨(R u49 Z2920 49),Z7187,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4050 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4120 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z965 u84 84),Z5129,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1894,Z6314,Z1894,Z1894⟩,⟨(R u124 Z3004 124),Z7236,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4348,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1274,(R Z5282 u84 84),Z1274,Z1274⟩,⟨(R u42 Z2141 42),Z6608,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3224,Z7422,Z3224,Z3224⟩⟩,⟨⟨Z480,Z4726,Z480,Z480⟩,⟨Z1390,Z5551,Z1390,Z1390⟩,⟨Z2384,Z6791,Z2384,Z2384⟩,⟨Z3498,(R Z7681 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z720,(R (R Z4940 u76 76) u86 86),Z720,Z720⟩,⟨(R Z1549 u96 96),Z6108,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2753,Z7096,Z2753,Z2753⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4192 u84 84) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1045,Z5164,Z1045,Z1045⟩,⟨Z1929,Z6428,Z1929,Z1929⟩,⟨(R u124 (R u116 Z3106 116) 124),Z7259,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R u70 Z286 70),(R Z4428 u96 96),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1298,(R Z5335 u86 86),Z1298,Z1298⟩,⟨Z2218,(R Z6676 u44 44),Z2218,Z2218⟩,⟨(R u127 Z3253 127),Z7451,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4775 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,(R Z5662 u96 96),Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z6833,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3561,(R Z7726 u44 44),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z752 79),(R Z4982 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1631 u24 24),Z6148,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2793,(R Z7123 u44 44),Z2793,Z2793⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4242 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R (R Z5207 u84 84) u86 86),Z1129,Z1129⟩,⟨(R Z1971 u104 104),(R Z6476 u44 44),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z3152 127),Z7295,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4520 u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1322,(R (R Z5368 u86 86) u96 96),Z1322,Z1322⟩,⟨(R Z2319 u47 47),Z6739,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7604,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4849 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1497,Z5758,Z1497,Z1497⟩,⟨(R u49 Z2550 49),Z6861,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3620,Z7768,Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5026 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1762 u106 106) u114 114),Z6192,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u127 Z2850 127),Z7168,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4000⟩⟩,⟨⟨⟨Z141,(R Z4284 u86 86),Z141,Z141⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5239 u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z6538,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z3200,Z7342,Z3200,Z3200⟩⟩,⟨⟨(R u1 Z426 1),Z4580,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1339,Z5419,Z1339,Z1339⟩,⟨(R u48 (R u42 Z2349 42) 48),Z6764,(R u48 (R u42 Z2349 42) 48),(R u48 (R u42 Z2349 42) 48)⟩,⟨Z3434,Z7644,Z3434,Z3434⟩⟩,⟨⟨(R Z696 u6 6),(R Z4907 u76 76),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1514,Z5964,Z1514,Z1514⟩,⟨(R u124 (R u116 Z2690 116) 124),(R Z7048 u44 44),(R u124 (R u116 Z2690 116) 124),(R u124 (R u116 Z2690 116) 124)⟩,Z3716⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z5080 u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1818,Z6254,Z1818,Z1818⟩,⟨(R u49 Z2932 49),(R Z7197 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4060 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4127 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,(R Z5139 u96 96),Z972,Z972⟩,⟨Z1900,(R Z6330 u44 44),Z1900,Z1900⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7240,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4366,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1286,(R Z5291 u84 84),Z1286,Z1286⟩,⟨(R u42 Z2145 42),Z6622,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3228,(R Z7429 u44 44),Z3228,Z3228⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4742 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1395,Z5558,Z1395,Z1395⟩,⟨(R (R Z2397 u106 106) u112 112),Z6817,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3521,Z7688,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4944 u76 76) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1553,Z6120,Z1553,Z1553⟩,⟨Z2769,Z7107,Z2769,Z2769⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4204 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1070 u86 86),Z5186,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1936 40),Z6436,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u124 (R u116 Z3111 116) 124),(R Z7267 u44 44),(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z4460,(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1302,(R (R Z5341 u86 86) u96 96),Z1302,Z1302⟩,⟨Z2230,(R Z6688 u44 44),Z2230,Z2230⟩,⟨(R u127 Z3257 127),(R Z7481 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z576,(R Z4789 u86 86),Z576,Z576⟩,⟨Z1465,(R Z5708 u96 96),Z1465,Z1465⟩,⟨(R u113 Z2533 113),Z6838,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3589,Z7739,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5002 u76 76) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6156,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2804 u86 86) u114 114),(R Z7132 u44 44),(R (R Z2804 u86 86) u114 114),(R (R Z2804 u86 86) u114 114)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4254 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),(R Z5223 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2016,Z6494,Z2016,Z2016⟩,⟨(R u127 Z3163 127),Z7299,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4534 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1327,(R Z5374 u86 86),Z1327,Z1327⟩,⟨Z2328,Z6744,Z2328,Z2328⟩,⟨Z3318,(R Z7626 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z657 79),Z4860,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1502,Z5767,Z1502,Z1502⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6873,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3637,(R Z7835 u44 44),Z3637,Z3637⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5062 u84 84) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1788,Z6212,Z1788,Z1788⟩,⟨(R (R Z2881 u24 24) u52 52),Z7175,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z4010⟩⟩,⟨⟨⟨Z160,(R Z4302 u86 86),Z160,Z160⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5258 u84 84) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z6550 u44 44),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z3210,Z7351,Z3210,Z3210⟩⟩,⟨⟨(R u65 Z441 65),Z4610,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,Z5509,Z1355,Z1355⟩,⟨(R u42 Z2355 42),Z6771,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3452,Z7650,Z3452,Z3452⟩⟩,⟨⟨(R u70 Z705 70),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1518,Z5986,Z1518,Z1518⟩,⟨(R u49 Z2707 49),Z7056,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3735⟩,⟨⟨Z917,(R Z5087 u86 86),Z917,Z917⟩,⟨(R u40 Z1831 40),Z6272,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2947 113),Z7216,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4146 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z992 u24 24) u52 52),Z5149,(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1919,Z6342,Z1919,Z1919⟩,⟨(R u127 Z3057 127),Z7247,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4384,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1290,(R Z5317 u86 86),Z1290,Z1290⟩,⟨(R u42 Z2155 42),(R Z6654 u44 44),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u63 Z3237 63),Z7434,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4757 u96 96),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1400,Z5597,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6821,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3528,Z7695,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z744 79),(R Z4966 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6128,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2775,Z7112,Z2775,Z2775⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4214 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,(R (R Z5196 u84 84) u86 86),Z1075,Z1075⟩,⟨Z1956,Z6448,Z1956,Z1956⟩,⟨(R u124 (R u116 Z3115 116) 124),Z7279,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨Z300,Z4476,Z300,Z300⟩,⟨Z1306,(R Z5353 u86 86),Z1306,Z1306⟩,⟨Z2240,Z6710,Z2240,Z2240⟩,⟨(R u127 Z3261 127),(R Z7573 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4813,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1479,(R Z5716 u96 96),Z1479,Z1479⟩,⟨(R u113 Z2537 113),(R Z6843 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3602,Z7755,Z3602,Z3602⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z5011 u76 76) u96 96),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6168,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2826 63),Z7144,(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z3931 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4266 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1159 88),(R Z5227 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2028 u104 104),(R Z6514 u44 44),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3175,Z7321,Z3175,Z3175⟩⟩,⟨⟨(R u70 Z390 70),(R Z4550 u96 96),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1331,(R Z5382 u86 86),Z1331,Z1331⟩,⟨Z2340,Z6752,Z2340,Z2340⟩,⟨Z3325,Z7634,Z3325,Z3325⟩⟩,⟨⟨Z669,Z4868,Z669,Z669⟩,⟨Z1506,Z5795,Z1506,Z1506⟩,⟨(R u113 Z2632 113),Z6880,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3644,(R Z7845 u44 44),Z3644,Z3644⟩⟩,⟨⟨Z875,(R Z5070 u84 84),Z875,Z875⟩,⟨Z1798,Z6220,Z1798,Z1798⟩,⟨(R u116 Z2896 116),Z7179,(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z4032⟩⟩,⟨⟨⟨Z164,Z4320,Z164,Z164⟩,⟨Z1256,(R (R Z5265 u84 84) u96 96),Z1256,Z1256⟩,⟨Z2083,Z6562,Z2083,Z2083⟩,⟨Z3214,(R Z7357 u44 44),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z450 65),Z4632,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,(R Z5532 u96 96),Z1370,Z1370⟩,⟨(R u48 (R u42 Z2361 42) 48),Z6778,(R u48 (R u42 Z2361 42) 48),(R u48 (R u42 Z2361 42) 48)⟩,⟨Z3462,Z7659,Z3462,Z3462⟩⟩,⟨⟨Z710,(R (R Z4927 u76 76) u84 84),Z710,Z710⟩,⟨Z1522,Z6008,Z1522,Z1522⟩,⟨(R u113 Z2732 113),(R Z7063 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3759⟩,⟨⟨Z926,Z5106,Z926,Z926⟩,⟨(R u116 Z1852 116),Z6280,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2956 113),Z7225,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4084 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4098 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z960,Z5115,Z960,Z960⟩,⟨(R u116 Z1864 116),Z6302,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2987 u60 60),Z7230,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R Z189 u76 76),Z4334,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1264,(R Z5276 u84 84),Z1264,Z1264⟩,⟨(R Z2133 u106 106),(R Z6584 u44 44),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3221,Z7387,Z3221,Z3221⟩⟩,⟨⟨(R u42 Z472 42),Z4684,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1387,Z5546,Z1387,Z1387⟩,⟨(R u42 Z2367 42),Z6785,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3493,Z7677,Z3493,Z3493⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4936 u76 76) u84 84),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1545,Z6102,Z1545,Z1545⟩,⟨(R u113 Z2744 113),Z7078,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4180,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1037,Z5159,Z1037,Z1037⟩,⟨(R u40 Z1925 40),Z6410,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u124 Z3100 124),Z7253,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u70 Z277 70),Z4420,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1295,(R Z5331 u86 86),Z1295,Z1295⟩,⟨(R (R Z2212 u44 44) u47 47),Z6670,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3250 127),Z7442,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4771 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1411,(R Z5653 u96 96),Z1411,Z1411⟩,⟨(R u49 Z2514 49),Z6829,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3553,(R Z7718 u44 44),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z749 79),(R Z4978 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1628 u24 24),Z6138,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2781,Z7118,Z2781,Z2781⟩,Z3873⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4232 u84 84),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1097 u6 6) u24 24),(R (R Z5202 u84 84) u86 86),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨(R u70 Z1968 70),Z6470,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u63 Z3128 63),Z7288,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4510,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1317,(R (R Z5363 u86 86) u96 96),Z1317,Z1317⟩,⟨Z2300,Z6736,Z2300,Z2300⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7587,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4823,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,(R Z5751 u96 96),Z1494,Z1494⟩,⟨(R u49 Z2547 49),Z6854,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3617,(R Z7762 u44 44),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5020 u76 76),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1759 u106 106) u114 114),Z6186,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u127 Z2846 127),(R Z7163 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z3984 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4276 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1174,(R (R Z5236 u84 84) u96 96),Z1174,Z1174⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6530,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z3195,(R Z7338 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z415 1),Z4560,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1336,(R Z5409 u86 86),Z1336,Z1336⟩,⟨Z2345,Z6760,Z2345,Z2345⟩,⟨Z3417,Z7641,Z3417,Z3417⟩⟩,⟨⟨(R Z693 u6 6),Z4882,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1511,Z5958,Z1511,Z1511⟩,⟨(R u124 (R u116 Z2678 116) 124),Z7042,(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,Z3691⟩,⟨⟨Z887,(R (R Z5077 u86 86) u96 96),Z887,Z887⟩,⟨Z1814,Z6242,Z1814,Z1814⟩,⟨(R u49 Z2921 49),Z7190,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4122 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),Z5135,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1896,Z6318,Z1896,Z1896⟩,⟨(R (R Z3016 u106 106) u114 114),Z7237,(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4350,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1282,(R Z5284 u84 84),Z1282,Z1282⟩,⟨(R u42 Z2142 42),(R Z6610 u44 44),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3225,Z7423,Z3225,Z3225⟩⟩,⟨⟨Z491,(R (R Z4734 u76 76) u84 84),Z491,Z491⟩,⟨Z1392,Z5553,Z1392,Z1392⟩,⟨Z2394,Z6792,Z2394,Z2394⟩,⟨Z3510,Z7683,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4941 u76 76) u86 86) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6110,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2766,Z7101,Z2766,Z2766⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4196 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,Z5167,Z1046,Z1046⟩,⟨Z1930,(R Z6430 u44 44),Z1930,Z1930⟩,⟨(R u124 (R u116 Z3108 116) 124),(R Z7260 u44 44),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨(R u70 Z288 70),Z4432,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1299,(R Z5337 u86 86),Z1299,Z1299⟩,⟨Z2219,(R Z6682 u44 44),Z2219,Z2219⟩,⟨(R u127 Z3254 127),Z7452,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4776 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1452,Z5663,Z1452,Z1452⟩,⟨(R u113 Z2530 113),(R Z6834 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3566,Z7728,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z753 79),(R Z4983 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6150 u44 44),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2800 u114 114),Z7126,(R Z2800 u114 114),(R Z2800 u114 114)⟩,Z3880⟩⟩,⟨⟨⟨Z88,(R Z4244 u84 84),Z88,Z88⟩,⟨Z1141,(R (R Z5211 u84 84) u96 96),Z1141,Z1141⟩,⟨Z1977,Z6480,Z1977,Z1977⟩,⟨(R u127 Z3153 127),Z7296,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4522 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1324,(R (R Z5370 u86 86) u96 96),Z1324,Z1324⟩,⟨(R Z2321 u47 47),Z6740,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u127 Z3292 127),Z7611,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4851 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,Z5760,Z1499,Z1499⟩,⟨(R u49 Z2551 49),Z6862,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3632,(R Z7789 u44 44),Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5028 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1763 u106 106) u114 114),Z6194,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u127 Z2852 127),Z7169,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4002⟩⟩,⟨⟨⟨Z155,(R Z4290 u86 86),Z155,Z155⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5244 u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u40 Z2043 40),Z6540,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z3201,Z7343,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z434 65),Z4586,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1340,Z5438,Z1340,Z1340⟩,⟨(R u48 Z2350 48),Z6768,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3437,Z7646,Z3437,Z3437⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4910 u76 76) u96 96),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1515,Z5966,Z1515,Z1515⟩,⟨(R u116 (R (R Z2696 u84 84) u114 114) 116),Z7049,(R u116 (R (R Z2696 u84 84) u114 114) 116),(R u116 (R (R Z2696 u84 84) u114 114) 116)⟩,Z3718⟩,⟨⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z5082 u86 86),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨(R u40 Z1819 40),Z6258,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2940 113),Z7198,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4068 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4130,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,(R Z5145 u96 96),Z973,Z973⟩,⟨Z1901,(R Z6332 u44 44),Z1901,Z1901⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7243 u44 44),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4368,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1287,(R Z5311 u84 84),Z1287,Z1287⟩,⟨(R u42 Z2146 42),Z6624,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3229,Z7430,Z3229,Z3229⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4750 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1396,Z5563,Z1396,Z1396⟩,⟨(R (R Z2400 u106 106) u112 112),Z6818,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3522,Z7689,Z3522,Z3522⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4949 u76 76) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6122,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2771,Z7108,Z2771,Z2771⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4206 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1071 u86 86),(R (R Z5193 u84 84) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1938 40),Z6442,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u124 (R u116 Z3112 116) 124),Z7268,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z4466,(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1303,(R Z5342 u86 86),Z1303,Z1303⟩,⟨Z2236,Z6696,Z2236,Z2236⟩,⟨(R u127 Z3258 127),Z7484,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z579,(R Z4790 u86 86),Z579,Z579⟩,⟨Z1470,(R Z5709 u96 96),Z1470,Z1470⟩,⟨(R u113 Z2534 113),Z6839,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3591,Z7740,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5003 u76 76) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6162,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2805 u86 86) u114 114),Z7133,(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩,Z3903⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4255 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R (R Z5224 u84 84) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2024 u104 104),Z6496,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3164 127),(R Z7302 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z353,(R Z4536 u96 96),Z353,Z353⟩,⟨Z1328,(R Z5377 u86 86),Z1328,Z1328⟩,⟨Z2330,Z6746,Z2330,Z2330⟩,⟨Z3320,Z7629,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z658 79),Z4863,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1503,Z5780,Z1503,Z1503⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6874 u44 44),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3639,(R Z7836 u44 44),Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5063 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1789,(R Z6214 u44 44),Z1789,Z1789⟩,⟨(R u116 Z2886 116),Z7176,(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z4012⟩⟩,⟨⟨⟨Z161,(R Z4310 u86 86),Z161,Z161⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5259 u84 84) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z6552 u44 44),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z3211,Z7353,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z446 65),Z4612,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,(R Z5510 u96 96),Z1356,Z1356⟩,⟨Z2358,(R Z6774 u44 44),Z2358,Z2358⟩,⟨Z3456,Z7651,Z3456,Z3456⟩⟩,⟨⟨(R u70 Z706 70),(R (R Z4923 u76 76) u84 84),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1519,Z5990,Z1519,Z1519⟩,⟨(R u49 Z2719 49),Z7057,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3739⟩,⟨⟨Z922,Z5089,Z922,Z922⟩,⟨Z1846,(R Z6274 u44 44),Z1846,Z1846⟩,⟨(R u113 Z2952 113),Z7217,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4148 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z5152,Z1023,Z1023⟩,⟨Z1920,Z6346,Z1920,Z1920⟩,⟨(R u127 Z3061 127),Z7248,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4390,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1291,(R Z5327 u86 86),Z1291,Z1291⟩,⟨(R u42 Z2156 42),(R Z6656 u44 44),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3238 63),Z7435,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z512,Z4759,Z512,Z512⟩,⟨Z1402,(R Z5598 u96 96),Z1402,Z1402⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z6824 u44 44),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨Z3531,(R Z7700 u44 44),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4968 u76 76) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6130,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2776,(R Z7113 u44 44),Z2776,Z2776⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4216 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1081,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1081,Z1081⟩,⟨(R u70 Z1957 70),Z6452,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u124 (R u116 Z3117 116) 124),Z7282,(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨(R u15 Z308 15),Z4478,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1307,(R Z5354 u86 86),Z1307,Z1307⟩,⟨Z2241,Z6712,Z2241,Z2241⟩,⟨(R u127 Z3263 127),Z7574,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4815 u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1482,(R Z5717 u96 96),Z1482,Z1482⟩,⟨(R u113 Z2538 113),Z6844,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3613,Z7757,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z764 15),(R Z5012 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1712,Z6170,Z1712,Z1712⟩,⟨(R u127 Z2834 127),Z7151,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4267 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1161 88),(R Z5230 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2029,(R Z6516 u44 44),Z2029,Z2029⟩,⟨Z3177,Z7331,Z3177,Z3177⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z4552 u96 96),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1332,(R Z5385 u86 86),Z1332,Z1332⟩,⟨Z2341,Z6753,Z2341,Z2341⟩,⟨Z3351,Z7635,Z3351,Z3351⟩⟩,⟨⟨Z671,Z4871,Z671,Z671⟩,⟨Z1507,Z5808,Z1507,Z1507⟩,⟨(R u113 Z2633 113),Z6883,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3645,(R Z7848 u44 44),Z3645,Z3645⟩⟩,⟨⟨Z877,(R Z5072 u84 84),Z877,Z877⟩,⟨Z1800,Z6226,Z1800,Z1800⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z7183 u44 44),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,Z4040⟩⟩,⟨⟨⟨Z165,Z4322,Z165,Z165⟩,⟨Z1257,(R (R Z5267 u84 84) u96 96),Z1257,Z1257⟩,⟨(R u42 Z2084 42),Z6564,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3216,Z7360,Z3216,Z3216⟩⟩,⟨⟨(R u65 Z452 65),Z4638,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,(R Z5533 u96 96),Z1371,Z1371⟩,⟨(R u48 Z2362 48),Z6781,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3465,(R Z7662 u44 44),Z3465,Z3465⟩⟩,⟨⟨(R u70 Z711 70),(R (R Z4928 u76 76) u84 84),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1525,(R Z6012 u44 44),Z1525,Z1525⟩,⟨(R u113 Z2733 113),Z7067,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3760⟩,⟨⟨Z934,Z5107,Z934,Z934⟩,⟨(R u116 Z1854 116),Z6286,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2958 113),Z7226,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4086 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4100 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z961,(R Z5127 u96 96),Z961,Z961⟩,⟨(R Z1866 u104 104),Z6306,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u124 Z2992 124),(R Z7233 u44 44),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R Z190 u84 84),Z4338,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1265,(R Z5277 u84 84),Z1265,Z1265⟩,⟨(R Z2134 u106 106),Z6588,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3222,(R Z7390 u44 44),Z3222,Z3222⟩⟩,⟨⟨(R u42 Z475 42),Z4698,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1388,Z5548,Z1388,Z1388⟩,⟨Z2382,(R Z6788 u44 44),Z2382,Z2382⟩,⟨Z3495,(R Z7678 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z716,(R (R Z4938 u76 76) u86 86),Z716,Z716⟩,⟨(R (R Z1547 u86 86) u96 96),Z6104,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2745 113),Z7081,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4186,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,Z5160,Z1038,Z1038⟩,⟨(R u40 Z1926 40),Z6416,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u124 Z3101 124),Z7255,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u70 Z282 70),Z4422,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1296,(R Z5332 u86 86),Z1296,Z1296⟩,⟨(R (R Z2214 u44 44) u47 47),Z6672,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3251 127),Z7444,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4773 u84 84) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u124 Z1424 124),(R Z5654 u96 96),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u49 Z2515 49),Z6830,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3557,(R Z7723 u44 44),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4980 u76 76) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1629,Z6140,Z1629,Z1629⟩,⟨Z2782,Z7119,Z2782,Z2782⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4234 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R Z5203 u84 84) u86 86),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R u70 Z1969 70),Z6472,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u63 Z3140 63),Z7289,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4516 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1318,(R (R Z5364 u86 86) u96 96),Z1318,Z1318⟩,⟨(R Z2316 u47 47),Z6737,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3273 63),(R Z7592 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z643,(R Z4838 u96 96),Z643,Z643⟩,⟨Z1495,Z5753,Z1495,Z1495⟩,⟨(R u49 Z2548 49),Z6855,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3618,Z7764,Z3618,Z3618⟩⟩,⟨⟨Z811,(R Z5021 u76 76),Z811,Z811⟩,⟨(R Z1760 u106 106),Z6188,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u127 Z2847 127),(R Z7165 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4278 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1181,(R Z5237 u84 84),Z1181,Z1181⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6532,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z3196,Z7339,Z3196,Z3196⟩⟩,⟨⟨(R u1 Z420 1),Z4572,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1337,(R Z5416 u86 86),Z1337,Z1337⟩,⟨Z2347,Z6762,Z2347,Z2347⟩,⟨Z3418,Z7642,Z3418,Z3418⟩⟩,⟨⟨Z694,Z4897,Z694,Z694⟩,⟨Z1512,Z5960,Z1512,Z1512⟩,⟨(R u116 Z2679 116),Z7043,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3694⟩,⟨⟨Z888,(R Z5078 u86 86),Z888,Z888⟩,⟨Z1815,Z6246,Z1815,Z1815⟩,⟨(R u49 Z2927 49),Z7191,(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R (R Z4056 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4124 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z5137,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,Z6326,Z1897,Z1897⟩,⟨Z3018,Z7238,Z3018,Z3018⟩⟩,⟨⟨Z194,Z4352,Z194,Z194⟩,⟨Z1283,(R Z5287 u84 84),Z1283,Z1283⟩,⟨(R u42 Z2143 42),(R Z6612 u44 44),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3226,Z7424,Z3226,Z3226⟩⟩,⟨⟨Z502,(R (R Z4735 u76 76) u86 86),Z502,Z502⟩,⟨Z1393,Z5554,Z1393,Z1393⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6813 u44 44),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3514,Z7684,Z3514,Z3514⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4942 u76 76) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1551 u86 86),Z6112,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2767,(R Z7102 u44 44),Z2767,Z2767⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4198 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1048,Z5169,Z1048,Z1048⟩,⟨Z1932,(R Z6432 u44 44),Z1932,Z1932⟩,⟨(R u124 Z3109 124),Z7263,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z4440,(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1300,(R Z5339 u86 86),Z1300,Z1300⟩,⟨Z2223,(R Z6684 u44 44),Z2223,Z2223⟩,⟨(R u127 Z3255 127),Z7459,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4781 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1455,Z5671,Z1455,Z1455⟩,⟨(R u113 Z2531 113),Z6835,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3572,Z7729,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z754 79),(R Z4988 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6152 u44 44),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2801 u86 86) u114 114),Z7127,(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4250 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1142,(R Z5212 u84 84),Z1142,Z1142⟩,⟨(R u40 Z1978 40),Z6486,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3154 127),Z7297,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4524 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1325,(R (R Z5372 u86 86) u96 96),Z1325,Z1325⟩,⟨Z2326,Z6742,Z2326,Z2326⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7622,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4858 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,Z5763,Z1500,Z1500⟩,⟨Z2594,Z6870,Z2594,Z2594⟩,⟨Z3633,(R Z7810 u44 44),Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5033 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,Z6196,Z1765,Z1765⟩,⟨Z2855,Z7172,Z2855,Z2855⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨Z158,(R Z4292 u86 86),Z158,Z158⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5247 u84 84) u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6546,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z3203,(R Z7348 u44 44),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z437 65),Z4590,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z5453,Z1341,Z1341⟩,⟨(R u48 Z2351 48),Z6769,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3446,(R Z7647 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u70 Z702 70),(R Z4912 u76 76),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1516,Z5970,Z1516,Z1516⟩,⟨Z2700,Z7051,Z2700,Z2700⟩,Z3719⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R Z5083 u86 86),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1822,Z6262,Z1822,Z1822⟩,⟨(R u113 Z2943 113),Z7200,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4070 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4138,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z978,(R Z5147 u96 96),Z978,Z978⟩,⟨Z1911,Z6334,Z1911,Z1911⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7244,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4370,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1288,(R Z5314 u86 86),Z1288,Z1288⟩,⟨(R u42 Z2153 42),Z6626,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u63 Z3232 63),Z7432,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4752 u86 86),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1397,Z5565,Z1397,Z1397⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6819,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3524,(R Z7692 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z4951 u76 76) u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6124,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2773,Z7109,Z2773,Z2773⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4208 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1072 u86 86),(R (R Z5194 u84 84) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1941,Z6444,Z1941,Z1941⟩,⟨(R u124 Z3113 124),Z7270,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R Z4470 u96 96),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1304,(R Z5349 u86 86),Z1304,Z1304⟩,⟨Z2237,Z6698,Z2237,Z2237⟩,⟨(R u127 Z3259 127),Z7567,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4791 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1471,(R Z5712 u96 96),Z1471,Z1471⟩,⟨(R u113 Z2535 113),Z6840,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3594,Z7746,Z3594,Z3594⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5004 u76 76) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6164,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,Z7136,Z2806,Z2806⟩,Z3923⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4258 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1156 88),(R Z5225 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2025 u104 104),Z6510,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3165 127),Z7303,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4542 u96 96),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1329,(R Z5379 u86 86),Z1329,Z1329⟩,⟨Z2338,Z6747,Z2338,Z2338⟩,⟨Z3323,Z7632,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z659 79),Z4865,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1504,Z5787,Z1504,Z1504⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6876 u44 44),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3641,Z7839,Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5064 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1796,(R Z6216 u44 44),Z1796,Z1796⟩,⟨(R u88 Z2889 88),Z7177,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z4018⟩⟩,⟨⟨⟨Z162,Z4314,Z162,Z162⟩,⟨Z1235,(R (R Z5260 u84 84) u96 96),Z1235,Z1235⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6554,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z3212,Z7354,Z3212,Z3212⟩⟩,⟨⟨(R u65 Z447 65),Z4628,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,(R Z5521 u96 96),Z1366,Z1366⟩,⟨(R u48 (R u42 Z2359 42) 48),Z6775,(R u48 (R u42 Z2359 42) 48),(R u48 (R u42 Z2359 42) 48)⟩,⟨Z3458,(R Z7655 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z707,(R (R Z4924 u76 76) u84 84),Z707,Z707⟩,⟨Z1520,Z5992,Z1520,Z1520⟩,⟨(R u113 Z2727 113),Z7058,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3756⟩,⟨⟨Z923,Z5103,Z923,Z923⟩,⟨(R u116 Z1847 116),(R Z6276 u44 44),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2953 113),(R Z7222 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4078 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4158,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,Z5154,Z1025,Z1025⟩,⟨Z1922,Z6404,Z1922,Z1922⟩,⟨(R u127 Z3062 127),Z7249,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4392,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1292,(R Z5328 u86 86),Z1292,Z1292⟩,⟨Z2189,Z6658,Z2189,Z2189⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7436,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4767,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1405,(R Z5599 u96 96),Z1405,Z1405⟩,⟨(R u49 Z2509 49),Z6825,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3536,Z7703,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z746 79),(R Z4969 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6132,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2777,Z7114,Z2777,Z2777⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4218 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1083,(R (R Z5198 u84 84) u86 86),Z1083,Z1083⟩,⟨Z1958,Z6454,Z1958,Z1958⟩,⟨(R u124 Z3120 124),(R Z7283 u44 44),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4482,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1308,(R Z5358 u86 86),Z1308,Z1308⟩,⟨(R u124 Z2276 124),Z6731,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u63 Z3266 63),Z7577,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,Z4816,Z618,Z618⟩,⟨Z1483,(R Z5722 u96 96),Z1483,Z1483⟩,⟨(R u113 Z2539 113),Z6846,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3614,Z7758,Z3614,Z3614⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5013 u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u42 Z1723 42),Z6174,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u127 Z2837 127),(R Z7158 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4270 u86 86) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1162 88),(R Z5232 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6518,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z3186,Z7332,Z3186,Z3186⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4554,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1333,(R Z5387 u86 86),Z1333,Z1333⟩,⟨Z2342,Z6754,Z2342,Z2342⟩,⟨Z3352,Z7637,Z3352,Z3352⟩⟩,⟨⟨Z683,Z4873,Z683,Z683⟩,⟨Z1508,Z5810,Z1508,Z1508⟩,⟨(R u113 Z2634 113),Z7037,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3661⟩,⟨⟨Z879,(R Z5074 u86 86),Z879,Z879⟩,⟨Z1809,Z6230,Z1809,Z1809⟩,⟨(R u116 (R u88 Z2903 88) 116),Z7184,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,Z4046⟩⟩,⟨⟨⟨Z174,(R Z4326 u96 96),Z174,Z174⟩,⟨Z1259,(R Z5268 u84 84),Z1259,Z1259⟩,⟨Z2121,Z6566,Z2121,Z2121⟩,⟨Z3218,Z7361,Z3218,Z3218⟩⟩,⟨⟨Z459,Z4640,Z459,Z459⟩,⟨Z1375,(R Z5539 u96 96),Z1375,Z1375⟩,⟨(R u48 Z2363 48),Z6782,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3488,Z7665,Z3488,Z3488⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z4929 u76 76) u84 84),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1532,Z6016,Z1532,Z1532⟩,⟨(R u113 Z2738 113),Z7070,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3761⟩,⟨⟨Z935,Z5110,Z935,Z935⟩,⟨(R u116 Z1858 116),Z6290,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2961,Z7227,Z2961,Z2961⟩,(R Z4088 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4112 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z964 u84 84),Z5128,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,Z6310,Z1871,Z1871⟩,⟨(R u124 Z2995 124),Z7234,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4340,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1273,(R Z5280 u84 84),Z1273,Z1273⟩,⟨Z2135,Z6600,Z2135,Z2135⟩,⟨Z3223,(R Z7391 u44 44),Z3223,Z3223⟩⟩,⟨⟨(R u42 Z478 42),Z4700,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1389,Z5550,Z1389,Z1389⟩,⟨Z2383,Z6789,Z2383,Z2383⟩,⟨Z3496,(R Z7680 u44 44),Z3496,Z3496⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z4939 u76 76) u86 86),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R (R Z1548 u86 86) u96 96),Z6106,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2750,Z7095,Z2750,Z2750⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4190 u84 84) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,Z5162,Z1044,Z1044⟩,⟨(R u40 Z1927 40),Z6420,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u124 (R u116 Z3105 116) 124),Z7256,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u70 Z284 70),(R Z4426 u96 96),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1297,(R Z5334 u86 86),Z1297,Z1297⟩,⟨Z2217,(R Z6674 u44 44),Z2217,Z2217⟩,⟨(R u127 Z3252 127),(R Z7448 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4774 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5660 u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2518 49),Z6831,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3559,(R Z7725 u44 44),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z751 79),(R Z4981 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1630 u24 24),Z6146,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2787,Z7120,Z2787,Z2787⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4236 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R Z5205 u84 84) u86 86),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R u70 Z1970 70),(R Z6474 u44 44),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u127 Z3151 127),Z7292,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4518 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1320,(R (R Z5365 u86 86) u96 96),Z1320,Z1320⟩,⟨(R Z2318 u47 47),Z6738,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7596,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4848,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1496,Z5756,Z1496,Z1496⟩,⟨(R u49 Z2549 49),(R Z6858 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3619,Z7765,Z3619,Z3619⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5024 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1761 u114 114),Z6190,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u127 Z2849 127),(R Z7166 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3996⟩⟩,⟨⟨⟨Z139,(R Z4282 u86 86),Z139,Z139⟩,⟨(R u88 Z1218 88),(R Z5238 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 Z2040 40),Z6536,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3197,Z7341,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z423 1),Z4578,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1338,Z5418,Z1338,Z1338⟩,⟨Z2348,Z6763,Z2348,Z2348⟩,⟨Z3432,Z7643,Z3432,Z3432⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4905 u76 76) u86 86),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1513,Z5962,Z1513,Z1513⟩,⟨(R u124 (R u116 Z2681 116) 124),Z7047,(R u124 (R u116 Z2681 116) 124),(R u124 (R u116 Z2681 116) 124)⟩,Z3696⟩,⟨⟨Z889,(R Z5079 u86 86),Z889,Z889⟩,⟨Z1817,Z6250,Z1817,Z1817⟩,⟨(R u49 Z2930 49),Z7192,(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R (R Z4058 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4126 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R Z5138 u96 96),Z969,Z969⟩,⟨Z1899,Z6328,Z1899,Z1899⟩,⟨(R u63 Z3037 63),Z7239,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z211 1),Z4360,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1285,(R Z5289 u84 84),Z1285,Z1285⟩,⟨(R u42 Z2144 42),Z6616,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3227,Z7425,Z3227,Z3227⟩⟩,⟨⟨(R Z506 u76 76),(R Z4737 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1394,Z5556,Z1394,Z1394⟩,⟨(R (R Z2396 u106 106) u112 112),Z6816,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3517,Z7687,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4943 u76 76) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1552 u86 86) u96 96),Z6118,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2768,Z7106,Z2768,Z2768⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4200 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1063,Z5184,Z1063,Z1063⟩,⟨(R u40 Z1935 40),Z6434,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u124 Z3110 124),Z7266,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u70 Z295 70),Z4450,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1301,(R Z5340 u86 86),Z1301,Z1301⟩,⟨Z2224,(R Z6686 u44 44),Z2224,Z2224⟩,⟨(R u127 Z3256 127),Z7466,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z567,(R Z4785 u86 86),Z567,Z567⟩,⟨Z1464,Z5679,Z1464,Z1464⟩,⟨(R u113 Z2532 113),Z6837,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3575,(R Z7736 u44 44),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z755 79),(R Z4993 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6154,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2802 u86 86) u114 114),Z7131,(R (R Z2802 u86 86) u114 114),(R (R Z2802 u86 86) u114 114)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4252 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1151 u24 24),(R Z5222 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2015,Z6492,Z2015,Z2015⟩,⟨(R u127 Z3162 127),Z7298,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4532 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1326,(R Z5373 u86 86),Z1326,Z1326⟩,⟨Z2327,(R Z6743 u44 44),Z2327,Z2327⟩,⟨Z3317,(R Z7623 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z656 79),Z4859,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1501,Z5765,Z1501,Z1501⟩,⟨(R u49 Z2610 49),Z6872,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3635,(R Z7833 u44 44),Z3635,Z3635⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5057 u84 84) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1770,Z6210,Z1770,Z1770⟩,⟨Z2859,Z7173,Z2859,Z2859⟩,(R Z4008 u96 96)⟩⟩,⟨⟨⟨Z159,(R Z4294 u86 86),Z159,Z159⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5248 u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z6548,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z3208,Z7349,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z440 65),Z4592,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z5464,Z1343,Z1343⟩,⟨(R u48 Z2352 48),Z6770,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3451,Z7648,Z3451,Z3451⟩⟩,⟨⟨Z704,(R Z4920 u76 76),Z704,Z704⟩,⟨Z1517,Z5982,Z1517,Z1517⟩,⟨(R u49 Z2706 49),Z7052,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3733⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R Z5085 u86 86),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R u40 Z1825 40),Z6270,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2946 113),Z7215,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4142,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,Z5148,Z984,Z984⟩,⟨Z1918,Z6336,Z1918,Z1918⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7246,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4378 u96 96),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1289,(R Z5315 u86 86),Z1289,Z1289⟩,⟨(R u42 Z2154 42),Z6628,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3233 63),Z7433,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4756,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1399,(R Z5587 u96 96),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6820,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3527,Z7693,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z743 79),(R Z4957 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6126,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2774,Z7110,Z2774,Z2774⟩,Z3847⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4210 u84 84) u96 96),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1074 u86 86),(R (R Z5195 u84 84) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1955,Z6446,Z1955,Z1955⟩,⟨(R u124 (R u116 Z3114 116) 124),(R Z7278 u44 44),(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R Z4472 u96 96),(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1305,(R (R Z5352 u86 86) u96 96),Z1305,Z1305⟩,⟨Z2238,Z6700,Z2238,Z2238⟩,⟨(R u127 Z3260 127),Z7568,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4796 u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1478,(R Z5714 u96 96),Z1478,Z1478⟩,⟨(R u113 Z2536 113),Z6842,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3595,(R Z7754 u44 44),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5009 u76 76) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6166,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2815 63),Z7141,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3927⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4262 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1158 88),(R Z5226 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2027 u104 104),Z6512,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3166 127),Z7305,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4544 u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1330,(R Z5381 u86 86),Z1330,Z1330⟩,⟨Z2339,Z6749,Z2339,Z2339⟩,⟨Z3324,Z7633,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z660 79),Z4867,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1505,Z5793,Z1505,Z1505⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6877 u44 44),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3642,(R Z7844 u44 44),Z3642,Z3642⟩⟩,⟨⟨Z864,(R Z5065 u84 84),Z864,Z864⟩,⟨Z1797,Z6218,Z1797,Z1797⟩,⟨(R u116 (R u88 Z2892 88) 116),Z7178,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,Z4020⟩⟩,⟨⟨⟨Z163,Z4316,Z163,Z163⟩,⟨Z1236,(R (R Z5263 u84 84) u96 96),Z1236,Z1236⟩,⟨(R u40 Z2053 40),Z6556,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3213,Z7356,Z3213,Z3213⟩⟩,⟨⟨(R u65 Z449 65),Z4630,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,Z5531,Z1369,Z1369⟩,⟨(R u48 (R u42 Z2360 42) 48),Z6777,(R u48 (R u42 Z2360 42) 48),(R u48 (R u42 Z2360 42) 48)⟩,⟨Z3460,Z7658,Z3460,Z3460⟩⟩,⟨⟨(R u70 Z708 70),(R (R (R Z4926 u76 76) u84 84) u96 96),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1521,Z6006,Z1521,Z1521⟩,⟨(R u113 Z2731 113),Z7062,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3758⟩,⟨⟨Z924,(R Z5104 u96 96),Z924,Z924⟩,⟨Z1848,Z6278,Z1848,Z1848⟩,⟨(R u113 Z2955 113),Z7223,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4080 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4170,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1026,Z5156,Z1026,Z1026⟩,⟨Z1923,Z6406,Z1923,Z1923⟩,⟨(R u127 Z3063 127),Z7251,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4410,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1293,(R (R Z5329 u86 86) u96 96),Z1293,Z1293⟩,⟨(R (R Z2210 u44 44) u47 47),Z6660,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u127 Z3248 127),(R Z7439 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4768 u84 84) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1406,(R Z5600 u96 96),Z1406,Z1406⟩,⟨(R u49 Z2510 49),Z6827,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3538,Z7708,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z747 79),(R Z4970 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6134,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2778,Z7116,Z2778,Z2778⟩,Z3866⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4222 u84 84),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1085,(R (R Z5199 u84 84) u86 86),Z1085,Z1085⟩,⟨(R u70 Z1959 70),Z6456,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z3124,(R Z7285 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z320 15),Z4494,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1314,(R Z5360 u86 86),Z1314,Z1314⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6732,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7584,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4817,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,(R Z5724 u96 96),Z1491,Z1491⟩,⟨(R (R u113 Z2540 113) u114 114),Z6847,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3615,(R Z7759 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5016 u76 76),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1735,Z6182,Z1735,Z1735⟩,⟨(R u127 Z2840 127),Z7159,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4271 u86 86) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,(R Z5234 u84 84),Z1168,Z1168⟩,⟨(R u48 (R u40 Z2035 40) 48),Z6520,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z3192,Z7333,Z3192,Z3192⟩⟩,⟨⟨(R u88 Z396 88),Z4556,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1334,(R Z5389 u86 86),Z1334,Z1334⟩,⟨Z2343,Z6755,Z2343,Z2343⟩,⟨Z3357,(R Z7638 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z690,Z4875,Z690,Z690⟩,⟨Z1509,Z5831,Z1509,Z1509⟩,⟨(R u113 Z2635 113),Z7040,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3663⟩,⟨⟨Z885,(R Z5075 u86 86),Z885,Z885⟩,⟨Z1812,Z6232,Z1812,Z1812⟩,⟨Z2912,Z7186,Z2912,Z2912⟩,Z4048⟩⟩,⟨⟨⟨Z180,(R Z4328 u96 96),Z180,Z180⟩,⟨Z1260,(R Z5269 u84 84),Z1260,Z1260⟩,⟨(R Z2130 u106 106),Z6568,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3219,Z7368,Z3219,Z3219⟩⟩,⟨⟨Z462,Z4646,Z462,Z462⟩,⟨Z1376,(R Z5541 u96 96),Z1376,Z1376⟩,⟨(R u48 Z2364 48),Z6783,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3489,Z7666,Z3489,Z3489⟩⟩,⟨⟨Z713,(R (R Z4932 u76 76) u84 84),Z713,Z713⟩,⟨Z1533,Z6022,Z1533,Z1533⟩,⟨(R u113 Z2739 113),Z7071,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3762⟩,⟨⟨Z938,Z5112,Z938,Z938⟩,⟨Z1859,Z6292,Z1859,Z1859⟩,⟨Z2965,Z7228,Z2965,Z2965⟩,(R Z4090 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25911 ok25911)
