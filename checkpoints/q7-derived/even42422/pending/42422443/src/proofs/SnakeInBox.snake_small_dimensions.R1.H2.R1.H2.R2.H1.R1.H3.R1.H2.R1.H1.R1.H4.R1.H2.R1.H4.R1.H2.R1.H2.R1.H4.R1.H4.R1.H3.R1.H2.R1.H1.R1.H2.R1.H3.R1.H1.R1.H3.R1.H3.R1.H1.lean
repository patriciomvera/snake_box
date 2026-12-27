import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s35631 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 860290894061338662) (lf 57349)) (node (lf 6510092321) (lf 131952334995500) (lf 7305712384087305895972) (lf 6510092321)) (node (lf 1035945575865442498) (lf 8264925054926368129048) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8929278100447367282850) (lf 1080959575597350958) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92369178460292) (lf 3547567) (lf 111063828521034) (lf 92369178460292)) (node (lf 129205167022219) (lf 16107462768) (lf 8117504234619358806058) (lf 129205167022219)) (node (lf 62128917192721) (lf 1116978477548273692) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846250187) (lf 9298167925027583557696) (lf 16846250187) (lf 16846250187))) (node (node (lf 5570453523) (lf 3309929) (lf 1099000919389798492) (lf 5570453523)) (node (lf 12550856883) (lf 9150269686876188377104) (lf 1099008059235991608) (lf 12550856883)) (node (lf 5839151175) (lf 8855220874082240544808) (lf 5839151175) (lf 5839151175)) (node (lf 16577880275) (lf 8855392031758801862734) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286173) (lf 864780748853870616) (lf 8707908114877520871436) (lf 1286173)) (node (lf 9224227824150620029082) (lf 9664299024) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556749) (lf 14227767340) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980599027) (lf 1004423672578670604) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1335431) (lf 3277077) (lf 1004406082405629994) (lf 1335431)) (node (lf 1351843) (lf 981891932828155950) (lf 1098968476816965668) (lf 1351843)) (node (lf 120410416439435) (lf 10201169944) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443547813) (lf 8855301946572114755638) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143932939) (lf 3490127) (lf 134153572876383) (lf 42333143932939)) (node (lf 4094009381) (lf 138551552344140) (lf 9002902918560800620594) (lf 4094009381)) (node (lf 50033618231379) (lf 8855301932278463594524) (lf 50033618231379) (lf 50033618231379)) (node (lf 110016824881924623227781164) (lf 131955220676686) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10182981046451145187332) (lf 3449251) (lf 6272631652368769122316) (lf 10182981046451145187332)) (node (lf 16443023509) (lf 92368640737296) (lf 9003056046445689634876) (lf 16443023509)) (node (lf 8120967255) (lf 116559507521576) (lf 8120967255) (lf 8120967255)) (node (lf 16712114419) (lf 8855419056655101018196) (lf 16712114419) (lf 16712114419))) (node (node (lf 103914386186381) (lf 1116999920173121560) (lf 7674647256766074994708) (lf 103914386186381)) (node (lf 139101174472891) (lf 9298086833846011674640) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218653) (lf 981897974504865836) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329235005) (lf 107764958527508) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 1044957721042681906) (lf 10000375941)) (node (lf 88859811120685952419553314) (lf 927843788759089210) (lf 8560226089090658467876) (lf 88859811120685952419553314)) (node (lf 59929625468941) (lf 8043708241229526974488) (lf 59929625468941) (lf 59929625468941)) (node (lf 1908841) (lf 8265069188806141919290) (lf 1908841) (lf 1908841))) (node (node (lf 85771571798148) (lf 3227993) (lf 1004417079669555274) (lf 85771571798148)) (node (lf 131403384971407) (lf 1117010363385823267) (lf 107764756480056) (lf 131403384971407)) (node (lf 133605361344659) (lf 7822347314543632957468) (lf 133605361344659) (lf 133605361344659)) (node (lf 16175194287) (lf 136354072559706) (lf 16175194287) (lf 16175194287))) (node (node (lf 3691192343) (lf 878287698908119056) (lf 9002776796880513089548) (lf 3691192343)) (node (lf 135801968320663) (lf 1116971880478507024) (lf 1098993770953605202) (lf 135801968320663)) (node (lf 104575551798932480008470554) (lf 954858784151683116) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8121147479) (lf 9150666047623862812768) (lf 8121147479) (lf 8121147479))) (node (node (lf 8117414157133615890572) (lf 1008895937198424092) (lf 7674692292762348781588) (lf 8117414157133615890572)) (node (lf 1564855) (lf 702645107706527768) (lf 1564855) (lf 1564855)) (node (lf 1827023) (lf 1117015860944044076) (lf 1827023) (lf 1827023)) (node (lf 139104127525053) (lf 1098983322371915796) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13355835527) (lf 3309875) (lf 107764756766780) (lf 13355835527)) (node (lf 3825541157) (lf 1008913531800387648) (lf 1044942876830400550) (lf 3825541157)) (node (lf 131405532684431) (lf 8855446045267516456984) (lf 131405532684431) (lf 131405532684431)) (node (lf 9150666052579048063144) (lf 1008911876090331200) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13892968591) (lf 3408225) (lf 1062963868517261392) (lf 13892968591)) (node (lf 7583686673) (lf 1135043453861691459) (lf 1098987168514752568) (lf 7583686673)) (node (lf 121510330785989) (lf 837761893560320040) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192107217) (lf 1135023662652096588) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10805780629) (lf 963877532305375248) (lf 936856484028481548) (lf 10805780629)) (node (lf 11511308769138242289688) (lf 9150404794865009737744) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1810525) (lf 954865381221548076) (lf 1810525) (lf 1810525)) (node (lf 8121147497) (lf 765688908842614796) (lf 8121147497) (lf 8121147497))) (node (node (lf 1237135) (lf 105557613084716) (lf 9003056024455457079316) (lf 1237135)) (node (lf 1728707) (lf 864774695634173976) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 7896071250339426730030) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 936838888822538276) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 548869) (lf 3293443) (lf 1004411579695415334) (lf 548869)) (node (lf 15100813469) (lf 136350381572140) (lf 8117369123332002562084) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 7084369463003828371480) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258149) (lf 8043744282121173909550) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033517067) (lf 3260743) (lf 115461874925631) (lf 5033517067)) (node (lf 1053944578863022218) (lf 16912769148) (lf 107764085358642) (lf 1053944578863022218)) (node (lf 12396716473473078771728) (lf 95667980976156) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1941613) (lf 13825065036) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 3244397) (lf 1099005865245966440) (lf 14161191059)) (node (lf 16308986035) (lf 7084252365015470014480) (lf 1062957276816310332) (lf 16308986035)) (node (lf 135804116164807) (lf 7084387486198430908456) (lf 135804116164807) (lf 135804116164807)) (node (lf 16309182643) (lf 9150548944137946316878) (lf 16309182643) (lf 16309182643))) (node (node (lf 33537050976269) (lf 89620398833688) (lf 738671706507608084) (lf 33537050976269)) (node (lf 35738222026797) (lf 119856431841296) (lf 35738222026797) (lf 35738222026797)) (node (lf 105181121531399715726983244) (lf 16107044908) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16846315739) (lf 1062972117002059788) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1597579) (lf 3473693) (lf 1004411579963850794) (lf 1597579)) (node (lf 1351717) (lf 1116999921649516590) (lf 7674692301558441803812) (lf 1351717)) (node (lf 1053955576127045770) (lf 119856968712216) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7047274567) (lf 123157516910646) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217805837) (lf 3244369) (lf 936857580520210502) (lf 42334217805837)) (node (lf 7315365933) (lf 1008919579315667022) (lf 8560199075189475590194) (lf 7315365933)) (node (lf 102158438020456222141603906) (lf 113260167282716) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135039063399416036) (lf 119860995244116) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10537312403) (lf 3391869) (lf 7674584201973245181964) (lf 10537312403)) (node (lf 134152365310100) (lf 783705503087034384) (lf 1062958376864809030) (lf 134152365310100)) (node (lf 6510256153) (lf 1080956277062467624) (lf 6510256153) (lf 6510256153)) (node (lf 139104933028069) (lf 9298167936022699835476) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 121506840682645) (lf 878297595318222876) (lf 9002812830075578630164) (lf 121506840682645)) (node (lf 12953559197) (lf 8043744265628499492880) (lf 12953559197) (lf 12953559197)) (node (lf 9298167940976811344028) (lf 1135020364117164076) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792889672658288700) (lf 909808494965243924) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 13154115640) (lf 13221666949)) (node (lf 127005338443943) (lf 1008908582051905594) (lf 9003056033251550101540) (lf 127005338443943)) (node (lf 61028197556295) (lf 9298086838244058185752) (lf 61028197556295) (lf 61028197556295)) (node (lf 13282160193960349040680) (lf 9298167921729048674362) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5301739535) (lf 3391835) (lf 1004423676739420234) (lf 5301739535)) (node (lf 1071961176664260750) (lf 1008926169741606947) (lf 1062952873400696888) (lf 1071961176664260750)) (node (lf 8929206032956583854226) (lf 7896161312436369653788) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040911023) (lf 138553498501216) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893319) (lf 878297594512916496) (lf 107761535221772) (lf 10268893319)) (node (lf 1107989974220062870) (lf 7084333429808762830864) (lf 1099008064604766316) (lf 1107989974220062870)) (node (lf 121510733439179) (lf 1135002771930857516) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130803) (lf 105014501302310) (lf 16712130803) (lf 16712130803))) (node (node (lf 221199) (lf 1135014318951071772) (lf 8707709960891962720276) (lf 221199)) (node (lf 96718788228421268288241696) (lf 8264843990133075312664) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6510321697) (lf 1135043453861691436) (lf 6510321697) (lf 6510321697)) (node (lf 1139548160517701820) (lf 1004393987374891044) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 10268844167) (lf 3506487) (lf 936852082962071612) (lf 10268844167)) (node (lf 11342766245) (lf 1116999922857476160) (lf 6936777505910978658346) (lf 11342766245)) (node (lf 8781650092566125265038) (lf 9298239960631389061144) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1117024664621449384) (lf 8265069192104676802624) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10035389081661512728588) (lf 3514795) (lf 1004423677276291154) (lf 10035389081661512728588)) (node (lf 4362444817) (lf 684626311150501904) (lf 1098989367538040888) (lf 4362444817)) (node (lf 117112149942421) (lf 927833887449907240) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507124990184) (lf 1135024762163740748) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 6107144219) (lf 1080953530431176720) (lf 1062957273595084812) (lf 6107144219)) (node (lf 32439015923739) (lf 8264979093723850162192) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555816989) (lf 1116994970222805036) (lf 53332555816989) (lf 53332555816989)) (node (lf 8121131065) (lf 107764958461964) (lf 8121131065) (lf 8121131065))) (node (node (lf 1826959) (lf 548908) (lf 882796797435887652) (lf 1826959)) (node (lf 125357547602052) (lf 954846689523761176) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990885) (lf 9150449847353957941294) (lf 1990885) (lf 1990885)) (node (lf 1126035162746568894) (lf 1004423674189283364) (lf 1126035162746568894) (lf 1126035162746568894))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 945860936248999974) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 138551552344108) (lf 107763145834532) (lf 12953329809)) (node (lf 58829979623499) (lf 7084387477402337886232) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906709733) (lf 8855419035764380090414) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 3195211) (lf 122610312052828) (lf 13624254603)) (node (lf 3020251149) (lf 116559171977292) (lf 936856486578618418) (lf 3020251149)) (node (lf 132506252353681) (lf 8264925057125391384604) (lf 132506252353681) (lf 132506252353681)) (node (lf 68727060930605) (lf 15033172044) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161240211) (lf 3285391) (lf 1099008066416705644) (lf 14161240211)) (node (lf 12685041813) (lf 8264843985735028801552) (lf 8707755018878469062716) (lf 12685041813)) (node (lf 1108007568553951430) (lf 864783492532666408) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727597867093) (lf 9150593980134220103758) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85835946946058649289785356) (lf 954870333587488792) (lf 9002749779680795328532) (lf 85835946946058649289785356)) (node (lf 68723570860077) (lf 138548129792016) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890978005) (lf 116553870311468) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846119099) (lf 1004392886789505044) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1089541) (lf 3408159) (lf 1062972119015325738) (lf 1089541)) (node (lf 10773348921001831055364) (lf 13087719478) (lf 891820489365307428) (lf 10773348921001831055364)) (node (lf 59928820162635) (lf 138548666662936) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577798375) (lf 8265105215404137693238) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017453136398098436) (lf 3162451) (lf 990900776048754758) (lf 81000834017453136398098436)) (node (lf 59926403915789) (lf 963886881576763476) (lf 8560226096787239862322) (lf 59926403915789)) (node (lf 102158438020456222074355730) (lf 123155772080156) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138554573168868) (lf 138552693194836) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 117108525703317) (lf 3359103) (lf 8707610877302113878028) (lf 117108525703317)) (node (lf 31339772796951) (lf 9664036880) (lf 990902981850005578) (lf 31339772796951)) (node (lf 1549291054145634328) (lf 9150666016837537234984) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16712114405) (lf 9298140915524447191126) (lf 16712114405) (lf 16712114405))) (node (node (lf 121506572181645) (lf 864780749122306076) (lf 936830091722686484) (lf 121506572181645)) (node (lf 1135012671898730652) (lf 8265123208911926280208) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1826911) (lf 1117009263874179116) (lf 1826911) (lf 1826911)) (node (lf 139105067245805) (lf 945837291984273428) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4764917767) (lf 3244331) (lf 122610311200824) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 1135014320964337722) (lf 846767993437749286) (lf 8486285992611741450374)) (node (lf 100949364644900102929432590) (lf 8855392002071987912728) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905372803303) (lf 116561118134336) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731956875) (lf 3539291) (lf 1062972121162809418) (lf 9731956875)) (node (lf 4362461229) (lf 1080987066810892384) (lf 114362363281464) (lf 4362461229)) (node (lf 7852433491) (lf 8265123215508996046876) (lf 7852433491) (lf 7852433491)) (node (lf 62129856946281) (lf 954876376337989708) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429642899) (lf 864780748316999696) (lf 1062926485121597452) (lf 14429642899)) (node (lf 66524816023607) (lf 7895990169053459496976) (lf 8707800062571324244042) (lf 66524816023607)) (node (lf 121510733373595) (lf 954863182198259756) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577880279) (lf 122610311200831) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319063) (lf 864783498371137576) (lf 990899680093896724) (lf 1319063)) (node (lf 12953567392) (lf 6715371531134182948888) (lf 12953567392) (lf 12953567392)) (node (lf 123709958095008) (lf 7084387489496965791790) (lf 123709958095008) (lf 123709958095008)) (node (lf 1007727) (lf 1004406082002976804) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11342585989) (lf 3506491) (lf 1044938474623066172) (lf 11342585989)) (node (lf 127554691580068) (lf 13826023502) (lf 1044928579018096682) (lf 127554691580068)) (node (lf 62127843434573) (lf 783712100156801052) (lf 62127843434573) (lf 62127843434573)) (node (lf 8255266859) (lf 8855392024062220468288) (lf 8255266859) (lf 8255266859))) (node (node (lf 10805715085) (lf 3228003) (lf 1062972121699680338) (lf 10805715085)) (node (lf 7583834153) (lf 7084234350616960499728) (lf 1044950569250865208) (lf 7583834153)) (node (lf 134705007206549) (lf 1116985074618040360) (lf 134705007206549) (lf 134705007206549)) (node (lf 1990771) (lf 1135026961187029068) (lf 1990771) (lf 1990771))) (node (node (lf 12550643867) (lf 734172511369134104) (lf 7748542315054057996300) (lf 12550643867)) (node (lf 103916399648939) (lf 7600923328666862616592) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398229021) (lf 954868679756480556) (lf 51133398229021) (lf 51133398229021)) (node (lf 136905708437736) (lf 1004411577950584844) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 2214830097) (lf 13086851116) (lf 765702100364902436) (lf 2214830097)) (node (lf 47834057990151) (lf 1080947480969183256) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990887) (lf 116559910174766) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 1062972118612672548) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 1044940128051331110) (lf 1335429)) (node (lf 303139) (lf 13087653934) (lf 945846087204667428) (lf 303139)) (node (lf 99740291179273090748661770) (lf 8265006119719660945432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443613413) (lf 9298239972726016966702) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624369291) (lf 3457357) (lf 129755526979692) (lf 13624369291)) (node (lf 59926403964965) (lf 123158389325900) (lf 1098986073164251186) (lf 59926403964965)) (node (lf 1080987069898670224) (lf 9297996768450533867548) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 110016824881924623630630956) (lf 116562057658446) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 46731190542357) (lf 3277173) (lf 6936642381429482881036) (lf 46731190542357)) (node (lf 16443138197) (lf 756683905188560912) (lf 8707800054874742849596) (lf 16443138197)) (node (lf 9076798001593970114710) (lf 8855301938875533361192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936101522781798484) (lf 8265105231896812109908) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 85837127663780156267462668) (lf 1008895936929988632) (lf 8117333085738890510356) (lf 85837127663780156267462668)) (node (lf 68723839311901) (lf 1116971880478769168) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733455517) (lf 136347495530540) (lf 121510733455517) (lf 121510733455517)) (node (lf 68727732084797) (lf 1004400583371014164) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1155205) (lf 3522847) (lf 122608701292594) (lf 1155205)) (node (lf 15369281669) (lf 864793393975787578) (lf 1044942876696182820) (lf 15369281669)) (node (lf 59928551710733) (lf 1008889885857775640) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911015) (lf 105565599039546) (lf 16040911015) (lf 16040911015))) (node (node (lf 702640716170477700) (lf 3293523) (lf 1062972120894373958) (lf 702640716170477700)) (node (lf 3154436111) (lf 981902379597906006) (lf 9002956961756329164850) (lf 3154436111)) (node (lf 133605361361107) (lf 954848888547278876) (lf 133605361361107) (lf 133605361361107)) (node (lf 7449731119) (lf 136353804124246) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537312389) (lf 3473791) (lf 7674611223571009454092) (lf 10537312389)) (node (lf 93696104730989123407757334) (lf 963849490866208784) (lf 1044949475913433168) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 864786790262095916) (lf 1794139) (lf 1794139)) (node (lf 16980549845) (lf 9150666042126304673878) (lf 16980549845) (lf 16980549845))) (node (node (lf 8117288054694580748428) (lf 927831143905607708) (lf 1062930883168108564) (lf 8117288054694580748428)) (node (lf 516151) (lf 9298167898639304491024) (lf 516151) (lf 516151)) (node (lf 778319) (lf 1080981565829988396) (lf 778319) (lf 778319)) (node (lf 139105067180221) (lf 1044916484390510612) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1237127) (lf 3211569) (lf 134153237332024) (lf 1237127)) (node (lf 2751782949) (lf 927847087293972544) (lf 1062940778772758566) (lf 2751782949)) (node (lf 131405666967751) (lf 9150548914451132366872) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789388457) (lf 131954281152576) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11745222795) (lf 3293533) (lf 990906273606893648) (lf 11745222795)) (node (lf 3154452497) (lf 1135030264486920288) (lf 129755526299704) (lf 3154452497)) (node (lf 7852499029) (lf 8855446047466539712540) (lf 7852499029) (lf 7852499029)) (node (lf 7584194641) (lf 1135020364117164108) (lf 7584194641) (lf 7584194641))) (node (node (lf 7896026202252887867526) (lf 107212048007184) (lf 8560136003903971360780) (lf 7896026202252887867526)) (node (lf 35737953443865) (lf 9150368766067990708240) (lf 9003074085033454960744) (lf 35737953443865)) (node (lf 8191345281055680184474) (lf 1135007169977434156) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577650871) (lf 738667311078342668) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269911) (lf 95662008287276) (lf 9002920916466635718676) (lf 1269911)) (node (lf 680003) (lf 9150341748868272947224) (lf 680003) (lf 680003)) (node (lf 876645) (lf 105564793733166) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 891802892548751396) (lf 2056431) (lf 2056431)))) (node (node (node (lf 83572548485252) (lf 3408193) (lf 108864806051910) (lf 83572548485252)) (node (lf 90068884532266470469812234) (lf 14631067738) (lf 8560136020396645777450) (lf 90068884532266470469812234)) (node (lf 62127843434513) (lf 10469343260) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906726091) (lf 8265123235300205346880) (lf 15906726091) (lf 15906726091))) (node (node (lf 936836693155233932) (lf 3178857) (lf 1044957723861254236) (lf 936836693155233932)) (node (lf 11216124825265393434640) (lf 7895891089861657165840) (lf 1062970465587003448) (lf 11216124825265393434640)) (node (lf 1098999269653364884) (lf 7600842277067709333544) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577896691) (lf 1117024657037197388) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550627467) (lf 107212584615960) (lf 8707800028486463782924) (lf 12550627467)) (node (lf 102816351084699) (lf 8265006115321614434320) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767837) (lf 1116998268757737516) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 1004417075508805644) (lf 2056315) (lf 2056315))) (node (node (lf 4362346521) (lf 117660831105068) (lf 8560054952304818077732) (lf 4362346521)) (node (lf 12027736546106338197510) (lf 7084333434206809341976) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925315) (lf 136351119769646) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 860285396503117862) (lf 8657969249) (lf 8657969249)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 107764958674982) (lf 90117)) (node (lf 10805813401) (lf 131948912074796) (lf 7453286336677250744356) (lf 10805813401)) (node (lf 963883583311200390) (lf 8855220865286147522584) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876069) (lf 8265069182209072152622) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3162439) (lf 122609104093258) (lf 1138699)) (node (lf 837765199679471754) (lf 16107724912) (lf 8560226092389193351210) (lf 837765199679471754)) (node (lf 12396716473473078771788) (lf 1134992876326191132) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16846250155) (lf 9150666030031676768320) (lf 16846250155) (lf 16846250155))) (node (node (lf 10134659219) (lf 3342697) (lf 1062977062656868415) (lf 10134659219)) (node (lf 12282388627) (lf 9297843639466133225488) (lf 891820490975920188) (lf 12282388627)) (node (lf 5839151127) (lf 7084369471799921393704) (lf 5839151127) (lf 5839151127)) (node (lf 16577880243) (lf 9298113889528636407886) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944730714125) (lf 878307490654584856) (lf 9003056020057410568204) (lf 15944730714125)) (node (lf 9224227824150619963546) (lf 113259361976336) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51132995575837) (lf 14362001452) (lf 51132995575837) (lf 51132995575837)) (node (lf 16980599019) (lf 1044912086343999500) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597575) (lf 3293461) (lf 107764958707754) (lf 1597575)) (node (lf 1368227) (lf 1008901984982138926) (lf 882808892063973412) (lf 1368227)) (node (lf 129206509461643) (lf 113259898847256) (lf 129206509461643) (lf 129206509461643)) (node (lf 15369543845) (lf 9150449851752004452406) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957921293) (lf 3539279) (lf 134155385471092) (lf 24740957921293)) (node (lf 3020201997) (lf 954876381639639118) (lf 7674755359649806499890) (lf 3020201997)) (node (lf 63228026200147) (lf 9150449837458353291292) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104396091627) (lf 136353267253326) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86321931657363) (lf 3187075) (lf 738667308461096972) (lf 86321931657363)) (node (lf 103366039732372) (lf 8264898028930557345808) (lf 9003074060844199149628) (lf 103366039732372)) (node (lf 6510272537) (lf 123156577386536) (lf 6510272537) (lf 6510272537)) (node (lf 139104664576213) (lf 9150566961834990714964) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121506572230797) (lf 1135014318682636312) (lf 7748434233061047418900) (lf 121506572230797)) (node (lf 12685107357) (lf 7896161305839299887120) (lf 12685107357) (lf 12685107357)) (node (lf 139103053717661) (lf 1008919572671741996) (lf 139103053717661) (lf 139103053717661)) (node (lf 68726792364093) (lf 107762072412180) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 1062972119552196658) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 954870335869190202) (lf 8707800041680603316260) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947084) (lf 8265069170114444247064) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642281) (lf 8265105217603160948794) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 3277145) (lf 945866978798223434) (lf 1171471)) (node (lf 131403384938639) (lf 1117010366271782998) (lf 891816085010481208) (lf 131403384938639)) (node (lf 8929206034056162730178) (lf 7896134290838605381660) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040943823) (lf 138553095848026) (lf 16040943823) (lf 16040943823))) (node (node (lf 5838675991) (lf 89619861700624) (lf 882803392895139852) (lf 5838675991)) (node (lf 855784546461073558) (lf 1134986279256424464) (lf 1062970471492714588) (lf 855784546461073558)) (node (lf 104576584825608357357961242) (lf 1008901980485435436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147447) (lf 9298240000213807661152) (lf 8121147447) (lf 8121147447))) (node (node (lf 270363) (lf 1008913529384468508) (lf 7748479269057321205780) (lf 270363)) (node (lf 1564847) (lf 6420169582758764707864) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 1135030259721961516) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 1098959680724262932) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208417415) (lf 3326259) (lf 122608701374524) (lf 11208417415)) (node (lf 7046766629) (lf 1080969474624847936) (lf 8560226090190170095654) (lf 7046766629)) (node (lf 8781650092566125297862) (lf 9150593950447406153752) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080992019110461608) (lf 1080969471202000960) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7600842263877932630150) (lf 3440993) (lf 1062972121565462608) (lf 7600842263877932630150)) (node (lf 4362444841) (lf 1135043458626453624) (lf 945866977925742648) (lf 4362444841)) (node (lf 134705007206611) (lf 864783491727196200) (lf 134705007206611) (lf 134705007206611)) (node (lf 132507192074449) (lf 981902372551442508) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 87971199107220) (lf 981891930814890000) (lf 945863683283238924) (lf 87971199107220)) (node (lf 1531963) (lf 7084387473004291375120) (lf 1531963) (lf 1531963)) (node (lf 53332555817045) (lf 981886979388424236) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926621122617) (lf 1004396184787566604) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1564823) (lf 107215269134380) (lf 9003074038853966594068) (lf 1564823)) (node (lf 125908377182341) (lf 10200907800) (lf 125908377182341) (lf 125908377182341)) (node (lf 106994141370981130044981282) (lf 8043645202929371578414) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 945846088077295652) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 155655) (lf 3326211) (lf 909832139229970470) (lf 155655)) (node (lf 10805780625) (lf 136347495456812) (lf 8560090981101837107236) (lf 10805780625)) (node (lf 1663051) (lf 100065759117336) (lf 1663051) (lf 1663051)) (node (lf 7852630117) (lf 8265105211006091182126) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 3293511) (lf 115461875032146) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 16913031292) (lf 882808893003497522) (lf 8633913991695749628042)) (node (lf 132506252353743) (lf 783712102170083356) (lf 132506252353743) (lf 132506252353743)) (node (lf 68727060930667) (lf 14227767372) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013723795) (lf 3260781) (lf 1099005860212703327) (lf 12013723795)) (node (lf 133603213598867) (lf 85771570872336) (lf 1098986073835339836) (lf 133603213598867)) (node (lf 118211661586583) (lf 102265856147496) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 9298122896727891165262) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 51129237020685) (lf 107212584878104) (lf 6936714443421567451156) (lf 51129237020685)) (node (lf 35738222026781) (lf 123154966773776) (lf 35738222026781) (lf 35738222026781)) (node (lf 105180088500219139439820828) (lf 16643981356) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16846315707) (lf 1098955282677751820) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335443) (lf 3490077) (lf 936842187357421610) (lf 1335443)) (node (lf 10773096719422698307588) (lf 1135014320159031342) (lf 8560136017098110894116) (lf 10773096719422698307588)) (node (lf 1053962173196812426) (lf 123155503644696) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7047274535) (lf 131953610063926) (lf 7047274535) (lf 7047274535))) (node (node (lf 80999653353768227677749252) (lf 3260753) (lf 1004417079401119814) (lf 80999653353768227677749252)) (node (lf 7315234829) (lf 1117005970372755534) (lf 9002920932959310135346) (lf 7315234829)) (node (lf 102157552558725185994768402) (lf 116558702215196) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 131957302051044) (lf 123159530176596) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14295408787) (lf 3416479) (lf 8560027917512914272268) (lf 14295408787)) (node (lf 134153036398740) (lf 819734300642869264) (lf 1098987173883838534) (lf 134153036398740)) (node (lf 8120868889) (lf 8855364989270316662824) (lf 8120868889) (lf 8120868889)) (node (lf 139104933028053) (lf 8265123247394833252438) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 103914654638221) (lf 878301993364799516) (lf 107762072092692) (lf 103914654638221)) (node (lf 16980123837) (lf 8265105194513416765456) (lf 16980123837) (lf 16980123837)) (node (lf 1135030266232520860) (lf 963886874261880876) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672121417788) (lf 1004413777510744084) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 14966882360) (lf 13221798021)) (node (lf 127005875314855) (lf 1008913531397734458) (lf 9003074047650059616292) (lf 127005875314855)) (node (lf 43435743043599) (lf 7896161310237346398232) (lf 43435743043599) (lf 43435743043599)) (node (lf 13282196222757368004648) (lf 9298276008120105762874) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5301723147) (lf 3440987) (lf 1044946171204460618) (lf 5301723147)) (node (lf 1071961176664227982) (lf 1008926176385433690) (lf 1098981670956531768) (lf 1071961176664227982)) (node (lf 8929206034056095482002) (lf 8043735265026314502172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040714415) (lf 136355548954736) (lf 16040714415) (lf 16040714415))) (node (node (lf 12282175639) (lf 878301992559493136) (lf 936825693676175372) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 95667175669776) (lf 8707773038774536716358) (lf 9076653868811560468630)) (node (lf 138003542139091) (lf 864791188308672556) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130791) (lf 14966882367) (lf 16712130791) (lf 16712130791))) (node (node (lf 778267) (lf 92369915838504) (lf 891820488291565588) (lf 778267)) (node (lf 12953567420) (lf 8855139800492854706200) (lf 12953567420) (lf 12953567420)) (node (lf 106390194929471084095471648) (lf 8264961095818015064110) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1139544861982818492) (lf 860280998322323492) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 11342585991) (lf 3326265) (lf 1004418178241675324) (lf 11342585991)) (node (lf 128104447402149) (lf 1135012670153392192) (lf 882803394908405802) (lf 128104447402149)) (node (lf 8781650092016033906830) (lf 756690502258327580) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1925227) (lf 8855365002464456196160) (lf 1925227) (lf 1925227))) (node (node (lf 9731956877) (lf 3539297) (lf 1044950569250971730) (lf 9731956877)) (node (lf 7583834157) (lf 6420151563962208682000) (lf 1044949469739221048) (lf 7583834157)) (node (lf 134704470319253) (lf 954855485616783400) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507124990160) (lf 1008926169741606988) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 6107389979) (lf 1080971122617221136) (lf 1098986070614114316) (lf 6107389979)) (node (lf 67623924949035) (lf 9150422809263519252496) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294605) (lf 1135009369000722476) (lf 51133398294605) (lf 51133398294605)) (node (lf 8121032761) (lf 107761535541260) (lf 8121032761) (lf 8121032761))) (node (node (lf 8191210140627507527822) (lf 1597484) (lf 8560036937906308562980) (lf 8191210140627507527822)) (node (lf 1026937276495052932) (lf 963853888912719896) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876163) (lf 9298023799943902789678) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 1044940127917113380) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 1004418176765280294) (lf 1106053)) (node (lf 15100813457) (lf 864786796906020910) (lf 891802890870915108) (lf 15100813457)) (node (lf 58829979639883) (lf 8855274908481676066840) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443580645) (lf 8855446057362144362542) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3244363) (lf 127556503724136) (lf 11476787339)) (node (lf 7315234859) (lf 116561319460940) (lf 945863685833375794) (lf 7315234859)) (node (lf 131956429430990) (lf 8855220867485170778140) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129722466349) (lf 16107044940) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161436819) (lf 3457393) (lf 6051198665889813790732) (lf 14161436819)) (node (lf 16443220147) (lf 8855139796094808195088) (lf 7748542341442337062972) (lf 16443220147)) (node (lf 999917328870719638) (lf 7600923341861002149928) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 112434676557187077582389332) (lf 9150666037728258162766) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85837127537679366701088780) (lf 963859940656201752) (lf 6936723450620822208532) (lf 85837127537679366701088780)) (node (lf 68723570860061) (lf 954842291477512208) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 119852807847980) (lf 139103322218715) (lf 139103322218715)) (node (lf 9298289549712696230074) (lf 860278798225293332) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 1098971775352168490) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 963877534855512118) (lf 909834887874822180) (lf 10773348923200854310916)) (node (lf 44535388921869) (lf 927825091357147160) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257863) (lf 9150566945342316298294) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321394720907) (lf 3195219) (lf 1004423676470984774) (lf 86321394720907)) (node (lf 59927477723149) (lf 1008922877850550356) (lf 9002947954557074407474) (lf 59927477723149)) (node (lf 120410953392339) (lf 136349911810076) (lf 120410953392339) (lf 120410953392339)) (node (lf 1957999) (lf 119861129461846) (lf 1957999) (lf 1957999))) (node (node (lf 10268876933) (lf 3383707) (lf 765688906225369100) (lf 10268876933)) (node (lf 65424767508531) (lf 79169937834000) (lf 1062960575888064586) (lf 65424767508531)) (node (lf 12691900407449786155032) (lf 9298239969427482083368) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16712114389) (lf 8855446079352376918102) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730837) (lf 10940022812) (lf 945837291111645204) (lf 121508719730837)) (node (lf 1564735) (lf 8855419019271705673744) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 1135023662652096556) (lf 794719) (lf 794719)) (node (lf 139105067245789) (lf 1004418175557320724) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4765048839) (lf 3309867) (lf 127556167467064) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 12886237248) (lf 107763280052262) (lf 8486322021408760414342)) (node (lf 114912858300615) (lf 9150539907251877609496) (lf 114912858300615) (lf 114912858300615)) (node (lf 132506789404841) (lf 117660629778496) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956871) (lf 3178845) (lf 1098989367538212938) (lf 9731956871)) (node (lf 3154485265) (lf 1080987068958376032) (lf 115461874925624) (lf 3154485265)) (node (lf 5704933397) (lf 8855419025868775440412) (lf 5704933397) (lf 5704933397)) (node (lf 70926084186217) (lf 963883575726948428) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12282159239) (lf 878307490117713936) (lf 1098955282677432332) (lf 12282159239)) (node (lf 31339772715033) (lf 8043564121643404345360) (lf 8707809069770579001418) (lf 31339772715033)) (node (lf 138003407855819) (lf 1008906378532012076) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577880247) (lf 120959097626716) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319055) (lf 11275624488) (lf 1062957274131955732) (lf 1319055)) (node (lf 1597507) (lf 7084306412609045069848) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 102266258800686) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1007711) (lf 107764958658596) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11342651525) (lf 3522875) (lf 1062972120223285308) (lf 11342651525)) (node (lf 1400875) (lf 14228414548) (lf 1062942977796014122) (lf 1400875)) (node (lf 44535523155985) (lf 819740897712635932) (lf 44535523155985) (lf 44535523155985)) (node (lf 7181262891) (lf 8043744292016778559552) (lf 7181262891) (lf 7181262891))) (node (node (lf 14026940557) (lf 3260771) (lf 1098993765584724050) (lf 14026940557)) (node (lf 7583637521) (lf 83572547584016) (lf 1062964968028782648) (lf 7583637521)) (node (lf 134704470204565) (lf 1134999473395957800) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679251) (lf 1080987063388209228) (lf 7852679251) (lf 7852679251))) (node (node (lf 14698127515) (lf 878287699444989976) (lf 8707773006888699510796) (lf 14698127515)) (node (lf 138001394393267) (lf 7822284257551779889168) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605853) (lf 963875879145439276) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712122612) (lf 909804096918732812) (lf 16712122612) (lf 16712122612))) (node (node (lf 4362346525) (lf 113260637044780) (lf 6936741473815424745508) (lf 4362346525)) (node (lf 56630687883271) (lf 1116976278525018136) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892547) (lf 119858445107246) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 1098968476817285156) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 1062954526560845862) (lf 1597573)) (node (lf 319523) (lf 107214061273134) (lf 990882084149461028) (lf 319523)) (node (lf 99740291233316286277107722) (lf 8855301930079440338968) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906676933) (lf 9150422830154240180278) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 3359055) (lf 129755526299743) (lf 13624500363)) (node (lf 33538124898317) (lf 131954482479180) (lf 7748524321546269409330) (lf 33538124898317)) (node (lf 1080987069898670224) (lf 105563585773596) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 110016382146554406048989228) (lf 117661569302606) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10182981046451145187346) (lf 3309941) (lf 882786900220477452) (lf 10182981046451145187346)) (node (lf 12684927125) (lf 6420223621556246741008) (lf 8707809062073997606972) (lf 12684927125)) (node (lf 6510272597) (lf 9150449844055423057960) (lf 6510272597) (lf 6510272597)) (node (lf 13724936103172250566740) (lf 8855401042256591503444) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 85837127663781805736230924) (lf 1008913529116033048) (lf 882803393432010772) (lf 85837127663781805736230924)) (node (lf 68723570745373) (lf 7822347307946563190800) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766813) (lf 138546787221548) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889558077) (lf 81370236256276) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1220741) (lf 3178789) (lf 1004411580500721714) (lf 1220741)) (node (lf 1026913085091496068) (lf 12483584058) (lf 1062957275205697572) (lf 1026913085091496068)) (node (lf 59929625501773) (lf 1080947480969445400) (lf 59929625501773) (lf 59929625501773)) (node (lf 16577781959) (lf 8265006138411358617658) (lf 16577781959) (lf 16577781959))) (node (node (lf 79174300680324) (lf 3342675) (lf 1098987168514957382) (lf 79174300680324)) (node (lf 91277957943849737030778894) (lf 1008923975214694486) (lf 8560280139982768406578) (lf 91277957943849737030778894)) (node (lf 120410819158163) (lf 981870486714155036) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194347) (lf 138552827412566) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295474325) (lf 3506559) (lf 8117333081340843999244) (lf 14295474325)) (node (lf 93696104730988573316399126) (lf 981863889644126224) (lf 1062963874422947920) (lf 93696104730988573316399126)) (node (lf 51133398278219) (lf 11677319212) (lf 51133398278219) (lf 51133398278219)) (node (lf 16443547861) (lf 8855446081551400173658) (lf 16443547861) (lf 16443547861))) (node (node (lf 8117414157133615939732) (lf 954870333855924252) (lf 882808890990231572) (lf 8117414157133615939732)) (node (lf 516143) (lf 9150666003643397701648) (lf 516143) (lf 516143)) (node (lf 1843423) (lf 1008926169741606956) (lf 1843423) (lf 1843423)) (node (lf 139104664527069) (lf 1044957719029415956) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1368199) (lf 3162419) (lf 134148203995192) (lf 1368199)) (node (lf 57727112241189) (lf 954868685058244672) (lf 7453331373773036159014) (lf 57727112241189)) (node (lf 114912858267791) (lf 8265123213309972791320) (lf 114912858267791) (lf 114912858267791)) (node (lf 136904835899561) (lf 136352327729216) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13892706443) (lf 3342685) (lf 1004423677142073424) (lf 13892706443)) (node (lf 7583686697) (lf 1117024657037197347) (lf 134153572876344) (lf 7583686697)) (node (lf 6241820693) (lf 9150593952646429409308) (lf 6241820693) (lf 6241820693)) (node (lf 7584161873) (lf 981901273039798348) (lf 7584161873) (lf 7584161873))) (node (node (lf 1253401) (lf 927848735286345744) (lf 8707709956493916209164) (lf 1253401)) (node (lf 66524816023593) (lf 7084369458605781860368) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675162) (lf 864793387331960876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9150697582724241866934) (lf 860278797688422412) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269903) (lf 100066497314860) (lf 9002947938064399990804) (lf 1269903)) (node (lf 1614019) (lf 783709901133545496) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 864786791067549742) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 1004411579561197604) (lf 2056415) (lf 2056415)))) (node (node (node (lf 92368641507460) (lf 3440961) (lf 108864805265478) (lf 92368641507460)) (node (lf 102816082649227) (lf 14631329882) (lf 8707709972986590625834) (lf 102816082649227)) (node (lf 62128917192781) (lf 85767007600668) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726059) (lf 8855419045659984740416) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 3211625) (lf 1062970465587028060) (lf 1204243)) (node (lf 1466419) (lf 8043465042451602014224) (lf 1098999263142838328) (lf 1466419)) (node (lf 1098995421161226388) (lf 7822203205952626606120) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846332147) (lf 1135039055815114828) (lf 16846332147) (lf 16846332147))) (node (node (lf 14698111115) (lf 878297595049787416) (lf 9002947933666353479692) (lf 14698111115)) (node (lf 138001260109995) (lf 8855301925681393827856) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057741) (lf 1135012667535654956) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389615707) (lf 945832893937762316) (lf 8389615707) (lf 8389615707))) (node (node (lf 6509830169) (lf 119857706909740) (lf 8707628904894762926116) (lf 6509830169)) (node (lf 12027736550504384708614) (lf 95667712540696) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925283) (lf 138550143057966) (lf 1925283) (lf 1925283)) (node (lf 8657969217) (lf 1004400584578973734) (lf 8657969217) (lf 8657969217)))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 107763280371750) (lf 155653)) (node (lf 10805813393) (lf 131954482479148) (lf 7674647265562168016932) (lf 10805813393)) (node (lf 1035941177349128326) (lf 9150368770466037219352) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315726437) (lf 8265096203806836424750) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885787659) (lf 3211591) (lf 114362363404368) (lf 2885787659)) (node (lf 1053944579064422562) (lf 16644333688) (lf 8707800044979138199594) (lf 1053944579064422562)) (node (lf 12396644407632502292496) (lf 6862972507520915324956) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15772246187) (lf 9298239982621621616704) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403094675) (lf 3178861) (lf 1062977062656868447) (lf 10403094675)) (node (lf 16308953267) (lf 6198808649475800924176) (lf 909834889485434940) (lf 16308953267)) (node (lf 7986667591) (lf 8855256902879259574312) (lf 7986667591) (lf 7986667591)) (node (lf 16846315731) (lf 8043744299713359953998) (lf 16846315731) (lf 16846315731))) (node (node (lf 33537051025421) (lf 10939990040) (lf 9003074034455920082956) (lf 33537051025421)) (node (lf 9224227823600260169882) (lf 116557896908816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 14630469676) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599003) (lf 1044957718492545036) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1204363) (lf 3375389) (lf 107763548807210) (lf 1204363)) (node (lf 1400995) (lf 1008913530592428078) (lf 7305757420083579682852) (lf 1400995)) (node (lf 1053962173398212802) (lf 116558433779736) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9003074085041038983332) (lf 9298023804341949300790) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42333143965709) (lf 3178833) (lf 909835982755938374) (lf 42333143965709)) (node (lf 7315234853) (lf 963883580894396494) (lf 7748542335944778924082) (lf 7315234853)) (node (lf 63228026216531) (lf 9298023790048298139676) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104396091621) (lf 138552290541646) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268876947) (lf 3219847) (lf 6936714439023520940044) (lf 10268876947)) (node (lf 134153036513444) (lf 8855193839290336739344) (lf 909835989533933638) (lf 134153036513444)) (node (lf 8120885273) (lf 131952670539816) (lf 8120885273) (lf 8120885273)) (node (lf 16980549875) (lf 8855446078252865290324) (lf 16980549875) (lf 16980549875))) (node (node (lf 121508719730843) (lf 89620667007004) (lf 8117369114535909539860) (lf 121508719730843)) (node (lf 16980091067) (lf 8265096187314162008080) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520916) (lf 1080977167783411756) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672658419804) (lf 122608701046804) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13221601413) (lf 3326245) (lf 1098976173398417458) (lf 13221601413)) (node (lf 100617059377319) (lf 963877535123947578) (lf 8707854084876131860516) (lf 100617059377319)) (node (lf 1695823) (lf 8855364980474223640600) (lf 1695823) (lf 1695823)) (node (lf 13282196226605860044900) (lf 9298140900131284402234) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1140973575) (lf 3293529) (lf 1004418179181199434) (lf 1140973575)) (node (lf 855780147877691534) (lf 1117010368419266646) (lf 909830483788398648) (lf 855780147877691534)) (node (lf 8043744303020015894674) (lf 8855364982673246896156) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040943791) (lf 131956428636256) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838921751) (lf 107212047745040) (lf 7748434228663000907788) (lf 5838921751)) (node (lf 1107989974220161190) (lf 6715398548333900709904) (lf 1098999268511744092) (lf 1107989974220161190)) (node (lf 104576584825608357357895706) (lf 1080959575597105196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986798647) (lf 9298276037806919712880) (lf 7986798647) (lf 7986798647))) (node (node (lf 778273) (lf 1116982328255512604) (lf 8117414150532183326740) (lf 778273)) (node (lf 1581121) (lf 7084252369413516525592) (lf 1581121) (lf 1581121)) (node (lf 6510321745) (lf 1117024657037197356) (lf 6510321745) (lf 6510321745)) (node (lf 1139548161054703804) (lf 1099000914557960212) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 1004411581171810364) (lf 13355901063)) (node (lf 57728185999397) (lf 1080971125838446656) (lf 8707800042780114944038) (lf 57728185999397)) (node (lf 8191291231262545068174) (lf 9298167903037351002136) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1117020816129425576) (lf 1135012667535753280) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1187857) (lf 3473761) (lf 1098992666073096272) (lf 1187857)) (node (lf 3020234769) (lf 5756068777307456864272) (lf 1044946171204288568) (lf 3020234769)) (node (lf 121510330785941) (lf 11274649640) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507057856721) (lf 1008923970718318668) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269787) (lf 1008895936393117712) (lf 990899679557025804) (lf 1269787)) (node (lf 33539064487979) (lf 102264245534736) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555817037) (lf 1008908577555300396) (lf 53332555817037) (lf 53332555817037)) (node (lf 8121131113) (lf 76972189745164) (lf 8121131113) (lf 8121131113))) (node (node (lf 1826967) (lf 360483) (lf 747687701855387684) (lf 1826967)) (node (lf 125358554259650) (lf 83567984345112) (lf 125358554259650) (lf 125358554259650)) (node (lf 1892581) (lf 8265006131814288850990) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 1004418176631062564) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 1004413778718703654) (lf 155659)) (node (lf 12953329817) (lf 136352529055788) (lf 9002812838871671652388) (lf 12953329817)) (node (lf 50033081294923) (lf 8855256894083166552088) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315693605) (lf 8855401021365870575662) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403029131) (lf 3342663) (lf 122609640964178) (lf 10403029131)) (node (lf 3020251173) (lf 113260637044812) (lf 891820490304831538) (lf 3020251173)) (node (lf 123709085573265) (lf 7600842270470639566876) (lf 123709085573265) (lf 123709085573265)) (node (lf 68726792478797) (lf 14362001484) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161207443) (lf 3309933) (lf 1099005867393450088) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 7600761199080276983824) (lf 7453376421863937851452) (lf 8929061901273685835922)) (node (lf 135804116164759) (lf 8855274917277769089064) (lf 135804116164759) (lf 135804116164759)) (node (lf 2007157) (lf 8855419053356566134862) (lf 2007157) (lf 2007157))) (node (node (lf 51131384569877) (lf 927831143637172248) (lf 8560027921910960783380) (lf 51131384569877)) (node (lf 68723839311931) (lf 131951059927056) (lf 68723839311931) (lf 68723839311931)) (node (lf 105181121531399715726983196) (lf 16912449580) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16846250203) (lf 1099000914021089292) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1597587) (lf 3522845) (lf 945849386612178986) (lf 1597587)) (node (lf 10773348923201055662114) (lf 878307492667850806) (lf 8707709969688055742500) (lf 10773348923201055662114)) (node (lf 8634058124478159274122) (lf 131951596797976) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 6912794663) (lf 136351656640566) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017446539126980612) (lf 3293521) (lf 945864779774967878) (lf 81000834017446539126980612)) (node (lf 33538124849165) (lf 1135020366734786638) (lf 7748569357542543196210) (lf 33538124849165)) (node (lf 102158438002440724053245970) (lf 117658213859356) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138554573168874) (lf 131955623329876) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 86321931657349) (lf 3506557) (lf 8707601870102859120652) (lf 86321931657349)) (node (lf 1499191) (lf 837748699420786704) (lf 936859786321461322) (lf 1499191)) (node (lf 8120967193) (lf 8265105207707556298792) (lf 8120967193) (lf 8120967193)) (node (lf 16980582645) (lf 8855419057754612645974) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506840682637) (lf 837759151358033948) (lf 891794094777892884) (lf 121506840682637)) (node (lf 139101174472861) (lf 8855401004873196158992) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135028616763703452) (lf 1008922871206674476) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852565098911132447113276) (lf 936830092729516052) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1105927) (lf 3162411) (lf 122608834625592) (lf 1105927)) (node (lf 6715398561535624495238) (lf 1080966176089964602) (lf 6936741474914936373286) (lf 6715398561535624495238)) (node (lf 100949364644900102929465414) (lf 8043735262827291246616) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13282196226605860044840) (lf 12885524544) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5301723143) (lf 3473755) (lf 1044957722653294666) (lf 5301723143)) (node (lf 8781505959233624260750) (lf 1117012567442522202) (lf 108864805060664) (lf 8781505959233624260750)) (node (lf 1744981) (lf 8043744272225569259548) (lf 1744981) (lf 1744981)) (node (lf 8855513644349823500462) (lf 138554572243056) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429659287) (lf 837759150552727568) (lf 945832893065134092) (lf 14429659287)) (node (lf 35737953558569) (lf 783705505100316688) (lf 8560226107782356140102) (lf 35737953558569)) (node (lf 121510733439131) (lf 12214255660) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130775) (lf 13154902111) (lf 16712130775) (lf 16712130775))) (node (node (lf 86441664369572614215221262) (lf 107213658357800) (lf 909834886801080340) (lf 86441664369572614215221262)) (node (lf 106115624304800) (lf 9297861658262689251352) (lf 106115624304800) (lf 106115624304800)) (node (lf 123709890896033) (lf 8855256906177794457646) (lf 123709890896033) (lf 123709890896033)) (node (lf 1056891) (lf 765702102982148132) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11342651527) (lf 3359035) (lf 990895278490615868) (lf 11342651527)) (node (lf 15637749927) (lf 1335372) (lf 9002812842170206535722) (lf 15637749927)) (node (lf 1712209) (lf 7084306414808068325404) (lf 1712209) (lf 1712209)) (node (lf 7315742795) (lf 9150512907644345892928) (lf 7315742795) (lf 7315742795))) (node (node (lf 114908697059469) (lf 3162467) (lf 1044957723190165586) (lf 114908697059469)) (node (lf 7583670289) (lf 6715299469142098378768) (lf 1062963868517138488) (lf 7583670289)) (node (lf 134705007206597) (lf 1008898681950535720) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507124957392) (lf 1080983764853276748) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10537361555) (lf 1116999919636250640) (lf 7453376395475658784780) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 105562780467216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 12885426220) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905775554793) (lf 122608700981260) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1318945) (lf 10939367468) (lf 8707610890496253411364) (lf 1318945)) (node (lf 1630279) (lf 981868287690637336) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 11677564974) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 1044925280483532836) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1138821) (lf 3260685) (lf 990896932522786854) (lf 1138821)) (node (lf 15101075617) (lf 878307492130979886) (lf 909817289648832548) (lf 15101075617)) (node (lf 99740291233317385855918146) (lf 9150422813661565763608) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15638241477) (lf 9298167915131978907694) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 3260747) (lf 127556503011423) (lf 13624270987)) (node (lf 33538124898341) (lf 117660831105100) (lf 990899682107162674) (lf 33538124898341)) (node (lf 123159329751184) (lf 102265050841116) (lf 123159329751184) (lf 123159329751184)) (node (lf 68726792233005) (lf 16643981388) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 6272559594774731063308) (lf 7748434236364146507923)) (node (lf 12013838485) (lf 9150287701274697891856) (lf 8707773033276978577468) (lf 12013838485)) (node (lf 1108007568553951382) (lf 8043645199630836695080) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13724936103172250681428) (lf 9298239990318203011150) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 85837127663781805736280084) (lf 963877532842246168) (lf 9002758786880050085908) (lf 85837127663781805736280084)) (node (lf 35738221912093) (lf 1008885487811264528) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890977949) (lf 123151745384492) (lf 123709890977949) (lf 123709890977949)) (node (lf 2072701) (lf 1004393986301149204) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 107764958773298) (lf 2483134469)) (node (lf 11342749829) (lf 1008913531129298998) (lf 945863684893851684) (lf 11342749829)) (node (lf 59929625469003) (lf 963853888912982040) (lf 59929625469003) (lf 59929625469003)) (node (lf 15638257831) (lf 8855446061760190873654) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720901) (lf 3227987) (lf 1044957722384859206) (lf 86321394720901)) (node (lf 1433647) (lf 1117009268907638868) (lf 8117513246216660074546) (lf 1433647)) (node (lf 133605092925651) (lf 138548935098396) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584211023) (lf 123159664394326) (lf 7584211023) (lf 7584211023))) (node (node (lf 117108257235077) (lf 3408255) (lf 6936741460621285212172) (lf 117108257235077)) (node (lf 30239992635415) (lf 927820693310373904) (lf 1098989372907094090) (lf 30239992635415)) (node (lf 1549304248285167640) (lf 819750793317302316) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 139104664461525) (lf 9150593984532266614870) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 121508719730829) (lf 13087506460) (lf 990873288056438804) (lf 121508719730829)) (node (lf 532543) (lf 8855446040869469945872) (lf 532543) (lf 532543)) (node (lf 778331) (lf 981902372551442476) (lf 778331) (lf 778331)) (node (lf 139105067245757) (lf 990873288258060308) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 9666409167489918418951) (lf 3326251) (lf 129749620613176) (lf 9666409167489918418951)) (node (lf 8486322024707295297670) (lf 13087801408) (lf 936839987327336486) (lf 8486322024707295297670)) (node (lf 131405666967755) (lf 8265105198911463276568) (lf 131405666967755) (lf 131405666967755)) (node (lf 136904835915945) (lf 119859653066816) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11745239183) (lf 3244381) (lf 1099000918181838922) (lf 11745239183)) (node (lf 7583686701) (lf 1117015863829921888) (lf 120959433146424) (lf 7583686701)) (node (lf 64327672045651) (lf 9150566931048665137180) (lf 64327672045651) (lf 64327672045651)) (node (lf 62129722695761) (lf 1008919572671742028) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14429642887) (lf 10939924496) (lf 882808890453360652) (lf 14429642887)) (node (lf 66524279136297) (lf 8264925050528321617936) (lf 8707854105766852788298) (lf 66524279136297)) (node (lf 120410684874907) (lf 1080963973643681836) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781975) (lf 666609717040283660) (lf 16577781975) (lf 16577781975))) (node (node (lf 1564833) (lf 1080956280485314600) (lf 1098986071150985236) (lf 1564833)) (node (lf 581699) (lf 92369177608216) (lf 581699) (lf 581699)) (node (lf 123709957996704) (lf 8264979110216524578862) (lf 123709957996704) (lf 123709957996704)) (node (lf 115457138689183988937637950) (lf 107763146154020) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11342651537) (lf 3350935) (lf 1098981670956818492) (lf 11342651537)) (node (lf 32438747504683) (lf 14228676692) (lf 882808892466626602) (lf 32438747504683)) (node (lf 62128917192783) (lf 837755296490553372) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040960235) (lf 8265105220901695832128) (lf 16040960235) (lf 16040960235))) (node (node (lf 114909770817677) (lf 3309923) (lf 1099000918718709842) (lf 114909770817677)) (node (lf 7583834129) (lf 684626313297985552) (lf 1098993765584617528) (lf 7583834129)) (node (lf 1098999269653364932) (lf 7084333443002902364200) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852679219) (lf 1117015860944044108) (lf 7852679219) (lf 7852679219))) (node (node (lf 12550627475) (lf 756694357796782104) (lf 8117504218126684389388) (lf 12550627475)) (node (lf 103916399583387) (lf 7896071233846752313360) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555767885) (lf 1008911876090232876) (lf 53332555767885) (lf 53332555767885)) (node (lf 16712122600) (lf 1004413776973873164) (lf 16712122600) (lf 16712122600))) (node (node (lf 6509830173) (lf 113262784528428) (lf 882798996459175972) (lf 6509830173)) (node (lf 12027736550504854511682) (lf 1134990677302935576) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892515) (lf 123156980039726) (lf 1892515) (lf 1892515)) (node (lf 8658034785) (lf 1099000915631702052) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 1098983323579875366) (lf 1138823)) (node (lf 352291) (lf 927848737299611694) (lf 1044925280483213348) (lf 352291)) (node (lf 99740291233317385788735498) (lf 9150449835259330035736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676901) (lf 105565330604086) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 3408207) (lf 129757338959980) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 136352529055820) (lf 8117459203021131530290) (lf 59927477723179)) (node (lf 131956429430928) (lf 7822284264148849655836) (lf 131956429430928) (lf 131956429430928)) (node (lf 110016824881924623630434348) (lf 119860592590926) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10182981044251920580612) (lf 3342709) (lf 8707529812508821061644) (lf 10182981044251920580612)) (node (lf 16443220133) (lf 6862945479326081286160) (lf 8707854098070271393852) (lf 16443220133)) (node (lf 8120885333) (lf 9298023796645367906344) (lf 8120885333) (lf 8120885333)) (node (lf 139104933028083) (lf 9150548947436481200212) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86322065875085) (lf 1080971123154092056) (lf 7305712375291212873748) (lf 86322065875085)) (node (lf 12953559227) (lf 8265069165716397735952) (lf 12953559227) (lf 12953559227)) (node (lf 139103322218709) (lf 954876376337989676) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727329366109) (lf 122605479067668) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1351813) (lf 3195173) (lf 936846585403932722) (lf 1351813)) (node (lf 1368103) (lf 13087752250) (lf 8707773020082839044132) (lf 1368103)) (node (lf 51132727140365) (lf 1116976278525280280) (lf 51132727140365) (lf 51132727140365)) (node (lf 16577781927) (lf 8855301948771138011194) (lf 16577781927) (lf 16577781927))) (node (node (lf 85771571798154) (lf 3178841) (lf 1099000917913403462) (lf 85771571798154)) (node (lf 96218744414351) (lf 1008923977362178134) (lf 9003001997752602951730) (lf 96218744414351)) (node (lf 133605361377491) (lf 1116978477548535836) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194343) (lf 123159932829786) (lf 16175194343) (lf 16175194343))) (node (node (lf 7822122132367603810436) (lf 878285499884830736) (lf 8560054939110678544396) (lf 7822122132367603810436)) (node (lf 100617327796375) (lf 1008885487811002384) (lf 990907379896516690) (lf 100617327796375)) (node (lf 67626206978123) (lf 95662612267052) (lf 67626206978123) (lf 67626206978123)) (node (lf 9298276040563618513108) (lf 9150593986731289870426) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8117414157133615939724) (lf 963877533110681628) (lf 7305757411287486660628) (lf 8117414157133615939724)) (node (lf 1581247) (lf 9298239956233342550032) (lf 1581247) (lf 1581247)) (node (lf 1827035) (lf 1080983764853276716) (lf 1827035) (lf 1827035)) (node (lf 139104664527037) (lf 1062930883168428052) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1630343) (lf 3195187) (lf 134155384815672) (lf 1630343)) (node (lf 3825541159) (lf 981890282822516800) (lf 8560136018197622521894) (lf 3825541159)) (node (lf 131405532717255) (lf 9150566928849641881624) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905372803241) (lf 138551351017536) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11745222791) (lf 3318163) (lf 1044949469739343952) (lf 11745222791)) (node (lf 4362461201) (lf 1117024659922944112) (lf 936857579513495608) (lf 4362461201)) (node (lf 7852433429) (lf 783718697226567720) (lf 7852433429) (lf 7852433429)) (node (lf 111225898279995991999184976) (lf 1008922871206674508) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3825410069) (lf 954852740864573456) (lf 891820487754694668) (lf 3825410069)) (node (lf 66524816023577) (lf 8264961079325340647440) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029609626) (lf 12482723884) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2039929) (lf 1004393985764278284) (lf 2039929) (lf 2039929))) (node (node (lf 1564827) (lf 102265520603180) (lf 9002956945263654748180) (lf 1564827)) (node (lf 1630403) (lf 819738698689380376) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 7600923345159537033262) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 909817291058266148) (lf 2056383) (lf 2056383)))) (node (node (node (lf 92369178378372) (lf 3506497) (lf 122608835657798) (lf 92369178378372)) (node (lf 129205167055019) (lf 15033720928) (lf 9002857878166480322602) (lf 129205167055019)) (node (lf 53331750395921) (lf 1008892084880769052) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943819) (lf 8855446067257749012544) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422724115) (lf 3228009) (lf 1062972122370768988) (lf 3422724115)) (node (lf 11289920813158002606098) (lf 8264825971336519286800) (lf 1062977062656868408) (lf 11289920813158002606098)) (node (lf 1098999269653250196) (lf 7895990182247599030312) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443662547) (lf 1135043453861691468) (lf 16443662547) (lf 16443662547))) (node (node (lf 14698373275) (lf 878301993096364056) (lf 8560280119092047478796) (lf 14698373275)) (node (lf 7010609527555859234970) (lf 9150449830861283524624) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555702301) (lf 622636) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389615675) (lf 1004418175020449804) (lf 8389615675) (lf 8389615675))) (node (node (lf 4362346513) (lf 123156241842220) (lf 9002776810074652622884) (lf 4362346513)) (node (lf 98531217821735768159698950) (lf 783709903146827800) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 927837185985052718) (lf 1990851) (lf 1990851)) (node (lf 8657838145) (lf 105014500982822) (lf 8657838145) (lf 8657838145)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 122608701194278) (lf 286725)) (node (lf 12953329821) (lf 136347495268387) (lf 7748434241857140441124) (lf 12953329821)) (node (lf 1035945575395639430) (lf 9297942723055982067736) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 8855392014166615818286) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033271307) (lf 3227975) (lf 122609506746448) (lf 5033271307)) (node (lf 1053937981793255562) (lf 16644595832) (lf 8707908131370195288106) (lf 1053937981793255562)) (node (lf 12396716465226540220432) (lf 7084333436405832597532) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9224444023324234301610) (lf 9298276011418640646208) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 3195245) (lf 1062977070374420584) (lf 12013707411)) (node (lf 12550824083) (lf 702640709660016656) (lf 945863686504464444) (lf 12550824083)) (node (lf 5839052823) (lf 9150404808059149271080) (lf 5839052823) (lf 5839052823)) (node (lf 16846315699) (lf 8265105228598277226574) (lf 16846315699) (lf 16846315699))) (node (node (lf 18143888187405) (lf 13087473688) (lf 6567779561946705330196) (lf 18143888187405)) (node (lf 1548349) (lf 117657408552976) (lf 1548349) (lf 1548349)) (node (lf 68725718491165) (lf 15033172012) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980598971) (lf 1062926485121916940) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335435) (lf 3391773) (lf 122608701227050) (lf 1335435)) (node (lf 1466531) (lf 1116988376039227438) (lf 7453331372673524531236) (lf 1466531)) (node (lf 981897982089117834) (lf 117657945423896) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1892455) (lf 113261912113206) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 3211601) (lf 1004413780866187334) (lf 42334217707533)) (node (lf 4094009357) (lf 963883583041880142) (lf 8117477217419641045042) (lf 4094009357)) (node (lf 50033618214931) (lf 10469605404) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135039063399416036) (lf 117661971955796) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 117108257235091) (lf 3375485) (lf 882795696313630732) (lf 117108257235091)) (node (lf 134153036513428) (lf 9297915697060171284496) (lf 945864786552963142) (lf 134153036513428)) (node (lf 8120967253) (lf 136350717116456) (lf 8120967253) (lf 8120967253)) (node (lf 16443662549) (lf 9150593983432754987092) (lf 16443662549) (lf 16443662549))) (node (node (lf 88521223348365) (lf 783715955829489692) (lf 8560090972305744085012) (lf 88521223348365)) (node (lf 139100906021021) (lf 8855391997673941401616) (lf 139100906021021) (lf 139100906021021)) (node (lf 1008927827197329564) (lf 1117005965339246636) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792889672658419772) (lf 1004411578487455764) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 13154902072) (lf 11074183301)) (node (lf 96218610196615) (lf 981891933633462330) (lf 8707908128071660404772) (lf 96218610196615)) (node (lf 44535523139655) (lf 9150512885654113337368) (lf 44535523139655) (lf 44535523139655)) (node (lf 108807751488355205487820840) (lf 8855446063959214129210) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3154255887) (lf 3359067) (lf 990902975072010314) (lf 3154255887)) (node (lf 1071961176664260774) (lf 1135024766928781398) (lf 1044938474622779448) (lf 1071961176664260774)) (node (lf 8929188018558074372242) (lf 9150512887853136592924) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040911055) (lf 136354475212896) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268893331) (lf 783715955024183312) (lf 846753699786588172) (lf 10268893331)) (node (lf 1107989974220161174) (lf 6862972500923845558288) (lf 1062977068562481256) (lf 1107989974220161174)) (node (lf 104576584825607806998102042) (lf 1116988373152940076) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986667575) (lf 122606687084582) (lf 7986667575) (lf 7986667575))) (node (node (lf 221207) (lf 1116999920441557020) (lf 8560136008302017871892) (lf 221207)) (node (lf 4362575929) (lf 8043483061248158040088) (lf 4362575929) (lf 4362575929)) (node (lf 8657838173) (lf 1135039055815114796) (lf 8657838173) (lf 8657838173)) (node (lf 1139548161054572732) (lf 860278799299035172) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 1004413780195098684) (lf 13356032135)) (node (lf 7046897705) (lf 1116998271643877440) (lf 8707908129171172032550) (lf 7046897705)) (node (lf 8781650092566125297806) (lf 9150666008041444212760) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1117024664621465768) (lf 7896134310629814681664) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5435957261) (lf 3490145) (lf 990907373118521426) (lf 5435957261)) (node (lf 7583670313) (lf 6198790635077291409424) (lf 1062960569982206008) (lf 7583670313)) (node (lf 134704470319301) (lf 92364077367336) (lf 134704470319301) (lf 134704470319301)) (node (lf 1085498367919587536) (lf 1117010363385823308) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3959660571) (lf 1008913528579162128) (lf 1044942875085570060) (lf 3959660571)) (node (lf 67624059232299) (lf 7600896307069098344464) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725987057755) (lf 1080966172666970156) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528306077753) (lf 1004406080392364044) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1564815) (lf 1335340) (lf 6936723459416915230756) (lf 1564815)) (node (lf 116561454579844) (lf 927825091356885016) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925349) (lf 8855301942174068244526) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 990882084351082532) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 286739) (lf 3457287) (lf 936853736994242598) (lf 286739)) (node (lf 15100813465) (lf 138549404860460) (lf 846766893926121508) (lf 15100813465)) (node (lf 58829174317131) (lf 9150404799263056248856) (lf 58829174317131) (lf 58829174317131)) (node (lf 7852564517) (lf 8265123225404600696878) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3162443) (lf 120959433171036) (lf 11476770955)) (node (lf 4094009387) (lf 113262784528460) (lf 909834888814346290) (lf 4094009387)) (node (lf 132505178595473) (lf 8043564128240474112028) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727060930637) (lf 14630469708) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013756563) (lf 3342701) (lf 1099008059235991647) (lf 12013756563)) (node (lf 12685041829) (lf 7822122127965194256400) (lf 7748524327043827548220) (lf 12685041829)) (node (lf 135804116066455) (lf 105564391079976) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867123) (lf 8855446074954330406990) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 51131384569869) (lf 927848735823216664) (lf 8707601874500905631764) (lf 51131384569869)) (node (lf 33539064438813) (lf 136349106503696) (lf 33539064438813) (lf 33539064438813)) (node (lf 105181121531399715324264476) (lf 113254932774956) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16846250171) (lf 738671709124853780) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 1004423674591936554) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 12215148598) (lf 9002857874867945439268) (lf 88255274378863047984037892)) (node (lf 51132727140427) (lf 136349643374616) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040927463) (lf 9150512902146787754038) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017453136196747268) (lf 3342673) (lf 1004418178912763974) (lf 81000834017453136196747268)) (node (lf 59927477723173) (lf 1135020368882270286) (lf 8117504239017405317170) (lf 59927477723173)) (node (lf 102158438020455122562727954) (lf 119857237147676) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138554371817700) (lf 136353669906516) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10537345173) (lf 3539325) (lf 9002749775282748817420) (lf 10537345173)) (node (lf 31339772796967) (lf 864770297587662864) (lf 945866985576218698) (lf 31339772796967)) (node (lf 1549304248956272724) (lf 8855446054063609479208) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 136905641205973) (lf 9150566962934502342742) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 103914386137229) (lf 878304192388087836) (lf 909808493555810324) (lf 103914386137229)) (node (lf 16980091037) (lf 9150548910053085855760) (lf 16980091037) (lf 16980091037)) (node (lf 1135030266232471708) (lf 1080980466318344236) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852675792886373586534460) (lf 1004417076045676564) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4764852231) (lf 3195179) (lf 115455096930360) (lf 4764852231)) (node (lf 8486322024707362447522) (lf 1116999922454822970) (lf 882803394639970342) (lf 8486322024707362447522)) (node (lf 100949364644900102929465358) (lf 8265096191712208519192) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13282196226605860028456) (lf 113262583201856) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5301985295) (lf 3490139) (lf 1062960569982378058) (lf 5301985295)) (node (lf 3154485289) (lf 1135026965952036954) (lf 111063828348984) (lf 3154485289)) (node (lf 6241820755) (lf 8265105201110486532124) (lf 6241820755) (lf 6241820755)) (node (lf 1974385) (lf 138555109113976) (lf 1974385) (lf 1974385))) (node (node (lf 12282159251) (lf 878304191582781456) (lf 1044912086343680012) (lf 12282159251)) (node (lf 35737953558553) (lf 7600842263873569800208) (lf 8117504252211544850506) (lf 35737953558553)) (node (lf 138003542139083) (lf 100060658843692) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130743) (lf 122608834625599) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319067) (lf 819747502097350696) (lf 945863683820109844) (lf 1319067)) (node (lf 106115624304800) (lf 756688303235072024) (lf 106115624304800) (lf 106115624304800)) (node (lf 123709958095056) (lf 9150404811357684154414) (lf 123709958095056) (lf 123709958095056)) (node (lf 1056863) (lf 1004396186398179364) (lf 1056863) (lf 1056863)))) (node (node (node (lf 10268844165) (lf 3391803) (lf 1004423675799896124) (lf 10268844165)) (node (lf 15637749925) (lf 1597516) (lf 846770192461004842) (lf 15637749925)) (node (lf 53331750412365) (lf 8855193845887406506012) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315742763) (lf 8265096213702441074752) (lf 7315742763) (lf 7315742763))) (node (node (lf 14026940559) (lf 3195235) (lf 1062964968028889170) (lf 14026940559)) (node (lf 4362412049) (lf 6862873421732043227152) (lf 1098992666072973368) (lf 4362412049)) (node (lf 121510330671253) (lf 1080956277062205480) (lf 121510330671253) (lf 121510330671253)) (node (lf 132506990739664) (lf 1117012562409111628) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 10537361547) (lf 1134996725959720976) (lf 8707754992490189996044) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 864770298393133072) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605901) (lf 105558217064492) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905708437736) (lf 891789698409218060) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 2214830105) (lf 5100822572) (lf 6567806592340562624548) (lf 2214830105)) (node (lf 56630687948871) (lf 1008889885857513496) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925351) (lf 113261375242286) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 1062939679261450276) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 1004423674323501094) (lf 1204357)) (node (lf 8265006124671490523280) (lf 11678277678) (lf 936838887815708708) (lf 8265006124671490523280)) (node (lf 99739700883462732043010058) (lf 105563317338136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638241445) (lf 9150666020136072118318) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476885643) (lf 3342667) (lf 127558315704424) (lf 11476885643)) (node (lf 24741897609229) (lf 119859854393420) (lf 1044942877635706930) (lf 24741897609229)) (node (lf 131955422773392) (lf 9150422815860589019164) (lf 131955422773392) (lf 131955422773392)) (node (lf 110016824881924623630630988) (lf 16912449612) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1220629) (lf 3178869) (lf 666609714423037964) (lf 1220629)) (node (lf 16443138213) (lf 9297861653864642740240) (lf 8560226102284798001212) (lf 16443138213)) (node (lf 1108007568553853078) (lf 8265006128515753967656) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13724918087124272316500) (lf 9298276019115222040654) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 85837127663781805736280076) (lf 981891931351760920) (lf 6936741465019331723284) (lf 85837127663781805736280076)) (node (lf 68723839311917) (lf 1080943082922934288) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053766869) (lf 131948912148524) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727732084829) (lf 1004396185324437524) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 107764085678130) (lf 2483200005)) (node (lf 15369314469) (lf 1116999922186387510) (lf 990899681167638564) (lf 15369314469)) (node (lf 51132458688525) (lf 981868287690899480) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911047) (lf 9150666024534118629430) (lf 16040911047) (lf 16040911047))) (node (node (lf 702640716170477700) (lf 3277139) (lf 1062958370959122502) (lf 702640716170477700)) (node (lf 3154468903) (lf 1135023667417153620) (lf 8560235103986494619698) (lf 3154468903)) (node (lf 118211795902611) (lf 927827290380402716) (lf 118211795902611) (lf 118211795902611)) (node (lf 7449927727) (lf 131955757547606) (lf 7449927727) (lf 7449927727))) (node (node (lf 14295441557) (lf 3441023) (lf 882798994848563212) (lf 14295441557)) (node (lf 93696104730989123407855638) (lf 954842291477250064) (lf 990906280384888912) (lf 93696104730989123407855638)) (node (lf 1549304248956272664) (lf 837765192095219756) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980549861) (lf 9298167937122211463254) (lf 16980549861) (lf 16980549861))) (node (node (lf 6936696433977169445004) (lf 107212853313564) (lf 1044916484390191124) (lf 6936696433977169445004)) (node (lf 516155) (lf 9150593946049359642640) (lf 516155) (lf 516155)) (node (lf 778327) (lf 1008923970718318636) (lf 778327) (lf 778327)) (node (lf 139105067180253) (lf 1004423673115541524) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1171591) (lf 3359023) (lf 129757338239032) (lf 1171591)) (node (lf 1384489) (lf 105564055633984) (lf 1044926379994841126) (lf 1384489)) (node (lf 114912858300559) (lf 8855401009271242670104) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905372803301) (lf 123158187999296) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13892722831) (lf 3277149) (lf 945870277333106768) (lf 13892722831)) (node (lf 4362461225) (lf 1117015865977405536) (lf 127556503011384) (lf 4362461225)) (node (lf 64327135158293) (lf 9298140883638609985564) (lf 64327135158293) (lf 64327135158293)) (node (lf 7584194665) (lf 1117005965339246668) (lf 7584194665) (lf 7584194665))) (node (node (lf 14429905047) (lf 13087408144) (lf 7453331359479384997900) (lf 14429905047)) (node (lf 66524279136281) (lf 8855220860888101011472) (lf 8707908152260916215888) (lf 66524279136281)) (node (lf 9224371956933029675210) (lf 1116992771199516716) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781943) (lf 1004384090159480844) (lf 16577781943) (lf 16577781943))) (node (node (lf 1826977) (lf 95660598984739) (lf 9002902902068126203924) (lf 1826977)) (node (lf 614467) (lf 8855193843688383250456) (lf 614467) (lf 614467)) (node (lf 843877) (lf 8855274920576303972398) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 122608701177892) (lf 2056439) (lf 2056439)))) (node (node (node (lf 756688309946728580) (lf 3375425) (lf 1099000917242314812) (lf 756688309946728580)) (node (lf 90068884478223274941366282) (lf 14362894422) (lf 7453331375972059414570) (lf 90068884478223274941366282)) (node (lf 53331750412305) (lf 864776894657429532) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846266603) (lf 8855401031261475225664) (lf 16846266603) (lf 16846266603))) (node (node (lf 14027071633) (lf 3342691) (lf 1044956066809110620) (lf 14027071633)) (node (lf 11216124835161132335144) (lf 7600743184681767469072) (lf 1044956066809086008) (lf 11216124835161132335144)) (node (lf 990909030104334484) (lf 95668786282536) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7718199347) (lf 1135030259721961548) (lf 7718199347) (lf 7718199347))) (node (node (lf 14698111123) (lf 89620398571544) (lf 8560226075896518934540) (lf 14698111123)) (node (lf 138001394393259) (lf 8043645186436697161744) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057749) (lf 1080969471201902636) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712106216) (lf 936825694683004940) (lf 16712106216) (lf 16712106216))) (node (node (lf 2214797329) (lf 116561319460908) (lf 7674611236765148987428) (lf 2214797329)) (node (lf 12027664488512300269574) (lf 6862972505321892069400) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1990891) (lf 131953073193006) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 860280998456541222) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1099000915765919782) (lf 1204359)) (node (lf 417827) (lf 963877534318641198) (lf 1062939679261130788) (lf 417827)) (node (lf 129207314800843) (lf 9298023787849274884120) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443547845) (lf 8265006136212335362102) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3457359) (lf 134153573490804) (lf 1155085)) (node (lf 59926403964941) (lf 138546787221539) (lf 8560181060790966075442) (lf 59926403964941)) (node (lf 1728595) (lf 8265006121918684200988) (lf 1728595) (lf 1728595)) (node (lf 110016824868412175078228012) (lf 123159127523406) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10182981046450943836164) (lf 3252619) (lf 9002677717688710758412) (lf 10182981046450943836164)) (node (lf 16443220117) (lf 7084306408210998558736) (lf 8707908141265799938108) (lf 16443220117)) (node (lf 5839167513) (lf 11274911784) (lf 5839167513) (lf 5839167513)) (node (lf 136905641320661) (lf 8265123246295321624660) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 121506572230805) (lf 1116982327987077144) (lf 7453286327881157722132) (lf 121506572230805)) (node (lf 106115557187741) (lf 9150512881256066826256) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890928797) (lf 963883575726948396) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727329366077) (lf 1004406080929234964) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1613957) (lf 3227941) (lf 1004423675128807474) (lf 1613957)) (node (lf 30239724216359) (lf 102265520750650) (lf 8117504231320823922724) (lf 30239724216359)) (node (lf 59928820162573) (lf 7896134288639582126104) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 9150449853951027707962) (lf 15503777959) (lf 15503777959))) (node (node (lf 85771370446980) (lf 3211609) (lf 936859779543466058) (lf 85771370446980)) (node (lf 131403384971431) (lf 1080981571400237142) (lf 9003056040948131495986) (lf 131403384971431)) (node (lf 133605092909203) (lf 1134992876326453276) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194319) (lf 131956025983066) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237015) (lf 734172510832263184) (lf 8707628891700623392780) (lf 1237015)) (node (lf 135801968418983) (lf 1080943082922672144) (lf 1062964973934575698) (lf 135801968418983)) (node (lf 51133398212635) (lf 927837185984806956) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023543) (lf 9298239996915272777818) (lf 2023543) (lf 2023543))) (node (node (lf 8117414155484147122316) (lf 981891931620196380) (lf 7453331363877431509012) (lf 8117414155484147122316)) (node (lf 1564859) (lf 9298275985030361579536) (lf 1564859) (lf 1564859)) (node (lf 1827031) (lf 1080987063388209196) (lf 1827031) (lf 1827031)) (node (lf 139104664395965) (lf 1062972117538930708) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11208351879) (lf 3227955) (lf 107764958855228) (lf 11208351879)) (node (lf 7046766631) (lf 1008911880586788928) (lf 8707709970787567370278) (lf 7046766631)) (node (lf 113813078204559) (lf 9298140881439586730008) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117024664621465828) (lf 927847081589702720) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13892706439) (lf 3375457) (lf 1044957723055947856) (lf 13892706439)) (node (lf 7583834159) (lf 1117024662070427760) (lf 945864778902454328) (lf 7583834159)) (node (lf 64327672045589) (lf 819747494782402600) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507192107241) (lf 1117009263874179148) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893333) (lf 954870333050617872) (lf 909834886264209420) (lf 10268893333)) (node (lf 66524279021593) (lf 8855256889685120040976) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956382669815962) (lf 102259682132012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528440393785) (lf 860280996711710732) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1826971) (lf 105564055535660) (lf 9003001981259928535060) (lf 1826971)) (node (lf 1663171) (lf 837753097467297816) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 7822284274044454305838) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 1004413778584485924) (lf 2023663) (lf 2023663)))) (node (node (node (lf 92369178460294) (lf 3522881) (lf 111063829307466) (lf 92369178460294)) (node (lf 129204361715851) (lf 15033983072) (lf 8707773023381373927466) (lf 129204361715851)) (node (lf 62127843418129) (lf 1080949679992438812) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040943787) (lf 9150593972437638709312) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570207763) (lf 3260777) (lf 1098999263142862940) (lf 5570207763)) (node (lf 11289920815357025861650) (lf 8855121781696298680336) (lf 1099005860212703288) (lf 11289920815357025861650)) (node (lf 1761367) (lf 8264925063722461151272) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 7896161339924160348238) (lf 16443662515) (lf 16443662515))) (node (node (lf 8043618171440365453450) (lf 878304192119652376) (lf 8707854071681992327180) (lf 8043618171440365453450)) (node (lf 9224227824150620029098) (lf 9298023783451228373008) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057693) (lf 13825065004) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255135803) (lf 990868890211549196) (lf 8255135803) (lf 8255135803))) (node (node (lf 6509830161) (lf 123158389325868) (lf 882803394505752612) (lf 6509830161)) (node (lf 127008023109831) (lf 7600842268271616311320) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990819) (lf 1008901980485681198) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 122606687027238) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p35631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf049ed54b9808a4e52a5bc049272d52d636086ec9243245c38b42c9849a094c31c82c8906320c40e648679242219aa59c6c10dd152c610683cea95f208c48d54ad8c360faaa55c6a30d4a1802a54c17b27750b0e3f482c303d5529e033863f0811529606e80d9005d528e1e0874f02960d1aa50c59d0ba1527e17282e716f5527626884dd239d526e3c2859b0f8d131e1f084c6a9330f0c06a93bca92f088401e947d0bca0302a4ac2210c6a50c40098252a92705ec06881eaa9231844332548f83ea23ac0ca882d910220b2a46c78706fd522e31a86649a0714ac293851d18a9302635e86bb0c012f4e1e0814b06852f466048d0317a60d445e84d0386ba0d5c6814c0986be0d541ad8c08a89f18d43304e238c46513a5ecd1d509a64d02263c709098d0d4e1a98bd899470f841ed84fa992f388c6518c9707123202a44c20f02c5131e08984c6983b307466d8575197930762bc85831de9305660e8c1507122fcaa43ca690716293aa3bc3df0d0a1802711d4771af20e2c6b44381877e0e02683c20f0ba1303e33780850bc609dc47b885590ea21521a9c35306b20d3c68343539a360d4c7114bd9981e2f641a68c1ca90b04242645483a8f251f2a40cfe9099e3f92a3fc30d005e09ec0bc8382a8fb016c129547b8b7a16fc26154798c7a18e43f442fd843e0bf2a3bc38f072a38faa3ac3e10212131aa39c787070151c61f084c6a6d71f8c3f0936aa8df088c31a824e879b0ef410683ab07990e0e1df8382a8db0efc3c38382a8d71a1404d8288a8d3168424e42cb87860b2a9c2c3bd270944fe89f91350526456a89fc2a9051e44fa9bcc2a726f1519e16394658d921b143005463843a021413c54619702329c0518d7ca8bf14942918ec6a8bb45948b4843522bd516e21e8433266151663eb8774a8af3bb477d85671de551560a68514a8a710dc9a15451843a022413c48b7a7920472411c8dd104508c63078219116e22c448889231082245c118835f0e2d513e02580c0a89b17bc2f88792a71318fc9c444678b76123406b8466a89708541e7544981aa03e2a23c3ad079d51163f883c8a88716cc3fc84810b95510610883cea87f182c3cf869ea87b1834337821d010a4f7413b884d107550ee42d881ea87308ec3f4543787ba17042df8408a86b022413b485b9246216a2eac5bb042a1752a19c11309950cde1dc8336a863185c060542f80860302a16c091084d50ae2df86b1285300bc0b681ea90af24cc42b542791c2209e495882684771e0c3c086008183088411d40bd817a0054060425184460942a12c09108514e261119388a83f4ceca0f932ca8471a042148425004e1e2430043d1877a0f42a10c1690a89507e21c9160a75f170407093aea83b0244215541b8f1212e42ad5419a67611048b054178c2219e4355541590fa239e47488e6a82701049da802ea8231dfc0b5836ca81f0efc3c7940d8d761fa2a05c5bb0b3e1742a04c5bd077e1e443f443e980920fa20e0c21507a106fe0df81cf03814fb62f193ed0d3d501e3048230a80b18b402983faa80705d4017540181e601ea9ffc6c10dd54ff607980b8a7f71e1c3f453f9836a02fa9fbc21904614fd6484883ea7e71e74220869ea7e31f0435653ef8bd6179420253ed920a248c47653eb8f3a137c38c53dd843200d49ee53e984320a5411953e78cde0a7c34d53e58406058a9f1c0b7033a069c0f54909923e24229f0c1ab01e202da9efc79f0e314f761588232a7b71d640ab8346a7b31b3c24b488f911e248c41d53d7805200541f453d582c2057c0f553d38dbe1fa29e8c4d701fe047a9e7c60f04654f363ac81570a294f2e08f93c9908220864888820a78f1db43f453c5808a0fa29e1c6bf0dd54f060e981d105961f7c1a453bf8cf618040148288a77b1b0416553bb8f0a156a040c08f016d01fe040801300fd4ee62dd85d4a76f10c49cf46a187be4eda34ec6a10bb21a729dbc685013610a29d3c007000a4e9a9dac105020607aa9d9c6150c36491a9d8c3db0c360fa29d7c6cb08cd4eb61e186cb05954eae1e182c8a7531704365846aa73f0024001939ea74f1bd417e53a58b82119a445c8dd1115220e491888e9003200444148999052245444c539787b64e5a426c92310994e8e442889090d705340f5480d901a21aa403c807116d23ee004800107f318a41fc4803900623ea442c80311094e861ed862307d14e7e3368418a73b1d94325485d9126247c45a48499092249442e539b924a21229ccc6170c4618749a353978c3e13cc1f5539587b618541f442c587860b129c9c3db07d1217e4248925109d211e491884690a3217c48f8850a723239440dc91510351ac60a88155005d1ab635885e70d59054e0a9814f005d4e3e0a48147005d0f3e1de83cea71b1e140b9855aa7171bac30886eca713019c1295387873e4e1610383cea70721b44998926a70301ac038802ea6ff0a94151828d227d4df611182bd05054dee92582ab225d4de6155829124f54dde29485270a3631629bac6db0db24bf29b9d2d5086e4b3a61ecc3d1dea148c773537182de05cc215536fa59e10e496c536d8c0e1d9c389536b833e06a40f5536983a6076c0de422f843208ba9b2d36526c24d9e748848117014d9674993639d8a11f45c6536188f611c474f535f80be018c0f5535d808a0faa9adc2010791) (ReplayFast.packedGroup 6 0x54d60a68516aa270e4ca89553391922272a36c17128d954c60988162aa5f1d443f4552d881a54ae35c844eaa531e2c1c095278e061fa2a92c64b2a47200c41e552180ba01e2a8fc7850b261f22a8ec1670716065aa8dc1f12a320e4c3a255198afe1fbc2e555178fb20e0aa8ac1672a271df41b755118cf60a1289cc2a3227121ae2df886aaa1f246443c550d825a048c01754678ff2519ca21550b808a0f9aa84c2c505961b1414455078b261742a82c77f081a1512a81c153069111460678450aa0311b42e754ff8f22157a9f4c55f0aba12cc2d747458efa059c1db857f0fde07d42d988df11c221b4413891906de0db40ca81970f561ea49f480850cde1bd407e80a50d362414426885b107209dc17e87450d6e23c2a7ec14b068d53ee894828d227153e602080b8a9ef1e2c0ba830b07091fb634787ed0b0e05a43bd840d0f5653742a254f58f5620b6416892ea9e70ac489c54f182960d22a77c05b04a153b63f7857b0d2a53aea3385caa9d318d412854e78c360f92a72c2090b42174aa71c209277153860b9855ca9bf18fc20354dd90ea24b2a6dd3f50d3d533e0fa94cea9b3080c09881b8a9af05f43c8855ca9ab04640ca54d381aa4eaaa68c5a1293d533ea219427032d533606a949ca82b50542e554cb8296058aa64c167032d531e04880bea98b065ca1385caa98720ac0cb54c184261742a50c2132771527e10485d0a93b1b049d554938d964eaaa41c63528f951fe30a83e49053206c41454678f5624644705453877a0702a22c12702c550f610383d0a86b015c02c81ea906b202441a54238c221982a10c20d07a150660e688f4a81b1afc23454078d7e1b9a9f9c77b124923ae36082c690e721cc47553eb92321eba9f4c7a90c161eaa9f1c22728fd0b0e1e182c2a7c301049f14c0f843a303a164c22305914f3e1e19466a783088ca414bd9a93a2f629dfc225277d4d6e30593ea97a3182c9f9493ba8324cda49cc5bb294124de171949e926b16f4a4949338872514a3c1c78328190d4e5e8835292630ed4a22492b856250f2494c673286924962da9420924707549e043f987aa0fe248fc037279d245630793e891d30864a0348dd80724f82467c3df284508ae10c822a84f3087413c4277843a09da20ec3d70839172e2d985ca87eb0f541fa43fb87aa0fea19cc3b90671090610d82408487086c121441987ae106219dc3b906750aee1dd82ba845b08641164233843208ca17fc21f05fd22061da935a87930ed41e444ad87b212b21fbc3d507ed0ff61ea83fc89530f6425444b187b212c2255c3d9095515062da85408a8b16d42a2444f8b72113a417c881105d21fe440887e90e7220443941cd91d20732415c8e91055228647488a090eb23a4467481d91d22072008c8750021211643a8844903321d440c486390ea218a404c8dd1011236646e88d8918b237446248ad91ba22b240bc8dd102d22e646e88b880ab245402a4913922a244a44fc915113d24664958928919324ac464486f925621ba478c93311e1202e499880a918f24cc463489b9266226a436c93310d9219649988649223244448c48d79222235a461c9111185235648f88d49153247c4544893923e224a409c91f102522fe49288be914f24944534859924a216241cc92310711ffe49187fe9163248c45847d592721f5247bc9350fa923d649d87d491e724dc3ea48f192621f522f1c8f30bc523be47885e291db23bc2f1483991da178a41bc8f70bc520d647a85e2839b20dc0e64833906a0732417c8390399203e41981cc901720bc0e64055901e0152008c80b002120264048010900b201400847ff8ffe0042a5fc04909de0faa1b6c3b706d90dbe1db836e8a8f16d42a345438b6a150a226c5b9089911462dc8450882f0f5c20b441b87ae106a20ac3d7082912be1ec84aea95b0f6ca5654a98b7a52a2a4bc269292d52561359494a91b0efca4653bb8b7a4eea683c5bb1a0d51f6111947ca6bb0f6c9ae54558b7e5152a3bc22528ed51ce1df9472a90b0f84a42544383fe510aa28c67328a151261089448a85b0f7ca1654338e1250caa0ec3df28394f7630693dca8170824a0553ef80ba4fbaa08c3b7282150961ef9424a80b0f54a0243e987b60fa29e2c3db2789506e2de941aa77b0f0c9de53b38c464eca9c6c59b27190b1e1e182c6859b0f0c166446b8b8211aa141c22505050a1e1128286850b089414254bd87be4d722abc5bd0aad0f9e1ed83e687d70f6c1f543e587b60f92216c3df0859109e1ef8426884b0f7c21244658b821192231c5c108c511a62e08468868b0f041a2434987820d221a5c3c10695130e1f084c2870b0efc1c2437f877e0dfa1bec3bf06f9094e1118252849f088c127425584460952144c22505114df6049937c89970f8426544c587c21312126c2230499101e1ee84068a3316fc28c45178b7e145a28ac5bf0a290d0e1e08342868f0f041a35387877e4e1a186c22706190a2e112828a88130f74204440587ba1012200c3dd0801100e1ee840288530f7c214442b87be10aa264c3e1099114462df85108a2716fc28943cb877a0f2a2e8c5bb0ba1157e2de855e8ab716f42ad45598b7a15622aec5bd0ab94dc61ef93708b9f16ec2e745d38b76174aa53c3dd294d52ee30e942ea8f70f84a3d546b844a51aaa23c207288d4f362df93cca7b7)) (q (ReplayFast.packedGroup 6 0x30147e38e3f2036183480082af1ffa0984116883b109a304471f901b20020abc6028fc7077e0f0c1de8f5b006a587c69c8d5b1fee02c4b1082e118e538fe71f9000845708ac1308ffcac0308ac40980aca74f18449c94e3f855e0efc1de8d5b2c5a581a157cc051f8e0abc14a962e816330147e3860d27ba5884421883f102e242470d80b107261a7a70dc441202a400c30a962298e730147e393dd107e242430686990f3e586c80e4c159d060d5c7104c11877e0ef46ad96352c0d301663980432c7231ccb1a8ff71ffa0efc1e087e3077a40646028f9306420c5418d901d0ee23fe48008767192e0d9470d812f1c7e0d3c60a4c059ffa3044602831d078e4002602cc1120323ff43f1901d0ee2181c3b396011ffa0f0c26e83c720020c3c7fc86f52c521c5c48b885b274e0d3cb1282d105d22d6403a8c04ac4b2fcc6a3807505ba2d02b00ce232005304608b901918e658d47fb8ffd0fce1f8c1de9601182258941479641200203cc18e900f0dda40743b886db0ece3a0ab12cc732c6a3fdc7fe83bf07821f8c1de8d5b1a960d5c6bc8771062e0c74b128ff8ac83406463996351fee3ff43f183c3077a0a3c800831d203a1dc43b3963796fa0b4c6f44c11877e0f0c1de8c1117f209d45f05635877e0f0cb0c4c739ffa0efc3f183c3077a3d6c639831d203a58d4b1b963b20321dc43b38e3f1bd209d47fb962d0556406ab1dc26f007a50c2b1bd6351eb631cc18d8f9300660c7480e830f1ff23ff4b1b96290c16406cb1682911fed58de18e901d063613747c956359eb631cc18d8f9300660c7480e830f1ff23ff4b1a963b2c6e40643039629099a400cb1fc04b2c7b188c1f5563b863a40747fe83c1077a35e46a5876706aa40641378ce2ac6b58d46395637a006012c9ca5635863a583a639cf5b1ffa0efc0ea81dd07820ef480096372c6a0c847c981b7031231cc63a8c7706a20e3464b872d190558d67ad90012c6e3ff40ea81dd077a58d47c981b703120f1c63b5635a03a3d6cb1b8ffd0fc6011cb1c90190ee21d9cb1a563984de50c2b1ac3bf077a325cb1a812f17e558de159829b2c5d58d61e083bd2c6735e4b18c34f1aad58be80d8ff72c5b0efc1e19510ac531bd407e962905fa218442d8823122e04741ae8716ac530d441a79628ac5752bc08e5629823a52bc38b4e25a0023ff480e87dd07821f8c1de901b0f8a1e7c71283550ee63a1ab13c6d70d3558961b29000ac4752fc8015621877e0f0c335866d0516026c805561f86ca19bca31561da8fe400a409c813107d586ea5b9002ac33023c1415617806e585608e93c927ed584e3198406ac231bdc08084acac1f1f8c3b9560d84661c5cb05c9111081582680d82b11eb5581e1b28ff6ac0b00fc9c956038dfa5212b00c1e303aa058aaffc7e30edd57f609b8162abf70f041e195f980b60932afbc48b27715036247940cabeb0edc3be88f0abe7219443b55f1844a088c16355ef8cba1ba2a93c7072a4d57b63be87aaabd700dc11555e9814a07c40cb55e78c3e4f12af2c2130922174aaf1c7230e6a5192af0c48d2771577e10984912771577633d86a6abb707642af552b819e54aaaecd4552baf1f7c37448e791ce21d42e581c30a8957560be87910ab5574e3958772aba30344069802eab9f05bc0b695cd80de01a401755cb82ce1df41b6534f8fde159c2e547478aca1034237934e828b1d1c0a28338aa2b0e6c13a9514ab930e6c1c98d66ab8f15fc0cb55c58b0e53d2ae1c845106d57062bf94f5872653d2adfc5671ddd55e61c99578ab7b054c0178303068d56ee1ce9508a827023c1129412ab73179c32f55b786ae05043a18338ab6b0aac152912aab670aac1529122ab634544151921eab5f491c1519180ab5b56b497e876926b156b63b2876b260156ae292852b1e3156a6615945fa8be3ad2accd599185d150e3bd8542ab4f055c28c55a58ace2f32ad1d5a11d7214b461355a18a42148c6175331a8ba24cc99841118a5a30f2086c111021a07aaacfc77d29d9335e2bd857d0aca335aacec13b036d566e2948eaeab33149c6125597a9fa052c1888162ab2b005400e807cab2708441e8559187565102ac7c171074606da0e0c3c103815636ac68bb708de2e7aac6c47d08e63c42ac5c5950ba556260b88382ab0f1e2c3c7938b0c01199e3338f40ab0b023cac1c67b050d51b61438093011e03e277cc3a728d919a6237847d1705199e77c846f1e2504d633385e50cd1049e0938135005d560601c80b6aaff12cc28a55678d96559aabec683051155ee3bd87aaaab355640ca55798d1e53d266dd57919b6161c77a55798afe15ec65e5577807601e2abac14f068555cea1a8078aae3227c472556f82ae145aab6c2f305da33c2a75c7ef29d555aea5282caaad30f841ef8558aacf0384165556589760452ab1d3af28d6524aa22c06d00e64e3ca22802eaac320bc451555f82ee07aaaaec1db2749556e4168196aab320ac43854f582ce1df4a7a8196aaaf20b43d4454382d2150aaaac80311d9524e0709492aaa71f743e4555181360a1aaa7c045295954a61df9528aa9b00eca1a802eaa9750d403b5549807e0f9aaa3c63b080d55164138196aa8723244705541905621f2a9fc05b005d1c0e381875aaa7b05b40b79380aa7702d4a15551382ce544aa9cc16d02de00baa9bc17503d5) (ReplayFast.packedGroup 6 0x39147248569193159c6488890a9ad70e646b5565d8482177c17e565bacba596c7e947638ec60472b2dd047061e3da482f96352cb6408ab37c847048559b63b88767192d59ae823965b81620f0c1de828f2cb559a62698ff8accf19bc34d5665804a005c05d5663803a02eaa6dc03929b5598600b80250171597e3e086aea2131844884565dacba3da29efc4d70de64f7ab2ec0b1078658d4811828d056e34eab2dc2b7078e34e217bc2b705ed59663b38716acaf0adc8115655856208ba5e8c66f17a1594e29d841aaca3009418653f5a7ea1a6a324c6290daa19229dbc6db0c9123ee22393b7274623eab27c2d305d2379ab26c6290c91592e17082f517f13bee37e9470816302c41e083c31df609b4a375649835e02fab23ce1d06ae396ab22c6110dca1aaa884c6e50cbd3bee05891091df5028605087feac870d5c1ae8d4aab8718a4ae1561d8bde1aba884c2692bf53bee8848efb212618247e94efba2123bec849560990ce203a83cccdd05ba338a82cc5ef0d4d3bee05891091fa6582482c80b12c3a442477d822d2c5a0a348114efb907a200c0588efb221241e49cec629273958a61959629064959064018646a0b302c48848fd32c12587482c8903108a4fdc1168037213e3e84b16831f20460a5482f50598162442477d90790c52192405891092c12427c30c86cf0d560f041e185ef20b158e630c873d0bee1a9ab17c5e50bde1aaab14c3bf07825896083830cac4719e4a1256218c321eec39e561f8dfa042427594708d1b1a3441c5609a1263f4cb0490992bf6095c15286d720a608b2b0ec2572bf5586e214844507f158261e083c30c4e4162145c68501360a2aae1c6d70c914f66218869aa21302c4b0283c30782179482cc05b04a9414ea918648a03b19bc41c4c358eca3a52088d00f1dca044461a501ba01e30d480cc52d1dc9405600b83eaa01f13fc61e85210a4a30e2805c5ef0851400e2968f2aa003201c44448e98c1254944744fc78a463cf27c9c5250a5a2eaa5d7cbaf1602148c5db4f5b8b72033c0e64aed95da0d445784f49888a03949ec46698cd23a7c2398b8a9df70f041e1863f00ce095270dce1b0ed61da48844e1ba0a61d9482c43338cf25072058c7dd03ba02c47c98f49202a400c0248333201e386c21d843d085e406c7ad900b0c36024433c83eb085613a42ad4e1b81623e4c80183e901623e4c80194b70666403c7a487dd0fce185430d90190dce406c3e186d51df63d2480a80b11f261e743d190008667400c0588f9306664064602c61507d10cce6028fc70c12570c420891120063d2480a80b11f2652dc80e833309b2386aae1cc051f8e570c7ad80b11f26400c9ee901b2c0f186c1f455c381e602c47c990030092552409b813b29b701e49d3c01d01714006800831f20394d764218817015d3fde22986a09e9302c47c990031c7f012427783e6993b18a41fa469980920f9a058c0b10d3238fa639c5492839278602e84068d3302c42669003055f187c1f2422b8dae1a62058cc051f8e00dc4f080b1202a08ac421882318e508ae1578c051f8e00dc11542af980a3f1c1df83bd055e32748008ff705320a5c80d8f5b0f8206d41d840b1980a3f1c01b80b104324e9c80e860f1e924d7448f4f49a74e40741998c051f8e183c4f080371086210441189111e914e9e7fe9002a6bb0b8c9fb4ffd8c3e58127fcc15d02393d2608f87190f2a3d2271fc4dd203938963b284dd0e2d386e3b287169823187c6084ca58726356a058cffd180a3f1c058901904ca32941de8ce3016230141384ca5980a32947e340b1980a3f1c0588ca5a9b632766028fc72c6a58b4b0440b1816227846028fc7006e045c1de8e1b0bb6183c3069003203a406c7128e3f023e207c4588ff926ba327439c8ca4a6bb07540ee81b9202301149d34ca5a02a07541de8c9d194a139c2e89011193e159c2574ff9877a13b46b84e3f980a3f1c70d860f203a400c30180b11c7e3d2480a84ed07c93d260c083bf077a06341d890009c7f30147e3860d2036183c71f901c9c4b389470d4e3f8f761ef480a818d2001389626690030c060f9270dce25180a3f1c05880370466210c41189e118e704740ae8ffc982313b49ae43338dea0ccc7fc49e181fe03f480886b71ff11d8e29284ac8d6f0efc1e083b382261c24186436b8cf21a9a1b4c6152c090cce1df83c10de21bcc1868113202102c67c98e1b203630147e380b1063e4074307836906663d6c1588c7286d30c7c80e83bf077a1e543ce83b103664052199cf931c36406c60880b106223fe418f901d0dea30147e38ffd070e3d243ee83bf07660f043f183c3077a027c0d7963507623fdc3e182990ac234e44f08d5b1a9631dc1b58369066606644128e3f0c1e08643b1835511e208b435b95c29c3730147e38e1b2c5a536e1468ff69c37386c058831f0fc60ef471fc7731af1386e058831f203a1da47fe40b1980a3f1c1df83c120020abc0588ff90632041c7fe901d061a183c3788e1b1c7e536c119884112221da438b54db80624e9c8014e3f877e0f04083830d0e12404418c84d12039386e0588ff9077e0f04083830d0de230147e38319203a183c800901b0f3e386c42089110e323896266961c9c3730147e3901d0c1e40041578e25045931ce6088c051f8e4f7470d94da982319bcb108ff68163))) (q (q (ReplayFast.packedGroup 6 0x41f2209cd9319960fbc3f0876f2106428c26c87650a7a401c209900703ca16fc3f085bd1e462b3427a943320720d2c719832f2095104e315821b0eca136430383d70a764234b638f2f08261bc4225453da1461d947a585bf0b82529c224907c889720e449044498b7616fc2d885bd0b823a8c7638ec11d72112c22485c90b8e14fc29e85070a0a506282ec76b20b93c4602d807c9e1316fc2e0901f294e42f2209c5bb0b7e17042098f111e1215a42918cc7026252ba797c5bf0b7a5b226c9cccb219242441f791010fc25bcc874876f0eca364c2808ee7adfe42ca6c9c5bf0b7a17047978f09081a3b9a66ac049295933462df85c10c5618a480b94a72165332e6688ccb296e424484184372d8a027c3ed85bb03ae077c2de908d0a765a7c77585770af23bc465d81bd0f7a42746c9832105623f5a665d6c5013e075c0ef85bd1f6e3eac0dc8fb30a7633542678cca99ab3eac7db96c51f6614ec21b87db2d3e16ec2de85791dd5334604f83ef03ae077c6688fb71f5606e48838087086e133466a88b127a23e4401a939f1086205c057818f1f4a3e7c27383131f6643e47cc53d18e660c747cf8f9d031e1dac6404cd58e6616f441d939f1f220c747cf8f9d031e3e942738fb30a761dac66a539f8c1200d4119510799a2441c1538f9ea20f0c741518f90a1f314ecb3b4cd189e6424426684f309d6334481390830ce6423429d90f899a313ac27984cd19a242748469083212214ec33690f9aca622544039677063240e2668c61921da13cc275809f0b7e075c0ef85bd037a4234841909120c614ec0c78ccd0e663342876c7bd2d39425e2de85c128590fbe1f79096a1bf16ec2de87bb0b550fbe7fe83eea19b14b4ad550b5982216ec0eb81df0b7a52dcb6150038f7e16927e3cea70a463aaa7c2c6f318be4f421f7d097200616ec2e083ef21be3f1c7c2901981e612527e3cfc7219a10e4b7d4fc78b7a1704783d04108490fbe80183ef1f0a10cc21f901887df400c1f785bf0fc216f42e0942d219a10c4217910721f2553c270876f1f8e43b420696ff216a1404783852d1e114436b6c8492a083179cb024805900e2012801d04107de16ec2df9002a0830fbc0ad85bb0b7e1f843b78c3ca0335b8c86650038a4a40627e3c3ef0b7616fc3f085bd0ede400c7e38f2ea00716ec2df85bd0a4a400a1f7c3ef212d40562f382889f770174a1b43ef87de5c0487643efadfa5c0c886860b07b65b4c866866d07ae5b5c2df85bd28665bcc8208fbb043e1bd407e9015099a138487c843526b65bfc48b891b216a220c41c882307de4e7c08e50158b7a16fc262947b0bd24052b81d70121da139cb625701adae140485a96ff8b7e170420156fdadf6425ab0ec5e52c395beeb6a9106adf3186c9e256f78f7616ec2de84f10b495bd630d94be99a316ec2de8cd10a423352b79c4e92d8d5bc60f281d702c52f4614f8bd0addf16fc2de85c1084e109401285f709955bb618d87c8add716ec2de85a4add313bc2d356e78fc21dd2216c5bd0b82026c342842cadcb1efc2d456e3ad76441ab70c44b0892506262dc5bb0b7a52bc2068c5aa95f16ec2e094aeadbf012c9d056dd875e1f12b6dc5bd0b82109c21280150bce0faa61dc46f08ea30ea622cc3308f63112a57cc430a42311a632c5bf0b7a5afa62dcc5b0a42317262fd4af0e312f265e48c6518b615fc62f4c658ad215cc63256d1875e1f1a783c5bf0b7a16ec79585c11e0e3b94a1696d0adaf5b5c2df8e8cadb35b5437456d7adae17042df8e9aadaf5b4c86685bf0b7a103475956d58c365812b69c5bd0b82109421385e7002a4e4c84b56d1881a4332b67c67b0d5a0e8414456cdaa1e1ea2a2fc75d0b7616fc296945ead9716fc2de86f10de63df4b64c10909955b1e2df85bd2d815b1637e947aad8706dc2d356c182121312b5fc3e128655af67b894a71eb95aee2de85c12d7319e421256b78b7616f43e085a48807017420156b59b3636542b38d92ad67088c1108270a9bf019ca6f55a5874a51ca5e4cbc72b4a2f22a1dc4e707c93e4ea1d82fe975f3e4c5d756b18c0e389245cc36305111d8e41188b90ec55abe0298242aca7021c21b9652ad330ac448f48338c661012410c2ad2d312056410881480ab015441956ada7964f72b55c4ad00160fea800d00109515a7e24f85612d3d5aa61568232ad4f0dc414456a58f825a729aec60f055a4d7411956a38eca14bab50c7850aad5a7e2ab853b086e3b6ab4ec67b0d5d5a6e33d86aaad3306249e58232ad2f19e421456958e265a4e3478644ad231d94322568f8bde0942b46c6850855548e30286492a4608bab45c84527b91a6e21f86d50d353d26336843908325a247a4869aad13021c21c80acad0f16942d7968582e6157a9ecc66d0daa4f6220cc0870cda1062b41c66f053e518ab3fc6290a0259fc1fa568187f259fe80084aa883310e420c567d916e4f72b3dc7370f89569e3ac95a6acf3179c2f28453080a00742145657a73620f27d0c549290921267e9965b016240d47b48fa110920cbc82348498162096401b80fd0162595c424565d8c1e1bd49fb82fd10b620ea424d65d10764fdc2ed85d705fa2124120565d908e216cb2e5657ac6a595a724ce49204559de08086f7095d59d67ad88f4ace758d4811400d801a0bfa724c2b70161391633c86ae9933) (ReplayFast.packedGroup 6 0x6ec3e38c9884575b14399876b192d012e18d81df0fb60e0c1f787e1204e42448318321062a428c3b887c72072412c3d083650ece392a000c0012d7608ac209800107de1f6c3f0804b1f8a1dbc3b284111f6e1f0c220844b8f3a3bf2208cfc50eca10b47cb866f043a32f43028411099a3e942708fb307b21bcc225404b800208ac025841109da3e9220dc4e32d89012e115804b1f665b142738fa4809708ac0038f910c42127c20d84f700964e4a20dc22b00021046b6d8fa48457104c0038001085a0fbc2088fcf04563fa47eb96f31fca5204251841b1fe9128e30287650de62f44b3884a4845708ac7eb441187de104c3028001085a16f42e096df09463b7c20890270a7a423410e829f0cde0f644768c0f110a0ad42138425003a17bca1b907d0a025014803826904a1129e345864488233b7c208908c89475b7c21684a3204d12963ce871289475b7c1f784a30de23cbc2528f228947128cb6f83ef0fb61f8419087c30ede19bc14f821d0c0a14f484890a308821e7457093ec894b19bc14f821d0c0a423429e84a52121128eb6f84a2894b0f64220879d0de64fb2251c3ef0eca3c8a20dc4f32db5104e0008fbf000e3fc404f909d0b7a170421285e7085a52fc87e90310fb616ec0eb81df0b7a0c8488887c306360c541c19073037a410c1b287a11931104637b86f320720c64851422b89de5b6a003c0012d760fbc004883f12120a8c3048001085a1f942dd85c10dd2001c7cb8fbf0cde1a6c2498fae800f1f9437483ef000e08ac004883f12120a8c30485bd0b825b6c212866b213a589c22090908457002441f890910760a8c01a8609043216fc2de85c12dde109c2128083003a19ac2f7943704561b5cb138db91b7a3694501844121d2129c859422b908a182410c90f121720f64314909d106e13cc3799110800f1f9437483ef000e13bc3f286e90b76170424987e50dd2027c0f485bb03ae170407c9365210d001e004883f1212210c40b82a3006a18242dd85bd0b82109c2d385a5084a020c0c087950cd602ac07280e7093208ac871400187de104c61e80010432182401a800705460024251841108361f6cb7587c5216a427220dc5bb0b7a400a208c3ef0432182401a82a3001220f440182630dae10442e48f9508364352251c4ef21064274208c4390cda021c76f869f09de13c47e4400787de001cb7a8edf0b7616f4b7b96b70b4e0604004883b054600d430482190b7a1704841908d0a7a428c83183d7010e1bcc41c935d081f10442078da0800f0fbc278800688371d943234007adea001a018c845001300d430482a304c608ba003c0350c1214f485182a304c61d94a92822e8007124c8434001882630f440c80012dea43e4b7a90c515b500061f787e50dd200c476f890f00023f9487a908c8003000430280090006001c2df90830a7a19b421c86d70556589c48288831072106c37984a50946428c2788f1a8003181400085bb0b7e13bcb1f8fdf0cda10e436b82ab2dfe589c7ed86290a023b04799490fa20e3fc240cc413187a20644878ff1008e441e84e90f589de58f27e8c31b20e5243e487870d082630f476f85bb0b7a43d488382a71fa206cc3e085aaa20f1f6c0ef87e1008e0c6c30e80c1062a0e043859107054e0a4481051078fca07a433d8285277e092416550f99fae0c6c1539062a1eb104c4878c3d218b5bd40eb8fd706360f3c18d90630e1a0fbc3f0877120960f1c82ec7671af1243e2098c3d1032417448750bd9fea41de18d9076a0bb5bd456dd6f72145243e7f883212221206661e841307de1f9434486e91032243c27784f12145243e76f8adb0dae243a56dcfe5064243d2487c5bf0b7a0aac6d78db9094236f240cc413187a2b6c15588191fbe011cb1e908290330fbc302866d0872417440c890f2c4d417621c80870b7616f405781810b4d400e0d985a695b7104c61e84ef20060aac56d50038cda420a56dc413187a13bc84187e10e1a104c61e876f09de1f9434486e907de3b7c1eb84390c0a423429e86f30eca589c36b890515b620e27e4c3d710764234851853d0de620e234fc5bb0b7a210c41f8817121202bc34f81810f2a16a27cacf9509e242d48414fa786361f127cac1b30b7616f427896e49e9718243038fd71e470c848514ef58cf60a22777c32f200d3b7e27296c69b2719cc41c4ccb8c5618a47e494a71fb530f62098fab187a3e946c98cca9dab16ec2de84ed200642d2760c905120e200440183fb0a4219126c9c7e50b7617048864ccb9f5e10cc22385bb0b7e17047698ed50a023ecc28d84e11da11a5e36b8696987b5bfc7d34413813e075c0ef8ccb08263edc7d581b9187932f62df85c10c5618a47ca94a71f4d30f621b8fc507de16ec3f0876f0eca3bbc65e85691de9248665985691d8d104e6658d930826248476084372de61f842de876f187a3b7c29d84cf1e453b7e87a84d91dbd30f62dd85bf1dde30f477a81310ad232f2777c5bd1ddd3b066c98ccb0826248421b96f307de1d942dd85bd21ea14ec77585bf0b7a14847714e338eca4172490c3ef21aa38cc3b289209c671f843b74921a1aa5bcc86284d50b7616fc2de8ec11d8e3ae475795a10ad204c465945c98b7e17043158629201a529c85345c7aac2113a29fc5e10bba5aaa253c4a707e21ffa29ec5bf0b8218ac3149007294e)) (q (ReplayFast.packedGroup 6 0x405c224900d212e3d740dc818b195632b46588caf0a42159c4908cb50e561dba333c0070b7e1f84320853b0ede199c7578eb909c21404809453b8c3e13b41f54449800e3d1c08b85bf03ae077c80b8449203e187c29d943b1eba06e4809818b0a0232b2224c7e10c821c343b2876f089114ee84b900d0b7e16f4608861f202e50ec80985010a763aca333c765203d1726207842d885a1374851442d89a6103c26696c5211901563108054881f1334aa443d79116210a198c5bb03ae077c2de831d0e7206ec5e44265874e1f1a08ed3c90239001eb7f80070bca581483e405584d2012e01e80c0800f3eec80480071fb609a4711907c800f0154378869f04ca182410c8c6510320f647dd804b0c820f5c81480070d36425c85386730662104418c8f090de620e4188883b20ca0a54116400780aa1bc434f82650c12319440c8641000e00d40f443d780aa1bc47dd900900b6088c32083310002104434d803b020e023c01783db20f90cc602a86f118ca206434f803704ca18240f4d3f71086208c0c3c0ff2cd1031626b871680ab3eec804805b0b92012c3f281e903ca16c43f085bd0b82087c17d869f068e094c12a825704d23f6c9d58609085a429c1eb86671e1223bc07e803727ee20ec421885b1046205c48788190dee20e417e82ff11720cc434d82a3010e1ffc20780af015a059c0c380c500a922e621690a707ae023c45c490fad8a13347fc48b990b6087c41c82ff0cd622e2477d00904d23f6c304825705f6087c02586410002104434d84a510321bdc18f808f085a429c1eb87db03be41941c082a1045a20ec41c866b0511199e80482690d3e1f942dd87e10b82190438687670ee20ca4192811700021a6c04781af2b0203cc85586ed0db6199a41bd3ab04a91bc62df85c111dd17262df85c11e9e529c7a3411d806e04722d4c72b0b5514f60d885a6809718a43158641106e000434d890f1032012c26784d119a214f46088f08809718ac314890f10321a7c3208837009616a4132841100021a6c02085d70bbe16ec2de853d212e17249cb8f090de2245c48e88b1108a4fdc00284af0a7633440d896e8921f190441b84112de614f241bc62b0c521a7c3b587e10c821dd40f285bf03ae16f42e0811702ba058c4d0883701fe03f440c943311df40eca538ffa906f07940eb811702c618a4315869f02ba1f8432087750ed616ec63185bf18b2146c2de8c5d0bae177c2e0853d201e316c2b285c919a250b476a869b1e1200ccb158e24903316fc2e09013294e42ba378c5d70bbe596234fc5bf0b824134a538ffe8d3716fc2e096bc8d1717dc2f486ae8b5316fc2e08cca8a7f023c14344a589d65b1a24cc26307dd10467d280011eae1044b7c8fbe8827182413193b6882300047ab85bd0b82104c0258f91043214fc2528fc508220fbc65e860907ae23b440180011eae16a47d780f307de012c7c88609197a16ec2e084990eca1b3c32245a98a7e32f47e2841107ae23b440186d52d211296252861f1f4914fe336866f1f5610b47cb44a580023d5c9e28fa4882750b47d544118b7e16f437986f51f665afc7cc404b8096104402193a11f49012e2088043009608a41f785bb03ae077c3f085bd1dbe06c420996bb2dea0c6c86f83150b4e16ac05f8f4b0ee256941e784cd0f2a00740478e33192e42f4835902120ce1bcc38d83d9043a19cc48b88390c4e18a4a1b90648827012c20881b10fb616ec2de85a70b5613c47d34411809600041f787e11eae10447c48605094a3dc41908f8d2d9614fc3b787650dae104a29fc3211f1a0fbc2528f711dbe3df42df87e10ede1d9428084d11e3912962088f8907de12942e085bf294e3d7434586051dbe3df41ec96cb09a214fc48b85a90d2f1d9438945a98b7616f43ca879f0b5206cc7b3468b89de3db229fc62b0436181441c822b0cda3d8c2168f74882718a476f8f7d07b216fc26685010c8a2b0447c8801116214fc41c4411adea3db2115c21d0c0a4072025c7db009608acb76822b0096104c20844a586423e32209c3210826444488087a320ed104e209879d0f423f42209d0fd0f3e0c6c83744118456012c3f286e907de1f84190877103ae0f4420886d72222415c3b38dc905d63a1a208c4130b7616f479f84111e85104e87e910120a21b5c3b38f4488231594a2b422b809600041f787db0b7e16f42e08f57197a3efc7db860504563f143e1879d285a3eac1eb866d086a2a7c5508ef10a763ecca198f990dea23bc48486968457012c0008f571f6e3efc2e085bd285a3eac21a87db0b76075c0ef831d03763e7c3e483cf0f465ad47328395197d012e00083ef0fb6075c0ef85bd00963d5c7db804306663eac2088317063a3e641c081bb1f3e3e741e780bf0456023c7d98f970a760d941478d628823000402585bd1eae0ccc7d583d72976095c0218fb707de32f430e87e11f8a181c208830f1f323e743b8821f0dea1d9c20983af0d5a129435744138ece181c1eb8cbd0b7602fc60e8cdb011e4db47cb8d93122d1046000804b1f8a3d5c0218fb70fb6075c0ef81bb1f3e02fc0478f970706104c2088f98894b1b3c33595550c8d012e190831b0fb61f1c30e86af0cf65b5402544a3827602f2209cfc507de1f6c0eb81df0fc20c3c0dd8f9f07063e741e7966c88231f6c2dd81d703be16f41c387a106ca) (q (ReplayFast.packedGroup 6 0xb0a679c3cb0fb21f7c915920f0c261f1468e8cf31af6196c16f8dc91a920d441ae8d5917ea0914a7847d587961f643ef86210c2e1f143b887d51aee371c6e28ff9078e1e7c97f4ff98c2e4b1c1ad823719dd3fd61e38d6e8fab0f2c3ea823719e51f5634782370fa93fc622a86a09fcb0bcc5834d1b9a362cca7efd237086a48ca7ebc05d106534c617482e51a3134a66c48d8d1a3b1a3c6be4d1b85ea35ba679ccf30dba0bc4a208d7a8f431e8459782f1163134465748bd78a5a2cf23eacd6f05e2339a3d0c2f305ea338a3cdc17107011b7667982f316850b0e3478d6e842308e42f585e717ae34a41e586dd248e487c1e382110cb60b0c1478f9523f6023c14382c10ebf00e43f387e506560c940839381005e01649f042c3a43e492c3b48d78842308e45eb8d290dba487c1e3924b07961f643e285eb0bce0b0c1478f9523f6023c45c8c6d050e47b436582c104ba084468c42c3a43e492c1e383cb0fb21f143f287df1aee35ec67187a106560c9416d825d248a34e48f68f5d06020cf46ad839318ee06a40cf82c28dbb185c11b92fd078e1f7c3b89359220644141e587d90f8a179c3598d31054e0a3c8c09287011e31b414392670d9609746898d1d1a3634643cd87990ebe34443ea84710db934c697e83c70fbe1dc4ad68d789a53184c31092469a2b03541624211851e47ec7ca808f0fce1f643f282eb05da0b9c108938502e234443508b1f1a3a344c1c0923d016a08143d0840d03d6491468a86b10abe1664263491391ca1b7648986dc97af4c7c30b922c8473179c32082390dae3424154829317ae18847ca920f23e6023c1338287057e09c47d34bd78472342414982a90dae19042f387d90fbe1f143b88bd71f2a48bc90791f3011e1d9c13382871a620afc1384bd7846e19043ef877105260aa436b83cb1a52099c68c8d3106a20d743b38d0517ae49f40a58c6d069134a614982a90dae49bc636925104be34a27cecb3f1f1b0b746a24d098dae362211cc3cb0c82179c7c682390c4248b47ca921f051e099c1e391fb011e0a1c15f82711a321b6c176924301e62c7a11ccf8d079619043ef8771047248b490f924b051e099c1e3876723f6346c7418271057e3f6a11cc2371fbe0a3c3ec87c5079608e47ce82671fae31b493942398fb21f141e585eb0fce1f9417582ed05aa0b9c6848211163e33d40b89589040a03541c0827b03d6042c11c8059005d3f7e32087df0ee20f2c99192c90ece099c11b8fd09fb70bac16a8de89fa334c41758d1a9f1b0f2c32087df1f1a48b490f83c70eea1dac6bc4fcfa43e19043ef924b0ee241727c6c2370c821f7c31087710fb21f141e58fcf1f1a3f447eb95ad19e13f5e12f826724b13f463ec85eb18da0e0c0bc8175007a54fa7c6cf8d1fa2190c1788d789fa3338c679838d19c13f3e99192c90ece099c6784fc9a46610e48934fc5811e02ea7dfc01d00f13eee1c1958902f202fa7d3c7d91f4e33bc3e282a90c3e488a7d9c0f31f5f00e405d4fab840a06da7d3ccef1a5334a434a8d329a130bac10893851a3a0e446844f9f80ba10127cecd33072e34627cacf9505520a9c8964f95a24a0aac9164c6d8bce17947ca421185d60bb463683cf04222c9c1cd8b0498db34741cd8c6c9f330bbc6bb4f8d9b8e359c7c6838d270a35da7cbc79f1b8d3e5615f8251003a0a1a7c8c2db1b113e3663f95c91b8d3e1601a96ac9efb00d4b3e4f718fb2561a607c29f181d1a6e01a869a904300d44104f67ab6a56ba7b1c1f52b8d3d76afd93c098b718bc62d49359a0624d2252c56909493d6e01a96549eaf00dc9fb4f4f877e4fea7a5c2192d31192630286489e8f18149ec4f4587763d6a79fc52d2b353cd6067952c9e5f05aca824e25853e3892791c3932b953c6e104958a9e1307d4a8c4929843a24a248fc219123d22063fe88809dbf13acb014ec181ae5032743c5bd271939960e781db01f127464e882d105ae272a4e8c9d1059e277a725c01900363022719c045298d015626b80549c4b021433782769b2715242154d638eb255ba66dc62f0c621fa2668c57f28cd32662cc8c9899971d0c19b4cbd811e022c9d54c998966325e0b9855a98c71f7c3ec870b181131760ec81d10371316e33a86110c01316631b8404987b01840f54c1d85da0bd46b64bc98c56090a4cac5c101ae07aa4c9c993132a1802570c75d2b512b6e3ae901a95ab235445a4ac39586148c56a4ac18b6616dc79a4a9f83ee07ec5db4935a6ee318c9bb851f1e692486342809b0b3610aa48ec6c30c01243e3ec93a4842b08542e848ef8132154421548b9811e0a2241cc7d90f85206610589352b9a16f4aaf47ff8426124407c4717870207641a146f18e661dda252c169082111260fa8194882307d40cb433183e6547202ac0371f09001e7fe8411022e07942df81d70b7a001c846841b2d8a1bf4265909100aa3f5c0b1904b02ba0cc202ac0fb0b92182401b84a502ba412a003c411089203fc02a8fd7006e182400385010b9216fc75387331d72517c252c2632c29104600386410822129484685010b7e1f84320877520961dac75c469f806e4f2c9fb469b8562548a333c26900f511260038641200e11242df85bd0b8200042088f5d2de6425c809900d0a023a6c759840d1d19112601f85c9022e16ec2df81d703be1f842de86410cce) (ReplayFast.packedGroup 6 0x4c5a9e4c2eb05da2dca68cd0df0fbe09c415f8d19277e1dd43b5936d27830bac1768b7ca77f487c9dbc29323e14ece0ba9380a45f00e491753a785824e7e85c924aa3d7099c12e91eaa733385c1698bbaa72f1f7c9cb5375857e491a976d5b3243d3fee1e895931ff5437e86f82eb05da0b545a452eba6ea4bb436b92eaa72f1cc43b8538d80c6094a8c6c39d051144b68c6912ca47b164410a50f9a47a43e2839c08d20e54dde04880baa6db2eec1748e829a6334c491d535d807e01e29accfbf007241cc7df87e70fca00e446e9572a6ab149475b4d318556449a5abcb5705da0b541738b1a926f34c449b82eb05da2c7a98bc1eb01b202ea943d243055644a2923d24724fb0bac16a8dd8a4f31a443498e969a03340417582d505ce33d2933c2d505ce33da928d5932497492c928525d85ce343a923cdf705a2396291bc5231d6d43560be83849d9b3b3434a8e929fbf3f7c91d4d19a46e491a680d0d51a320b44680525980ce0942928cd2505c63962925c2e705d6343a922cecb0a5a3b12896d1fb052244b2920c2e705da2c8291ec2ed05d62db291bc29323f148be05d901b81b2406a8f6c3a9017946361558293224141463fb81f920a14446921829323ed3f463ec8fd098a34444630852718a14446296852b1e49400e0ed900305892d5e8888b25059e2d5a888c2d305ca3402886caff05a6300a883cb8d05a637da881cd2505ca2e3287ccb8d05d2396287acf3f2b3143c673e82d11c25437eb278b7b05a22d5a86ac2e3059e379a698cd31126e2c92862c4b309e942f636584970ba942e61e89593041a01fa85ac7df0ee942be3a18141283142ae00993a685830b046c44beb8a422faa853cb3d05e633b2851c5251b6d41de67582f3166d41ce0d080b6a0cb419416d82f31651217e42f8242a0d733443658496981f0adc607506596320b8466e4bdfa0ca1b645ef5065a48e1b6c9215063811a068405f503b892e3e9e10793b8983b30745984bdf8dae4902160c2c10422179c3ef8fa7073a0eac1d4945307a2564c0e881d3041a3f3c8108bdf04da0d2481d86d920c63efca848d0520ca0d5c833cae905c22f6a832cd3505c22caa7dfc0151f7d418e90b91e509361b2c682828523e20adc82bcbdb0a5a350a81dd21f23da415c3658285207647ec15b8bdaa0af4d9424d9242a0773414142835723f60adc69a50278d96334659882e11a752f7e138902700b62f7c36c86d72482016c2f287df00f2126c01f86cb0c4a0954189834697bf0e1c81d8ae917be2fd45e08cd117dd40ee03c803b20753f3e67282f3166133463be8cd09f4f0b041088fa71f9e4132821cd8b1ada0b7c1a890431a753f3e7e7902120ae41766c5835d1ad9415e30a9210a0a356dcaf983c8a08709146a64fcfa04e40847e7831f2086413660e8be300ea2cc2821d03b0dae05748c6503b82ba463a7e7d0270c4a3f3c821904d0dae1da49244fcfa04e09c47e786d724921da46bc82df069e351c1228d569f9f18948138271207609147e74bdd86a22f72826d3b30ece492a821cf9700ea2fca7e7d3b324963f3c3b382df1a8d40ee9d9924b1f9e1d9cb185027a43e1b5c90e50218fbe407e398865b0ee13e9e6728211058240ec7d386430f424084813820b0fbe04d490e83552b2e407a810cfa72042487c36b8135243940ee3ef87310ee540a66b682f119c9212e425888b2809400e1ba80972a110d7e1ba828885830d7c16086170c42188c3ef823719de1dc46e2900325ad0d7e160821120520f4410681d12b26185c31087df0ee2188c11b830f201a0d1c96b835f20632ba41798bce86bf0d5c1af8cdea0530b0410886170c421f7c3b88623046e0c3c7d392d72042409ca7e901f06aa0d446715027979e0bc45f0502186ba0d7c671501f9a960bc466f501d83c24e3c80dc08f0589404e0e981ab01020b12807cbe105ea2ba2806d56d1681402680482df05e23372804cce305b634e2160cd0905824e62801c35b06be35dca108bf09fff0f447fdc20701793fe659b82f51ae10b0616086210c2e1f7c3b895ad1b893f462ce87c28583185c31087df0ee20b04ac98fd09feb35b416f8d3a9fa3185c31082372b5a3e9e6bc82f119e10b0630b8621046e0b027cbcd791ab30bd45a042c18fbe1dc41608cf10f42514c1e88ced041a14b45e74d0596820b846a34cf399e60b8416f8b2e99e734e417a8b288fab06d405e475f9af60bd45a14717821a132a161c40d26a90b061798643168108e63ef876e842317ac2f387d90472084416182a905261c5c7ca922b241e47cc309808f0f8a0a1c16087d50ebe0aa414991f30bce3e540478287057e479c12e8fa68fab0aa41e586d905d60bb434887d524511c5e14982a905560f2c2f387d90fbe188430b87c50ee24b1c8ac92791172023c14382bf24ba09746798d59046e3f441a88d0506021c5a6acc2371a3133ce15482ab22b20f2c36c82eb05da1a4498b87d581e62dfa161c23904220f2c3ec87d5058635dc67983c7243a184c3e28f97244133ce1e58d770fb248ac90786130f8a48bc6e38cf319de196c6e2835d0e222fc46d78d1d826e0caa679d20f079635dc3ef835b0ee63712161c3cb0fb233cc16186130c2a1f1468e8d7b078e484268ec6130d1e1e7c7fa9220858733cc1e587d9243a0f1c161967b1af50b0e90e83c70796))))) (q (q (q (ReplayFast.packedGroup 6 0x2ed41698e129f9f49047e74d059a0a4dd616a82ed16b12d1616a82ed16894dbe16a82ed16954c5e98b82ed05c2350a98bcb5505aa2cf27f2cb8f05da362a5c6cb8d1fca4c5a9abcaff05d2306a92ec1cf0ab52e367f2925d171a43e403a8c2c971b084430886190fbe1dbc92e935705d23f94108924526ba2e3410985d10b3a1ab29aececb26b314ac7564e3786ba0d3c71b53579fca39629a6c205132949766c48fe5a4ba0bac7f29028a4bb3f9492e9028a03f53443564fe5a03e3f9299cd0df19e5407e80f82110c2218643ef86ad0ede4ce41758213209a362c29585d10b3a360299cc6110c3208e403a8c170426396c29585d10b3a39428f6c1510991407e99c90f926720bac72b9339042247b403a82eb203e305a99dc24504e14ce610886190c221f7c3b78d8b1b0e14b48265317a496362297ec3012b494bb60a08ccaa5cb0bec665528383ea0e3ca6452718aba155c0bb947091031ff4a0a8880a4c714b473e51ed8c22186411c51319b0e2f8c2968d8aa0131684b684f8da1be33cc59f8bc99f1a35da58ecb1d1a0240246bb82d71a892cb692384799fea36221b3cbe117b60b7c5f842118bda2cb4ac985ed08f22cb403a821106ce1b36616822985d6305a108c5ed165a564c366821106ce0a8c14682a5045211e48988bc904e20afc122927322df39641a78e2a979317943658f9f056a095c301861504da2f24114826d1a2a184c03580d50bda17ac2f387e70fca03c480d88b928264e040ba81eb02160ca2898c5ed165a564c8985167a76a0562898d24706cd415e1bc81eaa03f0bac83546cd8bda11e43ef901f0bda2cb4ac9836705d60b5410882a3051a0a94114847920d6415c13886cd057e0914b239272a0af564c835861504da415cb23915101e603c49dc8e56a0d714b472d46cdab260bac16a86cca0af01c4035959304ae17b42f586030bca1f7c1a48d3302a6101c366901b179344c48b78bc920ad1b362f385e50d9a3d8c6f250558b021eba821cdb30af63642813c5290a5a36c27b1c2132bc10d9e1b38d889acf043c0f54671a7d621e21b3c5ed08f21f7c80f85ed165a564c23c807501ca095c10882290d663d8c138823d20862f8c6b68d8b25d607e41da82df0ff603cc69d9027057e091436b8d4d1ace41548a892730e862194433800910ee23cc41d83c90ce20d9c4269462a04f179c30192fd229e3d6c01a883b1086213440b8e252d1249c497282bf2aa13d8e2f68b2d2b2611e403a861504da2f8c6b6905d05be34ec3658d151ec64b4436c92d89ec703cc6be86a11a234dbc8a44ce98c5a0ff25e4c03522d12cb610884791ec6179c68886cb17924dfc86f8b2d19d134461088f631a220a941519026a0af3434b2b93f6a04f409c24b9178a04f4d94a2990f89a67055c1a44d11842211e47b18bc99b122f24674937f1fca179c68886cb165934465e482a3054a3f94a299365093645e2668d05705c234425e4cfe528422f241368fbf204e0f440e983cb0bce1794add86cc97933f94a1082570c062f246688f5b107621344238d3328a61272699c6d70db23efc2f38d330d960a1c9418e25056e498c02d935d267134ce2f385e50d9a3e7c15a934d1c4a4a0c15f8d0d24c5334636b942104524bb48b34bc99fca2f248c08b3119a2039c365935728a6126a5e4d06b001220ec42386db1fca508412b8b3119a20b843658d33007e01e4026805b179247b2699c4971a654bb601f926580f2016c138506b8db641ac8bc51ed892e4992832d66f1075404e00f80789fcb43e460e46258e6e18927b1cfff19dd359e5f195b71a9934ce99d86db268d33be87c8cee9a574e440744d0d8c5a5aba677cc1d1b1133866a582f5165511e623c8c6dab262c9a596c39d05092c9e92590291b112c960f9839912612c76680900919dd070e0b4955b2af506660cc81c30335280e01b822e8dbb1f64b3d447984223f9423c82590dba0a949bf82a318da44c236ec6dd1f321b2c3d08219167e36941e5945307a236fc103847718fe0e1c59f8a03073a0eac6b38dc7160b1d1478446dd88f23e6436582b50f420b9c1798b35163a2c141e5945307a22cf40f68475070e0e741d58b2d0dba059c3be857f1e1253ac46f88e110da209ca89892b1ec52c76a1e87a088f33e6436587a10796514c1e881ed040e0e1c7cc82b50f420e741d58b25160a11e415282a305da2c745918b270ff2570223ccb1908f233b467086dd0afe3c240b3877d11be533ca33886d1256544a674c2a1054a0a8c8ad4c6f8afe3c24a13819a88f32c6423c8ce8964b33bc6958b251a6634346378d2f054a11dc7fdc77d0afe53aa7f2c7a123da1e84635d38501792c1658282e71fc92c1658282ed18d53e665ab906519de2cfc16c8d448f4324dc3d08cef1f322cfa68cc40501ba0b12160d25900ce1b2c62c42118bce084416093a71a32564ca1082371ff644b47df918c9e733d0463385231e7134669d382c11a3208dc97690130cb6184c9bd87691097396c1758eca848718b4029884b0485404e896937504e134669d382c1042208dc68c806b01d603c4809861304da491c2f585e70fce1f9468a88b9282640761b88328a027346407993a700ea0b0411b8bdf248e09c412282bf277e3964715834f1859346610882c1274e08dc01c85eb0fce1f9486f8d1904da4d648019013203a) (ReplayFast.packedGroup 6 0x273625a945485e7514c17987df20d6273438f8772939b1b04573907685e71b0436286c90422273480682f314022814a32500d928a250c30049cd93962734a324ae78d822b9c296900ca25b12d4288506b8d8241dc83586c10a522b9a888c6c10d8a429e10886aaa0f312d49e64ae795ce2fc283bd0a71b7d40368068dc4a0d741dc6d74d9b9b360b4467a5021abbe44b46764d0b96820b746a34c7b9a1634ea4ecc9d916792cd6810911090372e541698de48423206c83c906b18f60b4459a82110d8233d2835c81b20d641e603a82110d8231ec59a8cf6a0d731ec59a82110d82366e67a82d316d931ee63d82110d822cd48184c7b903631ec03a8ce498f72cd41088d6d18f6342e16e8b3099eb37641748b4a966b508440d45758aea15dc6cd481b99ea206c83c93eb04221b045fd881b9036084435f87d920f2342c35294150cb21bbc2368491166a490c16893ed0e6a1f143e183870ac2165c2d1906b1cc239a473c8c9f1e6a07bc05481692a8a2272835c7350fbe1dbc83553ed966a490c16882111036342c35294150cb21bbc24890791ca214a472b5243966a084440d8d0b0d4a505432c86ef092211b483c86c10fb237646fa8ded03f21ff492187350f8a1f0c1c385610b2e168c2e58df31912238405488270949490e40d82111a161a94a0a865924861bba59ac2111036342c35294150cb21bbc248846d20f21afc3608b3527da35b28f6c51723da14429f6c1f90fb2361c6be8d7f0ffa14a46c087350f8615842cb85cb27da361259acd430a5a2cd2a13c093050d505610890790d8233dc67a53edaae23cd2685cd0b20f24fb410886c11bf60b4472e53ed9a1636329c8cf2f2a663cd2942c55f03b21462810c2a52041490e36084911bea14a46f84d0b90360844aef8d0a905b1dec0b487a9032b20b40ca46718fd60e5c0fc867127f54086942828d2485342e67a8d0b20f24fac10890211a17342c10887df27da4e426e9d415059e374aa0acde505c633faa06c23d04e14fee1cb835d12614fb632b86ef27b318643b74d0b9a1641e467a93d927d70b4460b53d99a160844810c6c117f5342e685902127234e4483c8cf527b20b4472b53d9a72208443608df4a72341e467a917b04221b049bfc52d1bf145ee168906a9a1708446858cf50d8245ec1678bfaa2f7342c5ea4dd385a2345a685c21119ea1b046858cf799ee0b8c1678dd899ef33dc1688d0e9a17206c108846d19ea1b04a2083871a160b3c6fa8ded03f653b43be839d1ba5342e1c38d231a3e07eca76877d073a342a67accf522f640846c5517b84221b0483c90aea2ef33c46bc82d71a8d44b66a182d71ae942be8188ce4a0f3564c40d4cf590360844aef8cf4a0ab361c6bf846f1af940c66b68dfd85ae34ea5e7cbcf05ae2f6a67acbe30a5a361a5ebc167215d206e67a82110d822f5c40d82d11695206e40d8bd716d9363e7d98d369a931fac38890549a7f14ac5b9481d81520e6c08c881c99eb2cc45ebc21110362f5c17482d319e934f61428d37a6fe44b267ac6c11bb12f5e1088bd705ba31ee3608d3a97af206c6b64b9596f20b445aa4b6795d60b445784b358fbe40c46a34b058b3653824f7cbdb05ba2f824eccd7505ba350a40dc2112722196440d89ef08da1bbc34486a513b2175435f8b0518ea2e545eb87eb07960f441ce81ed16ce50f459a80a92b892d9e5b4846f16cd2e565ca852d15e931d6ac68b9897af2e842378bb8966b2c442378b0c960b2cd4599846f167927be40d9391042227644f78b0516022e64a1e8b150796514c0f78387073a0eac5eb8bb6960b514ca1e89ef272202f410886590d82179c2f287df046e09c41e583d100b60e740e88255050a0d1c8998313160a45da5ebcb6b2b3e2efa4f7c2112722276440d8ae91682514c5eb48e58e8657d240dc21127221afc36085e710360b4c11b943d0796514c1ce828513de02f447294fb160b1afc24a49ef93de37fc2398e0293df11dc23e8dfc93af4e149c39447070e2fdcacf8c0691cb029c0518c8a903b1a542c38199105a1eba40dc2112722196435f86c10bca1f7c4eb8237287a45ec1e5945307a209c41c3839d075607b40e8823d00b609541a382fb10362c146d184731b29206e063881d10362ca45fa8f091781206e06386bf0d9e1acc46f88e111ca215c48c881b057603a424a821d0dde1a244f780a5190631d42bd95ed0fd632024f7c9ef18f6357c3a28d9a965314b46e48f091901207663e8d951b8635940528f2301d220744384b1f814a31e2582c47708fa363a4ecc6592169275e10886bf0d8234fc4ec89d70d9e34f4239943d18e20f2ca298387073a0eac6a18d37160a352258dccf516362c7c17182cf16912c7e59782d716512c6e67a8b1916360b4458f4cf599ea0b9417782d91a7133d683c82e905a633d29c8c2110d824e449ec93e0a7b70c049ed53e196960b3c59053d984224e4436082d327a30b9467b539782ae0d2a9c8c21119ca2cc436082d91a7545ee32b9396a0631ca43b7501ba72234ba573d03105ce0bb45734b8da0365422108cb8d22f608429e5c2a323054efea4785caa74f4e646e25241a48236fa8fed1fd052244ba9c8cbb505ca36fa591cb2305da33b28bdc3cb07561ab28bbd17705460a448fb5177a2ee1d9c8bd5133a722448c1469132a7230a8c14891f0a483)) (q (ReplayFast.packedGroup 6 0xbb44a842d985b22994174896a85b30bac176895285770aec59c82d90cba42d216cc2f305b2508485742d993c60b6459c82f32b2640824f1cbc917c62ce435e86bf0d7608443ef852313ce278c6c14bcf93d6279c3004bc985b20bcc4e68bcf2b262f824e6c5291b010b6617982d91a75151e317866285770bcc15d89cd0a8e282c03a9176939b0aec66882f30a8e27345e495df17cd273663d82bb04221f7c6a986bb0d7a27326b2c0210809354e2a382bb19a20bcc5e4cb1d179201d459f42d996620b6467249cd9b0e27ac4f385210c0227346c14c7b940a0bcc59c95df28a62f9a5f7c133017d2fb63dd86ae967333446c44a059b1636042938d8693df34d416e8b2a8a8f508415dca0519a22fc415d82f30a8e577c4f74a059b160aec502940b16712fae2d083af0f91281615d85471672417450295df05e62f9e63d8d6c96531b842e74a0599a20bcc1088d451aee2f2463f81f9167e084c6cb900f1fa2371c1cc893110fa22842e893b90b2211b42468dbd1e6a3692407c3a5101d27fe2dc8f2f0efe52ba42bcd711a820b7459b480f8d761f641848b288a8f514c15d43eda902302215dcbe30576362a182c1d10a290aee1f68cd105e6084415d852d060a36fa0b5c40d02d61dfca0888570a8d0c166ba8d43060a31f435f8da3019e16e44fe89ff181207e43fb83b50fb21acc3ef8d95075e1144392949b0f8e35946dd856102d63cbc3bf88d110ea23d44178743027e490c6a943058d7e368c06789fd13fe30240fc835d0fee0ed43ec8725140a0c146a98141101e1f1c1c383a50792359443e81671e89203e6ca86bf1b4616e44ff89fd0ac2165c6dd8169081a20c440788c910ce15046658857893e0bec631430593fa27fc6048305291e428a15dc3ed19a20bcc10886b30fbe14b46df8d7513fa27fc6e186bb0d7e1fdc1ae81f91812368c2dc82bb08a235941c683c910ee57d43a187411aa636dc0ab9242857716e46ba81f906ba1fdc6e18d430fb21acc63e8399079221ec43e887710ce215c15d8d5302821d0c6658f452bea0bec0b281691aca36ec1c282870136157c25c8a048577033c3ec86b30fbe0c149218345027e076411e8f450576059c13983851ac911460b883a308a12ca6228837f02f20a1a1f6d59307d9281e0f080f887db0bcc1f68a0b140e27be4f78ae89417342c6bc4a078a5a27623a2c2fb291d0fb666882f304220fb46e28a0b140e2d045f98dc10d7e369c23b83d10796081c1c38c8112f20eac6b48dc90e8a2ca21f6ccd105e6084435987df07da36fc59e8d4313fa27fc5f786bf03ee0eec6048da30b720f441e581d1040e31f44bc83ab1aca370c0b387eb0efa490c6a981410e8659d2506c4b50a290fb6a1e8a050a5a0fb24bcc39d08a2073c1e744518d761f641c08383044e0c24143802918110fb63fa85b319a20bcc1088bf115d22f6c4bb897917821afc0ff80c718122f9c23b8beb096a0fb446f85cb0afa2f921f6c3bb0d661f7c44d845117da0fb4405813f0a3128165028bf3204e3702502ca05141a36b2a7ec72d0ee553ee3ec85a30e461f0a668ccd105e63fd2668d59319a153c633a86a89fa31ce47e854ed8446089c1a254cf8cfe14fa83bc7d920ed53263ec96dca95f232447b54a79e460e4c0b39558a85318bc32f4c7185be31c29f6cd4105be35c283bc7c5201f19d43554cd199a2403c3ef90678e661dca668ccd105e61b3ca29933899a30bcc68286cf26725084668491d8d8e2472807c2f30d9e4ce4a109067201e514c2949316a01f35041708b36983b0c241c042f38d820bcc6c449e3a902518c30042f385e6084460e89e29a37006c01480be983b2b9c3ef89eb160e51924f1cc1d05e6514c36286c904221f7c4f18b078e421dca179cc1d04220bcc5738213160e1744807940b0b3a1b0436286ab0d9627ac68d9464a01f33849f68ff99b06362c28e8d809f2f12e464b4d1b9afa36343478d6d18f20e642c38d1b0b22506c98e817d076135ce9c794289ab70e8c1c04d1b9afe31e483b8d7c99c3362c5f18b398a563602583d59305e51d7eaf18fd085e7307436086cb294e0bcc81d900e85e7529c7cb87f304221b2436289e3183a0bcc36087df0a5614947fc940b0d56346c835872719c2517c7e881410ebe356c5978b39160e07e4a47839905f60f24af98cca9ab71a3c17a81f71ae631dca4780a50b0e0c24a7a8d5aa95b05c4ad254a7a8a630725f6c7d90d6607240b28169089e2fb420584bd0abd41ae122906aa91f1f643ef84b50e4e1c2a60ecc1d1b0d50ce25c870aa09b010409e4c1da8660bcc60e904ca0d70c141a24c1d983a50da806c7df0e421dc24f1d00d05ea277c4f18600983b50cc36286c90d9608443ef906b0a52307457386011b02520625a947b8a2a14440aa8404a8cf35b41a78d4ca8c70f841ee8510a8bf590cb19545782ae0d2c9e6943b844e0f843848600a86750cc6c3942117c650de2918d82a8331df40b3941892470f441228922a8671b2c17986c90fbe0f440e881d30796145c202801d048e56ea5f4c3ab07952836502902717d128265048a0d0c0150564fe89ff0c014fb636486cb0fbe3e7ca9a5243860a0d1a814c03900f90bce3608d892052564c17950779b1a1fb46c2506b87c20f744ff85110a4627e2573c22504463452502c52b0a4e2fba179d42105e5) (q (ReplayFast.packedGroup 6 0x1f0469b48e591ca2d641748de891cb0b4c1688b7c9133514c3af43ed8d7a1afc3ef852b0a4a255c4aa8b8507da2e1a41cd3d116951e9e35e86bf0fbe14ac570947b14fe3aac53e84b518111d7e5f482f385e608a4296875f2b261afc15d82d30776084435987df1772259c4b28b9d0fd630242dc943d12f22c441e88b6903a254543be924310de2d743a188f68ebf14b416c82292b264902179cbe905e51d16214855685e7564c17945439812318ca47849f097214942a18e0885e70b6411482f306ae0f440e882110d221d142968dca8e8b1f7ca769243181214b451242f385b208a4179852d287a3242179c2f304221acc0f786910d7e25e42968b551c2a380c6e58dd50fd61df42dc80c907722f5a179c75f05e650f43a2475f83021a443a2c2bb04221f7c4bc844307a20f2ca7681d1068e490c1878e4b181200a405b91328d2314b470942f3a87a324a16cc2d9057608a493e42d985e608a4ac882d885e708a416c82bb05e6564c7ed42f384520aec16a82eb1bb20bcc11482d905760b54a2583870a5608542ea8dfb1be2167c2c8848d191237cc6f687ed1bdd110e33f828485e708a415d82d505d60bcc2968de485e7564c16cc6cf267234142969453262d08a616c82290d8230b2114c2d90f4e08a216cc6c10422110c34882d915ce0bcc807874515061d7a3a2c6c108864d72179c2d90d22110c3d389e30d820aec1088e7d0d823d041ae87f703f22b9c3608ad328ca0bccaf19077070e0f2443e882b201e3bcca7d883919b215842cb80a9032e05a479d42f38d82314216cc6c108860aec3d3936d0d22278c3a282bb0d820bcc16c821116e20aec360889905d214ac5d348998d8220762958e708e8b39f41748bb48d23110c3608ecb0422110c3488ae70e8a1b0436486cb0fbe2a0ca32948126a91d16360844326b11a4634882110d8253c422187a705764db43a282e9177a07e49fd887d10560e5c2958ba7281602f45898b970b0e02a40cb869502d245fc2c88bb28e8b0aec36087a708864db410882f305b25194348874516f607dc74287eb28163284731858701521a54a7a8e3d0a4a0c24a478e768e8b1b0422187a71ce20aec295936c8d23110c3d389e30d820aec1088f4115a62b447a18e7d0fd651941cb835d03f20f2443d886718a2149479990791c6a1d0c0a08745066d110e34888e50886084c49c881c88872394573869105760bac3d389e30d821b2c1088a611cd2519488888f32bc653ec83b8839193e0e1c2b0859703de39e47308169081a1a4c23880a9032e226422148f385760bac3d389e311e5239634882bb05da0bac3d389e30d82084416c82f316f223945b8d00f0ebd23963d382bb11ca4f02516c6c1201d239615d82eb05da34fa3cbc211201d1a4615d82eb0f4e278c108879711ca1a44a05881c8d232b9c36094f10d8a1b2c3ec8a611cd23a04a32869111e639842388af71cf21034212849326a123ce73f88f18a5639ba472c79705760bb417587a713c62de4a0587d905761e9c17582ed0f2e2dfc10886c105e60b64a3288f111ca2dba478c3910f362d8a472c2bb05d60bb45b98b7f0d221b2c5b885b904221b0417982d928ca4f043f987a10fb21acc3ef8d49124e41ac3cd8b5b11ca2d8a3cbc2bb05d60b9c3d389e304221e5c573881d11e20aec1758e5d15ce084436094f105760bac36587d90fbe2954a328c9b0d220e6c47983b10e4e0c2438584b91c9e39343f68e5491e7393c72685870fda4c742c88e5491e31b2c3ec87df1cfe327c5308d171cd23a043f9839b28ca16e4348872720d6387c1ab814111e21df43bd8e3b145a39e2478c74307721f6435987df11e223cc49388670f56332c2b982fb286639e240ec2bb05d61e9c72d82bb0f4e0bac2958e508f2f084436094f105760bb417587a713c61b2c3ef93c10f420b641798b7116f22dfc58487f328ca16e4348839b103a4f24393906b16b60d5c0a08d530f2e0ec4184948f0a4a2dd23cbd3230f2e4c726a9c59116ee1fb45b747978e860ee43ec86b30fbe15cc3cb8b7711e612e443392e50e1520763f98711103a2dba3d3d5930f4e278c3608d5328a631826a9c7a713c60aec1768923a8a62bf23d3c6c113c61e9c49194531e81248eac982bb05da1e9c4f19453176d1e9ea1e95930f4e1b0485e47a78f4e278cac98be90d821b2c359901b19b23c3c7a18bb5124607bc2dc87eb019238d41e583b90e8605041ce94191c8d2ec615282a322392e962ce82148f4f564c3d34b238e2220723d3c2bb05da278c3d38d5328a625923d3cb2312461fcc15d82ed13c61b2c359945307a20f2c5ce8b5d039e081c1c383ab073a16e43a18b1117722da4afa86910efa249c3d387ab0e2215842b98ba528362ec26a9c2bb05da278c108946519a3514c4b34b2385760b9c4f194531645278e66886c1185a278c668822984520aea4f1d59319a21b0415d89e318ce0bb458049e38d8233444f18c2c99a31b042e1924519a22b9c29686cb0d9208443ef8a8728ca3e7c87a95a1225a3ae2668c52d1fc931ee14991f297934de489f4b39ab6656c23cdc3a306121e6a57bc5991f2d28b625c83090e15278e15d82ed05d61b2c2968af115ee0f441e5847503da081c5728387073a0eac5778b030d223fea4c1c98306ae28b24a5c94b06ae24f2179c2f312d20ba453142f385d6) (ReplayFast.packedGroup 6 0x39423d3ce9305be37b23afce591cae11d423d8e5e8d2307d463744518c2250a21dbc5870ae63baa0fbc67d08510646046808b03d5050e0fb819102860aec1db86c1284224da227cfcf22050ede0fb819102860dbea108b1a85b3018420242c390720b4c9f042298cfe0a1a0fbc19103ee494415d41f78322564c3608cf70575066e04b81ea8323050c0cd82bb2842064487c419b82860aec0c886c12842366a0c8c075028505b6101812f037601cc036816d02de00bc1108227064505ae2908c4a82870aec114814302d64fac5fd416bab2606420a1c191028607dc15d816b05a20b64ac98e830336502c931419bab262074741414383ee0aec0b582d105b20644ac98e830452050c15d82d124c5050e15d82d12b2632840f782110fb2084c0a1900f1cc63f440548e850fd60e6c2c3869503860b0c73d8e3d0b2205f42e9917f0aba123433e942482870aec1689593194207bc5328a63077608443ec8e7102320edc742900f1cc602a42c1819b0f921f142c987251cf624742da81691cd6064c0678825104e20c4463814302823cbc73b8e2127b638f20cdc2bb05a232847388e630b0602a408c81ef070e0e940cd84431c7a209413a816710da23cc1b783310efe46642c98e7a876f113c73141f7857605ac16881912b2607dc8bd95df1cfd0bce79f8ec683ef06440fb82f30e8a08441db4331808202fc0fcc025027907de10882bb032205ac16881f905e607dc64d8331076f14b43d341f783ee0642179c19103ee0644aef82bb02d60b4429688f083f30644aef81f8858754540b3881b10e20aaca6141f983de060435d86bf057605ac16882110fb20bcc35781f90a5a3a0452f8a611cc21fac2c38c0901521a54a7a8e3b058612e40be855f0d4250941c18385061e34da161ce611cd216ac73c8425058507e617982bb02d60b442968e811cde113c730416b85b208a415d82110fb205ac70b83b71926403c0fc94470a5a2fac87841f9845205ac16c8e01076e324c70b82bb1c3250f434a8de703f20e5c9fd887912323524703852d281643c21dbc2d9045205ac70b819105760edc70c84510d222e943af46918a5a43c42d0c213127111460b582d90452385c2958e06876f07bc16c822902d6385c0c882bb0fd60edc1098e010d2a161c05494f51bae113c70384511bce0e74a25445187361fac0f793fb10f22464abd85d10b223842227c7eb16450ede16c822902d61a4470b43318b3e57920b5c3b7032205ac0fbd5df0ebd05ae1148df903ee064411482bb04220cc42d0852d02d60e24227854308a23752227c8f7089d05ae491835d03f21fdc10883c910fa21dc43a886d128e150c5118a25181217fc2fe86bf1c06203c6ea83af0e4a526c0b58e0e928f248c35f8211191a324422795e50ac2164c6478f2f11ed248e64585431bfd23de4078c848b430cc4643852d1bca150e2d095e486630aec10881ef0a861fdc1ae8395079221f4415852d11ee1d145118a25066230223a2c59d2bc90cc635d86bf0fb237fc05487450662203c6ea47459bfe15842b88e0f097252a43a248f7abbe14ac70245438a5a577c6f2444f934e26a460441f7845207dc6fc43ed83a2281a0fbc2291bf61aec10886af03ee1afc0c8822905761fac29683ed03f20e5c9fd88791232113caef87d91bfe32445118a250d2a302457b8e0f0ade55ea227c2bb072e064411495df1bfe381434a8d4887db37746f28ddb190e084c24895e50d2a3c6ca3684251bc6103493f828f05224c540da917283ef0644114852d2bbe07bc15d82111bca288c70a8a250fee4fec604887d10ea14ac7028dff0d2a02a42c394f50ce2375438683090a85064611482bb032207dc5f483ed03220aec169822903ee2c0ca1e8ae51246064415d83ed05a62c0416a8aff042208a40fb844f15e922662bf9515103621c4155882b2505113e2bf87eb0d2a206c4bc8aee87db08a40c882bb03ee0fb4a298c0087db2bac15d81f704220bb46018be903fe1afc5ff8477180e0fb45e189d717f90fb635f8bff08ee028c2bf8f0911c2209c941897917ed07de5b382d305d22fe20c8c22903ee514c1088191045207dc44c82bb07da0b4c16c93a7089e2efa40dc39b2a2a4e0caf6444f976e1fbc54f86bf173231d42bd86950b96238448c844f162a4e1c9c28b6b070e57b2227cb990d2a2edc2bd87ef153e02a4a7a897916d50fb611481f711320ede1148df883ef0aec10890df11ca07dc16983ec83ef33d415d419184520aec1088be921be239447b894705d20644296881a8323284c50a8c090d7e377406481f70fb21c946ed8473014e06448048c868323284c50a8c09101e37441db87251bb61afc6ee85b90fb21acc0c0838f02ce02f44a98ddf02320644412886d1136231c405816b089e050c6f1840b1bc2164c25e855692a7376c2ce8fd10dc2174c8ba81cf0ae2506c6f1494791ee0aec1148be911ca437c1088b49128e14b45ca494786ba1fdc0fc89471292302435f8b4f0fb21c944078b47169a0e241e4887d10ee21d4436816b16a6164c59487c291ef0aec1148be911ca437c10887d905a60b444a88953181214b45bc8725101e2d8c221827511ee402458448f7842225444a98c0916de0aec0c0838f017a02a489a88f316e616747e8913b0dc215c42e98b77039e506a479c0a90232160c88a913b0636)))) (q (q (ReplayFast.packedGroup 6 0x12443ff93ff271632f439b969c9c2f026cb46450b8a162652704c0671c11385610785d29c270ebc3e54e118cae19443004e0fa3fa0a8c14691409c1b4d7c12a4b1f814e2c7a704c63f0809381e3aa85169c0b0ddcabe4de58d824ef46f282c69c0717bc2f386649c03183cb064dff803a036412993bc8e031c1438087e89bf71d443f487050a3137c6b4b86a11bcf03649d54de581b20a226f1c8330c660b6403393bc9bc318d41294ddf8df61be43f44ddd83e20e6c05181969bb704a409c94a49baf184432f4dd58e961d243004dcba9561d2438e87709b8f1274ab14dc58e9a1dba6dec48b0d7e1bb26d2c42108d50eb61d694408c73081424780d70c7203e26bbc2051f561f040dc4c99804e10aa31cc48f01ae3b0435f93a50b82150c102809f27161bac37693c50d460ccc319963b26e23a1c3c289e11aee32640f58849035e526c31c812100ea2d426d1c1b9013e21226bbc50b00ca101a6b4c74d0a2d35961d195888fff03543ff4839880220e46a9c63b0fd1352666d865e9a7f537c16586cb107105be0968123078652940f5816f2a1934ceaf8802f294a016c1654ba784b2098492b4b7396e634cc17a82e91b5d2dce5d38b7297772eec1748dc4974f2e9c1758b369a6735c49e48e709a5735e49e08e829a4f17d46b24d238be20b6237fc3230dfe0c3268bc5e520b1018620380612749341602e807a9a071a042124cf98cee1aa20e3c87b10ee219c43681c7066d33d63ec86e899e31f6466f86e899d31f5c3b74ce38cae194411d4cdf8ca6196411d4007800e0fba090c65d0dd9046e31a805b007e51f4788807b0296082c0b140058242001408d4cd987a2074c9de4ca181fe03f49494c7587ba31d202ac60f00a9327e30593de978706c45e14b678f0e2d9a506c751141932563a9906a99270d5c9764c91841e24e2642c60d1eb51e6e3c5879a960b1e145824c638eb234ca5dcc63f24b1171e2dc85c68ec703fc3b14bb798c62edc763851b1d711cde01c80f3190918e639b8bb8858318e41604c8f87da57f2646c45918b1322e19187bd065118be36f862e99131f043dd832a990b539405f4c758c6e1802629d41f18a610fc218915e98df084c2e94b5381e61bba561c03d180d267e5a98f2693332664561899e933331bc4cc8525157531be296852113252ede6318527176d318e7558eaf0a423a9a62bc67d0849314e8b484332665314600c802100f9313e02e8c58983318443554c15ac161c6a5ebc05b17ad303637991c2980f1874060469d914e241c34e4811914e2042600c639049d244e3fc89130b952ffe5ff829929e52ffe894829f23ed2ff66718cf106a2337a5fcc4fd16a129865308e9297ef52a4b4b483580a620d25f9c35b06aa352a5f5c32b14ce0c925eec6090c1a4d1a5ebc63904a12f5637a87189787010427289a6977f1bcc38c4bbd85a233e25dcc72d0cc918be31786110cc52ede28e8eb4976b3ad428f8c2a8dbb1f643e286dd0e4a30225aecb5d1d212a165368a7d08f62a024b2c6c3283a2592503ca85140e26125d7c46f1d412eb66938d230a5a2f525d2c72d0edd2e766938d210a4e348a581d34909a24cfa511c22714451c263848b029733021414b9600972b18349fb4b7da50e0a948bc82a3250d2dee36a8e9296e32dc464d8d6d071e38e25bbc7d90f8a1b745bb4b79a8be2f825bbc72512392dd6ab8952a96e32dc41ca838b1ab92dc663c838919292dae1108235005d2da6a2f8bdd17e52d9e1d2838296c3043426248f78032009c05f48f391e623dc757851f1d712d769b08ec4946f41745f14983930628da224c1690ad211223a1ca351552270c54c8a4b15961d0c2b889fe94c311d4744498394c20d744c14b5b950e14b453f4b599c5611d47134b558fbe53f40a14a67820e04f24c0ca670a5a2602179c2f321ea30625a9cf1d0a46314a385c9a70e1505ae8668d0302d6313a5a8d0f505e630aa5a7c11309f52ca62b78b28969b1df40b38195832a1eaa439cf0910e6544a51bca3713412d2e0ec81e1013a4e3a5a4c67d08aa10920e3c1c706d92c8e0ff8b2292675174998893308824cca594c7f1071a3cbca6e95ec964702942be94c4962b1614a6a4b138b2a5382588c52d1279288e511802e905334ac2e540e9905203a2581c11309912bfe2c987c295ef19a45c04af580a633a2577c03900f12bb65778aed06ba0d5c5ad4aef96fa2c041a78b6088a31b7c2284ae595de2bd45a84add95ca2b72577caf705c20b7473b4ae595de0bd45724af79bc20bd47064add95ba2ed257acb7505be2eb2577ce7d05ba384a570cae12c962bc416f8aea95cb0b846f24ae198362bfc16e8c0295bb2d5416f8b7885e7056c87a82f30a563aaa568c15b175d2a7e00c8027017129a6aef8075104929963ec87df250929864c1835112f928de534834f146d289e30c86a694471f9c3f2810b1acd28560bc93b29427084c06b848d01f1281e2968a7c93c7089c087938093af2b7453382df144d26a63fb83c8934f042409e47a78f4e39324bccf39134e25e463049a78a5a149479949798a42315a4b2c0d708c91306260870a92a730341a88c1a928f38dc60a49238a2e209247bc52b0a4a3a9a479cc25184e147461748f19ac62092438d4c1092520e631b8400904b568cad4481d950e206e53f852114ed203e7298e5b0a3a) (ReplayFast.packedGroup 6 0x12426c86730a9213742688fb09eb705dc0174f4389b219ca7a0c4d909a2423c2a4908a9e4b16e42d98f251d3d3cfe25e875128f53c9676b80550b6216cc2368f2507c2240425e8a7d123a3ce428483ff0f12180420f93a503ce1fa279cc91d08c611a420f81e11c0e1802792c5b70b663c9475a490f83b20784487855e9e4b3b5c2368f0f1e4a1f7c3ec845d2bb61452792c46d1e1e0ffc1ee8ed700aa16cc7928a7d0f113c962368f0f1e4a143c2d881e30fd13c9e2d98a7c9e4b11b478783ff07ba3b5c02a85b30a2a1f5c3a88f1d274a107c53e86009e3b076c22f855e9e1f144c28881e10fbe11a2182d3b90e9a0c12779d5e92a820f2264ccc990c013bb62da85b71d653b5e7508eb908da17542da94a11cab3abc2dc85b51d3a39545c486bf274a385c16e94931be53abe75f8eaf1d1d3ae623681d327713abe23f8b889d4316d42d98ebc9d0b076c2af4e7d8aae15643ec955c9cef05f4a7f4e6b8966165cb504e3d8862426a71bcea30e223a92532ca6508c51e263c4878d0c01388634790fa9c3f035c2344ad580920faa480c5b70b663ad247fc0990855234e00c802b027907e600a81f8918318c43a88600917b3b643888ed6915f10ec21f83eb008a3dfa456c045012202e2455c4dd09a252fc7d848a980123f52452c4d9211d1a761f484f88ce713747da45378cf21802244c43d1f0d02262dc85b5011219cc20e44858b6e16cc7218db707223cda20ace6b11a6389a116c5b90b6610c47358483114e224202acb530c06179c20a862300aa121434e86150c361b5423686ef09120a94131822c89131b5402285b90b661d9429b8483091210ec21880e51fce3f74048941d18e602e42cc8fe30b2a134479245378b6e16cc45288ab115a20044618901193a14dc3278fd902b6095c02e807c8d3b121430d86230c063fbc36d82630eca1a7432786d9918623fa34ec7650b6e16cc34e853709b2134426e815b21f643bc5e18fbc8d3b16dc2d996a2890b186c311861508da12147f78f590daa10fc2dc8e36890b22a4aa4861b1f0e16d42db84cd090a22c473d8f7b09c23dfc21d8e8d09663a3a242c4cd0b6e16cc45e96a280ab105430a8b5300aa3e0c30a848521ee186c3118fed220a10fc3ce85b50b664f7442188d909b21622242c6150c36441421f85b50b6600fc7488e8f0b220f9a02ac4150c4618547f6861b220a179c5a9848500aa44142da85b308da1bbc36c8eed1e363bca02ac181087610c487b90cb18e606c40da90eb1f7241c43cf8054890b105402286230c2a3fb430d910516a616e42d9846d0dde1b6415284850172039424488af108a247c7dc869d087643dc277950a8d3b1b6474944858122432c2188e92882b179c5a985b90b661054242869d213610fc2188f6b210231cc8458ad5116622c4453891711821b64244469d8c22425430e8fd50d3a3dac454c5b90b661b6c00480e71c411a7630e8fd50c22425430185b90b6622a483087c10faa1ab407286cf091222b448082630d3922a630e8fd50c2242543018e1f0b7216cc36d8263054222a42444e1f8c3a3f5430890950c0611fc13182a1045b08b441e88030d3b1d943274485882a2d4c242869d20c218747ea86110c060a8484a85b90b661b6c13184831153387c116469d8f8218747ea8611212a16e42d988a921021ab43678483114a22bc45888450d3a00247b5469d8bce1a72454c61d1faa18442099094890b10545a985b90b66426c24288a9114a39f2460c0e50bce31cc8458e77017922a62f38883116239ac840869d98e62b5484544859ed6426c2dc85b301ce121445788450d3a185c9ee8fd48d3b426c5a985b30b72039c24288a5110639ac84088ab118610542f490950b6e16cc3b2852f099a13742688fa31f42422a20acb53082a4254308909b0c2e3f54847843b0f3a16e42d986d9054a1a742414415a11e2d4c20a843b213618747ea86030b6e16cc3b284d90a5e230c47f86db04c6193a20ad08f0b7216dc2d9876509b214bc46088a91c790f5e1eb8c9c882716e42da85b30db6120c45288ad1106240420a85dd0825105e2dc85b5082d3a0627294849cff13947d04e7d8db2120a713c5b50b66389a73dc5b50b6e1bcc254499581e2265273bc1b1036a3e8c64f906095ab1bcc2da85b71ced13562da85b70de6135473d8ad5095139ee2da85b30f3a13542c44e79812200ba73bc4d10951389e3ce858896a742841b49605007e442c71385b30bce186c887843f087610c436a8f8b21fe434c048941d2a9216642c880b916a63b12713d05b1cee442c1338e269cef0da48504e7191862222713d0a1007e389c7e185b90b664ec488786d50c0a120c45788451eae4e847f94e6f811602449d24e6b8b7216d43368414993b16e42db8c9c882f021c20b4e69899a0f9a730c18b0b15392e2da85b701fe12aa723c41711a7220c4694e3d8db6120a71dc109005d38e60e885129c6b1d34a2a4e279c6a42848878e27009216e423693930c2a442c36a8e379d26501c7444e35ac0e4282713ce351f1642847138e3f214138d6850843f087a443cb7a90fe9c4f43fc21d96f9221d38862448e1f915220fa57bc6f705f9220610088808ccf00f402d86668cd32bdc3348e9108ee3a22221c44305164e9270cc3c10e9e1fa219cc73f0fbe0ce411e82ca8fff1b040904737a99a)) (q (ReplayFast.packedGroup 6 0x16dc2d98f371e663b94b1c8e2086db0d64073875d099a01241b696210bee122630c86ae86db01542db85b306b23cdc024846d0912187c30994071e660db4772448980aa16dc2d98ee5009213341ac80e70eba1cf42b085af07ca16d42d985b700aa3cac02486fd0df65a1437c83591e6e3d3445e86bf1e660db6347909a86b316d42d985b700aa3cac073875d099a01242d8846d0f0a0db41ac859b0f763b9424488ab0a6e4e9423181e701ae3c746ef9471002e59841f58c528a6f16dc2d980490f7613341b68abb157a2dda244c05508da0124073875d099a0db41ac87bb0912187c31086130c4912262da85b30b6e0154795841f08da0124073875d099a0db41ac8ee50f761e1455d8abd0e4a2ddc30082af0b6a16cc2db8f2b0b6211b47a6853719b618ec37384691e66035c23f8baa86b316d42d985b71e561e1455d8abd099a16c41ac841f1dca1224667858320da22bcaea8e43071639d41e68934915f41b42da85b30b6e3cac3c284cd2c3e131c2aa8fb5070204647218c5507160f3473a44898f0a1f2430c81731d0e1bf4b0f8601123a06ec0e981d51aa611a21b6c5b50b6616dc7958785009211b43df87bd06b23b944aa861f297a22bc24490fa86b349c437e8e7c81cf08b42db80550b660db4667835918aa2b04024872d1e6e1614073892d073252c473a492d80aa08b456085b30b6e0d6462a836d199e01243968f370b0a039c26685af20d9039e2db85b300921cb479b870d0fa6072c0e287cf070e0c4c3d494a3125a24bc718882b10fe065c0738e751b6e3774ac98baa81cf07143e785b70b660f24073834d175601d4696436d845a16cc02a85b706b23154560804908da1cb4097943d1cea29e41b683a31b6e558c1688e0a86db080c2da85b30b6e3cac0b981bb036e3044830435980aa08b456080490b6e16cc4ae8ccf15762af42da8f2b0e1a1f4c2d881cb038a1f3c398872d0e4250f479b891d1cea29e454694091c862a44493892f10da21fc1b6893105f60d641a78d2d1c6238641a2824b0f112a463d485811dc92a363a78e311dca0d3c2c096cd079129e62db85b31e6e0e5c6db495d8b6e16cc38687d3039607143e7872d1e6e25741cd8db6845b0154116846d1e36012438687d3039607143e785b7277217542e7820f0b26394c6568c271d7629b61cc895c88c318cc4f0422d9dda015611685b50b66015475e445f8c32184c37340559d720152116c05503a611b49dc805503ce16c402484611bbe16cc236845f0a32118c1ef8a7d045a3ce228cc7d70a123c7222fc1e703c216c423687e90a320f741ff845f0b6629f43c488ab1d21146628c855308c5118602a81e10fbe118428b495592aa423a29bc5b112aa3d3429b495d8b0a555c58a49558876426a45ec5b10a6f1fa42a7908e8827184c39e4055809216d42d9846d00aa14dc3ef84130dfa14540e893b91d79104e3ef94630d86133402491ed0826187c1f5801918e9104e35f80490b6a22f448e86190c26426c2098ebe8a6f015402485b108da4e94234875107fe012426682af0a6e1a242da846d1d4252849e18eae917b16d453c453787be012484d86190cf23262166c3df0c3214da02ac0490b6211b402a93a508d20f7c20f83ff045a1d44300947704460b342d9846d14fa1754a508a1714a60b744aa47519bbe1bf437c81e30a2908b626680490b6611b430f86190c261b9c84d90950daa3b142e793b9041e1524616830526b9015602485b308da1afc3a880550c3e1864309822d0a92173c762909b08271b5484a4055809211b43a886fd0fbe518c36186c700aa1802116c0490c3e184c2099081212a1b5411644139156012430986190c42433c88284131fdd22ae02486190c3e38f23a8c7df1e1e145422e890e80ab1afc3ef84cd08da006453683eb1e4e173ca5094e32772164c54f81d129e2145c22e8c52809311b45a980551dae3c9457285cf2772164c2c881d103a622f43a8804907ca4e9423287df0d8e1b0c35f94f107ba145445584bd14da18023a8c8bd1e4a11b49dc81d503a6074476b85cf0b22528457280550b6225745468a9315221d424aec95f12ba1d4675387510fbe247425e85148ea31e243f493a50ea2107c3004a8d917a3c942368ed70b9e16442c9856129c6175423f8cab1ca23ac43d5c7d303961f3c1cc95e9105624b43d5868927863ab245ecf251dae11b42e785910b723a64792846d2772083c0e88ed70b9e164c2b094e329422b942ea8b530b722a346b18d69173e22f45d08f170a5631225d0c5b9039607143e787111cda331c6238e2f07320d3c7794a8d97422d4c02a8ed71e4a11b42e7859315ca16e41ee8a8d1c6e3c9423693b903aa3b5c2e7859115ca01542d8874d060a37142a583e527a622aa546d3b903aa173c2c985b90b6222f4546874d060a152c25e8c090fd12e86792846d2772075476b85cf0b22164ca508ae500aa2d4c2dc85b117421d34182854b0fd253c41f28e8911572d4c02a8ed71e4a11b42e788ab1c792e865cf88bd08fe2e82455c54911563d025d0cf150e223c4a5cfcba10e222e7a753c5f10bea0ffc79c4ae58b7216dc74d8f251dae11b42e785910b6e3a9c792846d2772074c76b85cf0b2252842ea805516a616dc1f28f41275e4e9435f8ae49c7b38f4840404980923d02339ceff0b22173a024c4cd07d6) (q (ReplayFast.packedGroup 6 0x1e2c60e492d88fa2c8a487cc0128de1bb2480c0d51a2a4eac0f586c9271923ee0ec81b683370a0c049819a917b1cb43bb48b78e9e1dd2457c98b131200ba455c43d087645a2437c10115ed217e33c842a906b195432d86009043459c0f548138bf617b435747d3a2924b4421992ce8307060c5bc47cf8c124b5a055c0350466204c05546618c221a9c2f785e70cc11eae2fd85ed0d4d1cee2fc85eb0d4d1cbe2f284068e3f17bcadc46f987861b043f446e78cba1dd2339c3c1029e359c3a7834686070c0c1a145d9aa7206da2e9cc090dd117262298fd6893318349fa8c8487df0fbc84c849905560a4cb398f68893302c4823825d07de42641e184990ba639242e48cdc8ba70efca35963520fe10e47b44499a08e02c412e83ef0fce339c2e485d92bde12622e4c3ef208e174c2e483c1078634d41a7807517b517661f790470ba617241e082df1aaa01d41a78bf08b931f9c1e183bd19e61724af78f9c8ba702c41df83c107860ef469c8d4b1c920cbc1428283206a17dcb2845c987820f0c685835113dd12661e083bd07e3353c6b783511b310fbe1f7962d2cd6408a1f7d62d1c92408c05883c107860ef41f7963b1fa609641468cdd1a7234d48238351069e351c5ed865d00ea33cc6a243ef87e2417cb168e49204602c41e083c309320a4469a85c9208e0c3c1f745c987e216c6a0680b0893302c411e82712cb640d484980b107821f8c1e1831d208e1dc484f832f0ece373a1f8c0b12126097cb168e4920460f0c1f88f6929763f4c1468cdc87e302c4849825f2c5a392481183c3052233721f7c32f2069060e1e28b688237474c269933e800f001c84840518dca1ab2027c21b1069001e00396df1fd1001e773804f09320fbc02880072122425c86486e70b761704b7c90fd0236124c86d411b91f6548a028c007212201142e9804fa12252e4003d091000e0da424c40078b7a170484880071e0e4322003d091000e18241b483ee800f3e0404390912dfe42cc01a86e7043208bc02885c9000e013c880405186d20002027c6730dce00d411788411222210c411883b1162213404383d504323d442dd85b10b82176440488212c2e047c38c8e0100a60144027906f03de060c41881cd10de21a429695b72cba40fc7918c6528a243a481784ad06e20fc4720400790865bfc85983d50df2045c2ec880900a6001c80b826d02351be67db800109e651fa373c6f90e3e1b9c30c82a121da41ba392c08f1f651b9e373871f851a40ba373c6e705463e02373d1010e3e17643738673011e4244397903f0e76216c17f83630e491cee01b860f10764fdc13182a507de404487e472f811e0dc4392cef50df11c7e3738fb705463e0404786fb8082592237cc2a521f91b9e150906e8bb303fc07e85d88ce71bd437985d9a07e319487445d38fca4ec4374455ba30e483490384af81fe135c22fc6f3095d05dea298494822b05dc08a427788be17642eb885f04ed117e117845d10761774426827688bb419411744019772038470443058e9a1442157c72f0e3e18020e5cc090dd9071618f816280ab18cc200404980aa01240e280e789da0aba02ac0550b7216d40738e9c838b11b42e7845e81cf039c02a85b91d12012430c85e700aa22aca12845c81cf11b422f8f1b00aa01243e985b9039607143e785b701ce17c49dc8305041e32a4236845f0ba6175402a80490e1a1f4c2dc81cb038a1f3c2ad84b31d323a947278a6d1845156e236845f0ba6175402a80490e1a1f4c2dc81cb038a1f3c2db8e671e1630fc536867281cf11b422f8f1b0ba6175402a80490fa616e40e581c50f9e16dc2ad86fb0dfa1b9c7338cc30df2164407346f99e163bfc3868a6d1f4e30fa373c0551e7d156e236845f0ba6175402a80490e1a1f4c2dc81cb038a1f3c2db93b9041e0824182855b154a2ab44dc898d14b212cc5368aa28ab711b42db87cf038a072c2dc87d30092015422f830507c24ee40e785d30f1218042ad8591096608b44aa8ed28ba7164c2e7455b88da16dc3e781c5039616e43e9804900aa117c18293b9041e07542ea870d0b621cf42e785490ab6174c71e86750fd21d3477f8e671e1629b461f45d39cbe3b646198a6d1da1156e22f82090426075402a85b90b6216dc6618b0d196e1d3423f87e90d763312182d3b90412083c0e785d50e1a156c2e785910e7a0c1477f8e671e1630fc5368cc28ab7164c9dd445d88ba426a0bdc17b1eb5146601c8e7888bf16cc2dc80551d3d117621f8f6a845b1e24166855c81cf156c0e785d280ab012423680e7045a015437e86f908ba3a84487851488bb012402a86fd045a16c4236875108ba3c3a02ac04908be039c02a85b30e763aaa22fc46d045a117c37380e70b6216cc53e85188dcf0f841ef83dd14c9146648e8ea71e721e24300841f274a079c28c87e888bf039c750436d8f12180420f855c86b357ac01b80fd116d08b648080e781ce0394a8085b508da4ee42ea81d3045a164472a422d88da538c2ea80e72a02158402a85b519563aa472885931d163ac423f87aa81cf54042da846d01ce1644a508b8881cf015423694a11709015611680e70eba015426680490b6a16dc2d9846d1e560d641b6845f199e14dc39e861f0c32255477245378df61bf464b445f8b6e16cc79b84cd0b6216147a985370d7e377c22f873c8a6f) (ReplayFast.packedGroup 6 0x4a342298833003a109a0aac09508ae109a018c00f0ab6493c220800f252a10fc94883ef207210e49478219022a2d2425592930a02385c93594050062223208ac00f087e4a4422092950b9a08641f7903908724a3c2a4854f0aa216549498115088a114c22b928d276a18b402985010d1a0ff409e888d008e21149ee91fe822b003c81c83ef19b64a4c10c8439251e1a84935829f02aa4a3428085c9012a10a42f381148b9340e41f78155276a1724346813d03f223cc00981f71c322082346c3ef20724f522e4c51110d61d34670415599b620e441982d902aa07aa2adc00f249e086421f929107de40e4220929508724a3c344855b0a7215242a792930b921a349e3929925121bcc26886d10d42124c24a926b299a57bc12e82b719f51b462228453251a18b4029850120020ff2346c00f08824a5421c928f249e156c2a492930a9e10fc94883ef2072336c346844508a6115c20f8421251a18b4029850107fa223442a88450da204d46a482570c2e32148ff46d1801e493c9de8aa3050e49aa346c43f001e4a4421c928f0d42124c24a926b0d9e039414f82b71546213c42c82f904ae0964332861723fd172637184550925156e0078439251e385c935866f08824a5410c85a70366169421f92911692086c1f7903909564a4c1ec855b0fd21ecc6819299088a114c30586f3251a18b402988ed0a0222141fe455b801e1a243eb87c5064247fc15b892a89571c047d042778872003c9478441252a40e41f78277252d12a6280928c894f134494c43f384a651bc02f93aa84ef18d413682770952179c4774219887e003c94883ef2072110494a8439251e133427884e525324a4c30586f30b924a3428084a707e6179c4778219249e09b4254c05b007653bc788807b01aa4f5210cc62d0431129e0078439251e10fc94885c9251a189c31a924f04330f6421c800f251e086422286a1181e49aa1f9c00f08824a54272929308724a3c21f92910b924a3428084f125321bcc2668115088a09dc10c924e84ef00ec02d826d290601f4a518664843310e4007928f0c5a014c1fe888d111221544038aa3095249ac29c8e16822b003c21c928f087e4a442e4928d07de40e435088cf24d60a7c08a86650cc61b8c3f48e190e9a520c944924f058e097415b8cfc822b021412b826d04de493c8ff8053056e00d413b403190aa2a8a007c4410062003caa4811506d2469a08ac3e909de185495d400f822a00c42209549001e18148d284ed09c246a400591a2801f1814a5b869909de13a495e92b50017140431483d50eca13443798219001e002c1fd88891002221448888f911da129c3894115806210fc21c8441022a0fcc05092af1c7e46821f9d19d1c7e4a7208ad2a71c7e467a050d67908a64e4c009801520161012018c43f0872045400a803101424e4c30a929f256259e495440a1888210e421f9549022a005401880a1099a00cc04f96df2726187c255809b0ab659e4959920517fe0fca2adc4cd0ab62c3490044ab80662de490143f38eca08763798e0081434e4c05084e125364ab4b3c92a481432da4957403181425b7c01842198de618a430585010eca12b445988b11006245cb4a40318062182caa48af709c20f5408a84cd0872481c90180ff0de6140404d84ad23de201c1b4821d0cde178c314920a814300c4aa48af709c20f5408a8015099a08647a5883b108220f4458891110061a3436880ff0de6028425583f309591b469ca92b68d1b182c5bb44ab8c161bcc3468bbe8063552457b84e109da0454266843908824aac82292b9013603fc280926d06d2581495f86030c4618a4906803104c63214b26864b10761b4c3688761109a2004458968307ea27fc25540318062240a57bc115002a110457b92bd0c3e4e4a57bc4412a92133430596050c46185490492bb1e9618a4420883d1222200c3b28af68ab74a7427692a087f3114c2024115a0825814aa484cd07b610fc21c84410bda187c30a83e3022a00bc02683f925564acc95f8b53085610a4b3c92b90a72111495080ff0a025a021fcc3db2a920f8c2f68115005e013430a8623087e10e4220855b162a2c8c7a5883b10020fe427092a72576586c5b443f98c2a4a9495b84292cf211141fc929a96d34a9cb3c929c96472c8c903455b87b655241f185ed022a00bc02686150c3e188c2668117087e10e424f80a12406481421584292cf214e4222855a814303fc1ec803304323d2c7c280a110750456aa486150c3e188c30185e5099a00cc21c844116d20454952920325522de69558b0d8de60ac43b28e00822b007c07d8117085610a429c8115088a0544203855b16f24ae495f967f2541156e9059201240e156c3148501161a22ca5bccf4b1076210441e88b11222200c22f92b725362dde3b2862915ed2da627084bb08564a9a5a9d2ab1b264af2591d2091b26480a58ad2af2546364c9564b0d910a0fd257bd6930e352b962a484c89583184c30a9298957709141654aad828258246494aa582ce0e4c0cb41c38ae6070a221c28301b6110a551c2b71c492a7e2df952e95230e741e54a8daa4e0c3253cc5e90d4d29b630796a888a309b422882ca94cb08140dd49ef928e319a4dcc03b1c7526361dc8141105d262e4c58c61187211c4621498b987631124c4c1d9070125762b2840d12ab172caa185449263)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e860ab8ba127992f6eab38c5905952eee3db87e8975b186458a4ba18786082c03781eb021a025c6994b69a896127203ec07d06df0dbc03f484f8e02132216bd5f71f3d09662228348847f123c377407d85ae170c12c823f175a2ee45d0825900ba01f401e8760888b18ec3ac89e085af017412c807d007a00fc5d08bb9109e08fc0a1805d04b240a45d082d71426111424786ec85af08fc0a1805d04b201f401e959520525bfc20285ef0c760a1c16b8b6919da51041de8d370fd212f63dc961c85af0964aca805d080a17bc143863b0be2179411f814300fa00f4628902917422ee4b7f83dd05ae2d4c1de87e9289656441ce86a90f2634dc91e8ce085af12440e54259897a0b5c12c82e71a75096612c8df7097b0b5c16782db04b2362216bc25905ae3492222cd2f19fe0b5467642d7a4ce339212cc25917425bfc02e83dd16f20b5c077848f27de349c20184050c7612f42228d0e897b17c41de94b10fd212f43dc85d2897b0534037820b0fd221ac40c944d097a500a16bcb7917421bb212ccba104b20b5c5bc83c589221bb216bcbb9047e0f145a9425984b2347c16b8dec84b30f1412c8b69078a374c16b8d4284b301745dd8b7917421bb424784050c76100c0a68d270dd203bc23683c504165bfc1ee82010ffa2f6c16b825910d620643f481650ef237bc4ae8df284b302c412f825915863faa5edccf719c92eee1e28b1c974f035c24780f897470534afe4ba1847e04d43198fd716f21994247938a973f4fa42d54839a46600d48af44098c761d344f0423f881208fc07b83d116391d863b091eb107128be2a587928813017411f848f1fae10243ba44bd90d61fa40bc944c888b33dc818423f847e564c58e423f97725bfc02e83dd16f21bb49c586eb0c663f5c4f080d708be1d3433c9457088a082c71a80f9066631cc25e85530aaa0db49e98a2f13a6285c11f80b096f31afc6274445a05231441f680f91c2211140ea8705153d2dde33a86770fd12d4e5a98b1c96d3374c6764b538f42050c2a74b23857a54dc77a4b17872a2c5a58fc3130eed2c56a3286010cf64eaa19ec33d20ad2c363a795d295ef19d433d94d283ef559c0fb8af684ff09fc36294d295ef1a8416344b7896e05460a884448847036c211472997ba48ec30292388e3b1c743948600958332f4ac0416f840605bc0b14aa383a6058a513cd2b17764f046ac492baace1a82481c4b709f523b696984d125b5233e8ea84d923a1102631d874d0811222618e877686971d3c1a548598b5e16ac2a484fa90a70844a78468d8cf61a32427c84f23d2097c91c484f84c6096493048398ec2479412f921c9013050c376476399ce35bc1778b328ec3098c5d34713997a02fa371d21d0eca4882369c6fd05991b463ef86ec84f3134c3b1400d86ca003413c468d9dea0a1404982ca8847108c9d245c98f76289a2adc74d0ee9153e06a82ca895701e401e827088bf035c35f848f274911163a6851485f307d42b485ca85ef19ec45c42af855e371213bc14b271909061c382a11f29086615d86e8822b1d649cb4031963e2cc2007c00f08724a3c21f92910062045400e8277013649ac00a860501ee01ec94482410432493a13bc439001e4a3c08a8099012a0fbc81c81eb013600740188605087e4a4413b814b05ee493c12082c885ef00c40078439251e0454944809b043249aa13bc00f08724a3c08a809b24d60a7c0188605087e4a44aca8fbf04ae039436b8241249e2a8c15b884f10b20be2120c257048209a494491ff0ed6549400442418c5618a492784452519086e31080c0822b003c08a924f08724a3c018843f25224a2410c926b0d0a1a8422b82768433097c36b82ab0c56181455182b7109e4e6c40188590482191c1a882f6822b00c43028439001e4a3c1ef843f25220fbc11186d700b6045410d821923fe00f43338f1108be03bc40c42198012098c10c445f84464e3c788421b88560b64b474219888a4a340f4c62920a50456222928d0c52095c134928923fe002441e88030ed6191a018c00f08724a3c21f9291022a493c2209295252e00c410c8635055609b40f4801d0136094415d93aa83d3003c08a924f00b6003c94b8031233604549278439251e10fc948826d08824a5410c86350066094412982d90a92154410d92930446466c1ef83ef20724a2407b81eb02a600f48ff860d04c207a2222c4531c110ff632b8dd485b3385ca4984268437003c21c928f08824a5421f9291252e00c408a924f043218d48cd803307de40e429c85490a9e3284949821b08aa386494486650c2e2b048ff84d70de6117c1188f7c843715442a786350d4207dc24a93ab0b9a38343f4834103d508668cd81e100be115c0aa88330a924a3494980ef092a16442ca85130a02134c66480a5174504560078031233600cc21f929108824a5421c928f0436086404a845702aa10a435085490bde49ac650929305b202141ec928d00a6045210cc00f047a0ff410c926b08724a3c342809b04ef4eb41434219801e086413b928c87fb003c10c928d08724a3c350926b04ef2a8c15b884f2736343412e92888433086c0078031233600cc94b843f2522110494a8439251e3fdc229883324d6013400e8085084e1524650929307b204564048853154500c60079297087e4a4421c928f04ee493c2ad81150062) (ReplayFast.packedGroup 6 0x2c34451898d1465207e23781f502d21ff49df84ad872a27e219bc33718862a1a0fdc52903f62f6c2d18a9d15c611bc9a74337830e0f741f08c3b0a2607440ec8337095a14b42938991048656744b942438ac2060412144ad830e0cdc1ee83e11876144c0e881d90ac2266c2958ab32b3a090a19bd46307ba0f84ad38c431876144c0e88aa503c20f7c3ef846b03b21f5c2af85fd0bd612b419b881f10ca1cf443b8991132e268c4c78711081a4ba243bc52b14e921962cf89b4903f30ec428881f0b3e26da428c02d004600a400d88ae903f14ac5494337a8c60f741f0851303a21cfcad38c4318762a9409f8355066e219443b886903b20f7c3eb855f03c21f7c40f83dd07be11ac01680230052006c4578a97151e07bc0b488e31e8a286a256c59d0959207ea3183dd07c2144c0e893b908da1cfcad38c4318762a9409f8355066e219443b8869114221d40f083df0fbe11ac0ec87d70abe158442889971346207c4c7485187ba0f7c23583e10abe07bc4718851125e2c944bed44b14a924be5578f35159d238e0bb8b2513520e54508485194562874510881f881a4fca1aac3dd07c2569c518424384860f741f0851303c20f7ca3187df08d607643eb855f2b4e17f42f585f90be614b44e18a3515962aa40f781690772324c1ab85b5155a21940678877144a05dc4d4833b872a5052121c3dd07c2144c0f083df28c61f7c23581d90fae157c09f873f1876310cad384ff005a008c014801b132e25f44d0898f12e6266c457846f03ea05a43fa840d0b96257447188df0fa2219c44d8ccb06763cd42268355048512b661d8a75130e12a662184a78a562a1a0cac92f10fe2c920c3c3db030e12b41889299095a06cc25384a9103e0e1c08b8a750bf217cc09b85eb0bfa264c4de819506220f6c1f091ff22864a4c01a86f3054638020cac1ef0ac20f6c1ef852d157a16442ce8a9515722b1c0b4877b0fd6065441686890ed2344240fc4ad094e061c0d98a750ac204dc188811707b60f741f095a71886207c4e3897313560d5c944481f98860f741f095a707b64a2494c89830ed20e741d589a115c6293c0f794a689530c441ed83dd07c212a494944ad830e328c2538a74830f129c18f831307b60f844288c590a0247fc8a1919b251200d4650818702ba207c45884ad0bb60984b0b4c5987b60f74946485187b60f8494944a787b60f844288bd906220f6c1f084a7252521461ed83e1063e0c4c8cd84d325250d163a7834485ff04041b282ff10a25142628c13709f52c460b8837c896306d49fe41998b6e16d425840e9833207c40744aa5879e260a51ec13709ed27d673b85ac93e329c424a840d183a29ea4e4cb5529a526fe1c383c7079629524c4c301068a0d0c3eb89888dcf1d3c373496b8fae1dca4b1c31d064206fa4afc7d70f8925164a28a8e92b715949c849598e721f2a4a7c1b309f525161ee83df186525061ee83df0d7e122c23147378d821cda470c9bf18ca2722208c59318a105de0bb959314a905de52a8177082111d605b8d36882350f44da417794aa05dc23a841088ef0f741f085b70b72263c61c8aa688231044470856108ee02944f84477988e27d40648a1103e217f42f585f90be6514ca0a84770fde20a2470d4530822311c53f8a7103e22a2c1cd80a30ac211dc78488e1104e2a9425287f987be0f8451e8e7714f511d65f48a5488233344208896b005217e45488c58882350f44a081f5188e256c2b087f908ea172c4708827128a25644a78411070e0f2a208c3e107be39dc4b181690ac210424acc56112b24a0a208c41112b302a44ac417794aa05dc588821512ce508449e852918ce257a588c96d042a259c290896118762c420bbca55287a05da64ccc9915ae1fe456f4c998fe61fd45694c7587b60f84639c13b09ed05de52a8029003602e40bb4c6598ca2b62633c3db07c21ccc27a4c658ad22b3a62cc289293a31560e983d098a30f7c1f096a082ef311c1ed83df18a205dc2f585f917d21aba0bbc93315361b040bb86ea98a3314436785eb0bf21aac1ed83df12662fa45504c518d9e17ac2fc83db07be1e54354893305da27c2624cacb14960e4c41649bf937e15cc2bf8aca937f270c2b389be983b165460e4c478d960f741ef80e108d531160ec81d10375310e3a69462987f0f741ef86bf08d530ee1ee83e1187305342894c338d7e118a60ec1732ad12f6e296852317b62ad43a68ab097b7148ca318ab096f303849d44b21840604bc0dd44018bca17c432885d285834074195415796420ba4687407d85822de45ed807d07865bfc9c484450fd24e242228b7908021a0c0ab4c0f9f9248ea5edcbdb00fa0b04ab38fd729652e8659882ef1ad9055e5bc840102ae2ffa200c8eb08024eaa0abc4012712055c5d0828906f60d1a5edc07d05822de4b7f8bdb0bde18ec31f8de51e9e58725edc07d1f3e524cab3938917fe03841608b79174219ec5ed4bffa9be559c2014bdba7b60a225d0d6ff07ba0054aca8ba11a090b0603e8bff00fe035469f805d17b64e242228e0929260b04aca83c32dfe4f6c14486830fd12ffe03e96ff07ba2ffcab380e129261b2ca6f938917421e841ee96ff00fa2ffcab380e129be1b2c9c4949317424f6ca298dc697ff01f402e84051c1231642f78bdb058e036406a87a1231a52c25eec14d02c5)) (q (ReplayFast.packedGroup 6 0x518c3ef83df07c2144c0f0846b03b21f5c2af8355077204fc61d8c430ac20f4c1ed85a7099a11dc0f780cb15ae2b34555846f081a20e400888cd118e227c46f952b0b9628a43fe8176819704fc1ed83df0a5a2b2c554840d1072032c236847307da259a065c1690b6a07bc1dc83d30022232c46688d110ce227c41795b72a56032411e8a252932259a008c169043e24942a087d1020258442e388bb019603340084477843e0f4c1ed83df133626844cb898f08ee1fd40fa816908de103417c883911be231c40585410196033408088052c21141661d8c43095a07ec281c4a913360ce629389a083f70f74a3187df07be0f8428981e108d607643eb855f06aa0ee409f873f1876310c2b081fb133625cc4c889a1132e263c23b87f50b4611bc20689a30ef6239c43488f50d7225ec0bb8351067107ee1ee83e10a260bec2b081fb0a5a270c55985a315b207440ec85fd0bd617e42f9959d02760ea4651941514aa1c3434a867083f70f74a3187df07be0f8428981e108d607643eb855f1886158456b89c7159a2aac0fd88df118e3cbc6ad8a4e895b10cc253c86514e910ce62184a71876261a19bc3db07c210cc8aa9163063e134c88d4197873207cc3fb85610a5a0d7455e8b250b2221f443c8a95157220ac43a891902d2065c9f984392af5008e19b802314ed12863478b02830f061c55985231321061e28d851f1335008e0c38023089a0f7c1f080ad0a061284266851b0a3e169456c899b1cee52c42828a4a8943140c0c38023089a02b425086b31022148c2d684ad156d16b60c38023089a128435988110a46206c2d689a09037061c011844d0f521282408cad715661ea609d87998e66328a359c5250a42266c55985ad826216a610181b70a0f07640b14505871a2952281c1870046113425085a314ea146c53f44a19386146c29085231376271c0638972889b1134a6889b4889b2a2c4328193089a21444db820f025e23eca44444d815a21940c983df07c211344b985ad296239dc52a838d135d113605683db07be0f8460e94e314f61134aef8941095a12844f8932e895b2644a588a55072e27da226ca75043b1cec1ed83e1130e2a0c347812f0235033e1ee83df07c2033a0c9c51f14e9033e9a985012695031e1ed83e10e663142011c1870046031c28e821d14ea16740c980cf018d087601183371035031e19b8a7680470cdc0c383df004608740638ab10b3a164454a8ac7157211342528aa7081a1fb48ab8abf014a577c4b044a5988e3d8c4a08a1f12c20b8455f444d873225f2063c0c7095a25f2063c3db07c2031c983928b2376134418c930a843b008c0c380cf043a512c52a8395150e27dc1cc838b03020f7c1f0844d090f27d4528444d8e5a0f6c1f089bf11d911261ed83dd09a21404995443387b60f8419dd16309a245aa007c00f228908760678023030e16740c9c97d07322a2a067c1870159008e19b8187004629dc056818107be0f840c98ab317b62644a588a550716033c521419383020f7c1f0851b0a3e266ca588a550716292c067ce770b4d031e1ed83e109a64c1a011c3370ac20f7c1f08023018e2af455c81f51cee165c5228ac70efa3c8c3f78393294e21b408b892719461c343d440c78046061c06380cf07b60f840c9850122c5064e1ed83dd22b9033e1ed83dd07be0f8405680cf030b4cbc2809324819f06241ed83dd019e14040c284f12395061628084cd07b60f74918932b055a00d410e40cf899a0f6c1ee83e1019e13c4993818503ea16dc282850703261fbc1cd808707b60f8491a9089268200d43cc8a6d1c0220ec2f088832dc210720c9c3db07c248d49a080350c1e305453640cf83120f6c1f091ce815b0f6c1ee83e10159031e1ed83dd07be0f845658e770b2e292c56c8393015b4c1c2809302804729fc0118337030e0cec0568aa7188e287c1ef80c712c2117c16f8abe818f311c16e8a1e815b061c19b8023067620740568a71188e2862056c52303ea15841ed83e1018e02b4067872b09f6064c21980d7026e24f2219c72b07ba0f7c2328c3f08d611b43ef86b30fb21dbc3e286410d12244c5414193826e263a056c0ad01861ff40fa81690ac20f741ef8193277e11b42328a70832714e40c081170b52328a056c193089a1ff41da81f502d216d416882df1062202c41388df094a112417c8087006610cc0568811090d064e1ee83e10a06141c98740c78a72060406385ab0ffa0ed40fa81690b6a15841ed83e10e5613ec08b881f1062202c41388df03260be4a2180a508da251454d481f87b60f741f085030a0e4c9a19dca5514ee148ca588986819f0e6457189a30e663472011c1690a72060419b81870ac216ac0118abd15320cec0bb8a55144a52c44cd81ef2b22033c23989668677103422685fd0bd617e42f9833a889b0f741ef83e1261a1404989402382d20f6c1f081f5103e008c2268877153911362a2846f081a07d40b487fd0b96237c463889d1136113244ec3db07c22b1443bc72b18a11516a588a54889b15142a087d10a021132011c5fd005a008c2f580290bf217cc00d8993115e103423780cf12f605dc3fe85cb12aa237c3e8889b118e11342808540819f10341dd8f350d72033c44e85c71192140c2a0481f83ea05a42da83db07c2148c5628a950e5611bc27d8117103e05dc50f8f35019e) (q (ReplayFast.packedGroup 6 0xf8428d8521005228f455a402994ee146c063801b802200a40568abd293e004401480ad157a085452a85f90be617ac2fe899307b60f844de801b09ea13dc6338ac50e720c7c1ae8ac707324b0200dc0ad137a17e42f985eb0bfa264c008802d07b6006c1f08ab1027a04648e884cf239d02b600880ad18ce0332056c9870a4a2a1a014c011030e29dc6338028802302b453b8011032a02e2008c0ad0022207453b80b90a36031e0638a748173004453f40298a42148c4d040118022033caef8941015a29dc014801b0172307453d8a6f02d229c2067ca6f015a29dc0088029003606142ce85910b3e02e47b18a7114f61cec541840d08e6033a0c2c0ad14ee06144da80cd002200a400d8a6f0172508452a81f31ec6027c2b08a7115061fec0c98a7b0ff21044abc8a8a832702b40b48a76830b02b453b819314de060460e8a7b043a05a62068184815b02b40c084ad1876310c5ad8986815b346c008c011015a170c40e8197015a031c0b481958a46261a0b4ca770023518c3eb83df07c20f7428981d90abe310c05681690a5a2b343ef81e108d629c461d81952b4e074455281970b8600441ed959d138e29bc20685ab0e7213ec18a83cf258a0e04a43416987ba518c3ef83df07c2144c0f0846b188630ec0ca81d10fae07642af8197015a170c4d08997131e1fd4ace897314de07d4121816908de0bec4ae83810efe25fa0cbc0ad032e087c0fd8c3b05f20c5e294833885f32f6c4c8421f8a36148455a41fb9562149c5624197815a310c53b851b14e9061e2e185fd0bd617e42f98187156214a44c94195815a00441ed83e1063a0c6c6518bd917b6264461d83371561032e06b846a815b032c53f80ad07a607ec05685910b3a167c2fe85eb0bf217cc1ef819528962954545819718861dcc4c989bd152a2ae4252874f07322a9c519840d069e4b120cbc59d015a0f841ed81fb28962a2c52a859f0bd617e41ee83df032e569c53789830d5e34420cac59d00221c343998317151607eca258a55015a16442cf856107b60f741ef83e10fe2065cad394630a26260c3eb81d9070229bc688868906aa065425641978bfa17ac2fc85f3132626f40cb8ac483f700441ed83e1063a0c6c27d41778cba1dda056c01102ee02b41ed83e1063a3142056c5910b3a02b42268177041e07ec5508399079e29520fdc44d02ee083c2f585f905f21a9c4a0821f079e07ec52a8399155d032e53f80cb14e90cde2f585f91526597c17c40cb81960044219844d0196147454380cb02ee004421994b114aa06041ed83e1015a0cdc1c584770e5a11244df92d288ef0f7c1f0848688670f6c1f0831b063a2f62065c0cb07a730ec53b40cb8196310c53b40cb94ea032c2198ac4819714ac4c340118022032c53f4011802229bc17c8689019613fc1ed83e10a36148c40e898714ea1ea41e987bb18a10f4e4da81f50ac22a2c2d587ef066e14e43fc8b4d022e1e621aac7a50efa1dec5234337870e0e642a242f987b60f741f082f9030a10e419b9162819729bc00880cb043e0d540c28a8307a611ce3478a8a86ab0044065821f06aa0f4c39d82f887a7104453d840d12ae3d8c5384355830a004219bc50122b906161ed83dd07be0f840c242f987b60f741f0933f0a024ca210fd5df12ad087625389b514e253444a0821d1515032e0658a71188e250450c82e11505032e06585390b22104460e89b5014a1fe453a8a8b07260cda065c01114f6103406580a713d507ee05280cb081a29ea0bbc177019a29bc2c884cd2bbe250453d84a714e2255c20680a5019505de066859d0b221cec5378a7b15162a0c34780cf081a29c46238f6314320b844ab40cd8326261a065c3dd07be0f848b6850122e100460088a6e80472f6c559401187ba29dca3187df07be0f8428981e108d607643eb855f06aa0ee409f8c3b1886569c011856107a60f6c06580cd193205dc0fd8477030207bc2d5821f15ae2b345558adf08f60be420688df1072231c008421f83020f7c1f0855f05f614b45548ad30d6a56943a141779876310c28140cd819629dc61d8c430bfa17ac1ed83e1019a05dc39d821f12e626744d1859f0d1e264439e8b02843f310c253873b0bfa17ac1ed83e1099a14ac39e8ae309422b7a0bbcc3b29a216744b984a91375033653b80cb00460bec06684a90a8229dc01182fb0196033425483dd07c2144c0e893b9027e0d546218561043e11cc0f7846d07720f4c1ed83df081a20e400888cd11a2227c43f952b02ee0d5c4718a1882ef2b8c5148adf0fda0e640bb40cd83020f74a3187df07be0f8428981e108d607643eb855f06aa0ee439f8c3b1886158401683db003626844cb898f133a1fcc35a89ff12fe0e041c387ed134616743df8991027a2f62065c3dd14ee518c3ef83df07c2144c0f0846b03b21f5c2af83550772074409f8c3b1886569c01185610a0a032c9dc95df08da10cc2d68991132e263c49e859d03e203322d6ca7707ba0f8428981d1019610cc9dc846d2bbe008c2828355077204fc61d8c432b4e15840f7821f08e603342a0c59d14e911ce1ee83e10a2607641ef94630fae157c53d40cd87b60f7c20688390199087e1ee94630fbe0f7c1f0851303c211ac53840cd82d216d41e98011119a234444f887f105e54ac064894912da252c47140cb804629dc282818107ba) (ReplayFast.packedGroup 6 0x58a1a5c22704460d2a0f7c4d903dd12c601c84b0895b00fca0044a18b7e1d42243c6c1157511de01a8a6c860716ec37c414f829e0c0a23ac08f1c09108e3618422809301247d6447180924212237c04921b910ce02490d88853012481e4411809240aa206c0491fc10f7e0248f7687b7012487043cd809242fa1ddc04921ad0eb602490e487270124854437d80220ad419a94a485730e4c5a641ff83fe20a213ac5731059080601a8b9882cf259470f40cd8fde226205bc34f20a1009e19a820102ce09d405b837d004e17ec16982d1288e25442088a5f0c72295c2148a59160a033452e416784ea02dc1be833502ce18e44a1938505ba277a0b3c37d016e17ec0138429160a059c19a8223044a27b44f989fb081a49dc15b925a84eb09d41dd8a0084eb059c1128335040209d411091f30bda17ec35585048403089c112837d291a149a0b3c0b7044e08941be948d02ce0eb423694e5079a08041c482b90c720f7a100c3db02ce02dc1be83ad08da53941008a5f14ae18e42378a5887bf2924520846f147d0f6ea208166879b27b405b837d075a11b4a7289fd02ce11ec2378a010c7227ca1ddc0b706fa0cd416f944713bd0eb626784a102ce089c112837d291a0eec1d6944107bd0eb60b380b7044e08941be948d004e17ec2a18639075a10a45828a3b066a0e2452b8a5f14b2256c52e43bb82ce02dc113822506fa523419a80270bf6277450085430c7227f44f9842913da2c144ad89fa871f035c9d242b9949a28fc23d8a488403298c52b847b14bd059e1ed82b907760f341c7841114be059c100898088230df405b8335004e17eca72848b14ae11b42148a59160a29749c8856b2816296a1edc3bb079a25441c48942879b089c112837d291a25341dd82b914710e3e05b837d288e0e3a1ddc37d288e02da1c7c0b706fa0cd415a94d115ba059c1008ae10a5a275a100c37d044e0884396832482cf02dc1138221025e0c8a05bc201016e059c4d24201844e08941be948d016e080420889b0822b17b42fa8662816f02dc113822506fa52340138019040204544a18433090d04561008115044e08941be948d0bda009c2fd801911ee0e3c4ef89ed0822284c4f9842907761d14af283eb0b2627ec2069304877727b4113822506fa52344ee83350bda17ec3558a012a3e11c44fd857127210e3e1be88f70402089c112948d0a7228e420883da816f0454a2580b685730b7419a40b7866a0b740728227044a0df4a468a39004e006405b853913bd0806a25811482cf23dc1ed4115822a059c147828d0959059e19a89fd02ce250ca2089df13a20b7c50080750bfe17b42fd85f512ee14b4504865d2d65059e1be833505ba2fa44ef411586fa2fa408a413f93a20cd208ac38f13fa0e3c1e685b3044e08941be948d066a0eec11189df134a104410087fd02ce493493482b9027e073443e83c9065e04544ed43cd871e089c112837d291a27721c7c227044a0df4a46851d044a08841e6838f23e623dc1e943cd879a0cd4a2082d113610f361be8027003202dc2818539136227041e6847708e914e61c783da8a070b4419a43e1866a0b44169895086fb0cd4267837d04ea0f8411288130a0649ea1bec37d0a4f133c28ec3cb066a0b4451c4503844a088426783e1066a09d415291f286fb0df42814505854a49ea1bec227044a0df40b888f68a070f841ed84ce87c32a2426783cb044e08941cb839b07c22c444d844cf8bfe17b42fd85f5179d12b619a8221044608948f982b723cd12a60249068894f080c09881ba894b089c111834489430b5419a4487816e0f6a23bd43d08ed12064ba8bd3139d11de113822129620c8c192873311a511d64b8852d138904561138223022a17fc2f685fb0bea2f4c1a2899888e708840138225003211d219aca17066a088c1128ae711d60b144b481d307a225441758942866b285c19a8a53044a088c62a82c4866b285c17a8472827f089c111813f066a0d0c4ed447395021136111822511d511261d78b20886725444a6838b127d104620889a507162772208c389072a26b21f0c9df14d60e4451c43df9402298c1c48a4c87bb31ec91643db844208941e99125052247ca1e9c28d054644d21dbc7850f8d0d5604680f8867308242cf81b8866f1ebc3e687ac862f18d4136947c862b0e041be86830a7d0be63708dde84873b241db8cb0843f18ac304825b0c950876240847b166507ee01f807a83eb00443c5878f1c21013e316804e83df134499e419789b2133c9a04195a7b21aba0c9c1f50afa11f40528828830f1cb42d241858fb21f1a0b4c74f069104f63eb87c6819f4d2499a843922d50336237895a818f2d542a740b996aa1ba2056c1e108d500b60a186e8805322c448b8bbe8047035455d401b89221baa008c3db07ba0f7c1f080110036569ca318513188630ec3eb81d10ba2155c011802905f213d427b802d0e720c7c4708aa525a900b61f0801107b6008c00d8c3b005231cc17c40298046006c61d8c43062d008e1ee83e10036144c0e880110ba230ec62183db13362b5c295802309ea00a439c8ad8805300441f083db003630ec1ee851303a2518c2e8899b18862b5c295802309ea13dc18c81170e1a0f7c3eb855703b21e543f58c7511c2270c18f81ef0702312200dc0290022006c6838a7e805329dc00d801107b6)))) (q (q (ReplayFast.packedGroup 6 0x1ccc0bb480b9a5249e476644ed89da51fa000c001101521de000954a8c6f000431b416f800205ba17cc00105f1150e000854290eb0004591486f80022dda427c001109d21b60008bba80230004008433d80020cf2410c0011041066e000819a90d30004546486580022402339c0010ce521860008b6090b700046fd4837800235220c8c00103211c060008700906b00046ef482f800238623f4c00127a91f860008cda8fb700047a747838002549a315c0010c550436000810c8bfb00042fe474b800254a238bc0012869171e00087828b830004a3c45bf80023d722dec0010b8d16ee00093c68adf00049e945698002503a29ec0012769112600087e883d700040f5442d80021c0438b441b8cba1cb45d287d70e961e643e244058002202c20242ad99ae15ba0f2c371060220da0ebc6d527cd061e09b88248157016c13694e8800f0e64440400383120ab40554001800216ec2df87e1106a1f6c00085bb0b7e1f843b98bb68003000c00381e50b76075c2de882f00023db40c3816309e214f20c3c5bb0b7e209400180070b7616f439981868003000439985bf0b7620940018007000213c4b7840018006001c20d882f211a07943f085c1085a3e940008fd720fa0c642b4834710c20c5c4458449200d10b64178003000e106c84685bf0b82045c216885b1fae41f428096f120960574625485b8b7616fcb738bb68a372ed428d8529184d21467298523182d20d63b98824906324c42b542ff8c320bfa417c0031daa001a2b6cafd15f214845804569a09607943f0834720720c5c777886e8acf18d433141df9d92077c61844498a02501217fc67b0f7a1aa214ac60f17a9077e2918eba82231bdc14a82fe8007044400185bb1d2104462b48449105e0444001856103ae077c2de85670ada04ec39981b90fc213f4a5c876e905f000c22485bf0b762b6a224c0030ac2077c2de84490ad120b601c966300f51f6e0f281d72bf915b6adf8efc8ac7007403d44498ada11242b1456d83ca075ca9845698ad2000c6534569800616f42b48e8e8acf000c2dd85bd0ac63bac77b856d1db9044600185610fb616ec2df83af0f8e1cb408845638ace15dc2b18ef08acf3b842b38eda8adf15bc65f8567197515be2b4857f1de115962fb85e90d55000e41685650b761704417842f000620c4416882f0aca16ec2e08493086e10bc2b74831905a15942dd85c1092620d2416c5bd0b825aec4168424905f420c2b285bb0b82124c41a90c12df210f47ba47e58c361aaa2b2c7e5105e1ba441885c10b7a159421296d5210520be41885c10b7a1594212882f2972420a417c82f1eea1b9421e90c0906317042de8565084a10bc21b843510a220c4372882f29724272418c7e510621baa428c437085e1f9437485bb0b825b547b69019210d20c6843856fadf23de22b2c8310bde17dc2fd85f50ade16f42bd85651d8520e600996628adf20c42f785fb0bee17d42dd85bd1d7a15bc7644831905a20bc418909d086a420a41ac835087610d48604835a1a210bc87148318bce17ec2fb94b90ba520be4178f89086e4342417c441086a3dd2416c5e70b7a1704a16842727ae42742208f6c9057164c63748298fbe1b1c361882787c21dca0a7d33b048a325411a8237029e1cc630087f48a0b135c9848c11264512ae2bd888087c31cc4390856a8243048432e900d0be50086255807e801b1bd4305879f0cde1c6448b884d10b6003200cc027003200844b783ab07c111ce32e88bc8043006419a82d305ba009c28289de80330cd401082d305ba00644ef4021804e00841d483e080431e544a1881308e500660108019284201e240fc20f2bed20763a687728903089c11184809037080ca6c81310a0d2066259851287c30f844a1481183ba07546d1416b82d624d44cf480b80ca30f225cc723097213d2402c09b0d0a0a1a3fec0df005d129e2cc8173094d1fee02e81fa8c9f1394a3a464d8b2217440e8957e8c6f18d41118613278e377c341856a8baf193c2eb864c82df18dc6a94011802205ba3fcc01116291fde0088bac8e3b004438e4401802210023fac0112ad50ff600883fc855f004415747f3802226e23f7c011106908b6008822c8a33004428c436d80220db23c4c0110f111fb600888c08ba700442e9417b802205ea2ecc0110bb1072e00881ca8fa3004469947cd802233c23d7c0112a751eb600895388f53004466f47a58022338a3ccc0111b951dfe0088dd48ef700446ed47518022540a3a2c01114451b7600886dc8e8700445a5473f80222daa39dc01114291be6008953c8d7300444f1416d802205b235ac01112391ace00888188d63004462d46a780225732350c0112b9d19c600895d08c970044ade463980225432093c011024d18ae00894128c030044a3245ff80223dc22fec0112a9917e600894448beb0044a5545f3802230222f5c01127c5172e00893ce8b8f0044a1c45ad802250aa11dc0110475054e00881528afb00449c7457380221ac22b8c011270100be008802e8ad70044300433787322c94a8783368aaf4dd49cc45458a8a0a3489c4545a3ee0a44894451d8a3a4dea2a1c011078632f46b9958085b31a8416c8c571bcd1506732809c8a731c142a584ca8a4f0a8c15291688a3b0a8c15291848a17088411187608a0b0eac50745038a1620ca267c1e1025e) (ReplayFast.packedGroup 6 0xf7404780d501e252645c682cb05260f3c925421f854200e431883dd011e090401382bd057e016c10f85432b01087e318824127fe0a8401c8631043e1f9417582e717be09b478894b11a1d1f96a2087e5043e09049258e5900ea09146168e2b069e483a3f2c631043e564c1548e59078e487a318c2a1048218c491794990fc91e5e80782c68c630a841208631007203cc7d98fc5011632f4a4e87968c630a8412088750d8232f47d794cd01e218c243ac2a104821e5c65e8faf197a00e43e883c301e2534c17b887502ea042ca3986ac862b239418a8c9a91cb0e5c1ca8cb4834706b40d181ea87bb087c47283dc908f0e5c58b47e581aa2bdc4b24745972e0bac5b7467596120e6c5bf46318d8232f401c87d10786009c43a8153062e1bb2282c7df0422050c33a94f10e3a1dc21e9ce9305d63932172c3c305c90a8610f82a1054e3e54b6a912685cb20d43fb42a1843e3e54b6a922285271f64013803901e201ac39d87450701087e10f82a505420b94151829322b5087e15282a105ca090415a931f04c61414ab3925f07a6035416581430eba18c442388f9043d18c66868c4f262114161e982a505420a34172927b04820a8c8ad82bf057a4c7c3048263011e0f0c013803900b61f4407880fb0c5604348e4931b017e06043d681bb0a0a1a7a2a1caef0406150a1e9c2a505420b94151915b051a49ec49f930885cb090401383d30cf61f94360895b05ee259c3088971277a076c31842e385c60b945b649718dca184417b86c10cf60f0c01385fe92cf0f4c4ad808f1f66259a4b7c61917d90be630c82f90d5d25b672882e9170925a6101886a92cf1f94a5a824092b70a8415187e512b61a94b02915492a72a7c2fa42f98d4a0be43d8895292b70a8415183d30cf6455430d86ae8fcb0f4c33d824112b603544b287e507a609044ad89670d5a023c17b83c3004e03c439d857110ea042ca394967857e023c1e18027007203c402d90290fa215f443a4965a14e0b2a4b0c77f0b79256e3f28c6b19dd254631b87728fcb0f4c33d82a305421f948aa43d3851a0a844ad83d28c631d2c2b586310fb61aba49fc0451f8924f638b807891cb0a3c15491fa862b0e6c72e4293a9724c22120c293100a090449e922711ca510449f8951299e14fc079838f0bde48a47cf831524492546149893d1f2a560c00a82412762488a49ec2a511ca51041498805048224fc49e9585299e14fc0799315071e17bc98c8f9f26220c56223831512c12536308969a928b082c07c493d85260a9412082a322b6560c00a93b122a92396149894912ce3e341208965128a0a4c49e8f952b0619ec04b828512a2050c472894d0ed648aa4b3c965052652c49c28fbf2b0656047ca4965852625241208293054a0a8c4b28f8d128a24f48ad95830cf6025c1428951028623944a6876b22b12596a5893851f7e560cac0915a92c32ef4689495d9bb22fec1ae8df88527257412091f305224494149922d2df2488a4aec241051a0f4c152927b12b75be493a4957a962366a4aad0b50dd9090614782a104820a9c89082a923f65be48fa494b87c208e2373c65d28b21b9c4a3c5c104a912260c880ba8483009c120962d0cf60a144a58489128e1e1c352877f089215bc35e8798928f1abc3088766891312244a59441048219ec1429583012e0a8415395852c5a24f41e38027028633dc4a68271128e1abc3a587870b8217d24a3c9471cb5252e2449441048219ec1429583003a34044a586ad0f0e1aac2f2865b042209c4417825492971224a2082412b0a19ec153893d078e0a844a589470d55252e6f482d51d051226120867b050a560c04b962d004e25144a58951028612244a687870d4a09c43a589538b8215aa4a8c0270cba1d9e3ba87770c321dfa244c94512960f2c120867b050a560c04b9585054e24f41e382a1028658dc4a6912b0ece1224897494d804e194c308874b0ad5252e1e590de928f184430c912b0ece44ba120c241128325044a242418482252c18ac08f0506009c01c806b0e76251c18a494b848225260478fae928f0c1c017494587962c6a49ec93d05420a3c15482a723e2487cac2912292871eb40f54941a88233da49fc93d04c2097413391e7015648aa49ed20f051a0a94151926f259256148a349358afa4f9208ec11d2bd524be5978b2b06a22d02493c7b90fc12496a9a88ca923b2d542de41e783aa079c07c46b9812e1ae248cc10b02b1244e1d98328921b251c4a989ee9203183c7ab48fb91b2243247ac5730a25239e146911491c7089c35c857111c3042c0f548df9ce214ba469c74d28f5234604c80950fd120565aa83b0815f021c0c58033015e205400241f5877e07d422448cda246486c0c591889197362c6c185211b0d1c3e0ba802e8c8f177c38786469193143caa348c7846e1aba460c48f278522f65ba8f08915f080c03486a103d6034407586390371228e1e0814b03d522861e1820310d601cc3d6489f824a04cc1be489d841603540f5489b826e1ccc195963b0eed22665fd82d517c51e3620f878d1d0a11aa445c27b02f2545c9d548818a12152c2a684490002323243fc20f17b91c9e031805f03d51ace27296c0843700f410d46738e4e1fda2ffc635062e17fc2b5875308910cf607b80ef0296528c0f586b30ce60cf4350809702fd21e604b81ea82ef)) (q (ReplayFast.packedGroup 6 0x12c3dc8449023652d415e8de526fa09a412482470ff22a7c4138ef5002a01e407b86e2857b012c1d2813a8483174424a413b81f61b0409d94210dd2090477a95931f7d090609d839d00950796009824083932a7c3aa856a832707240c9413b827603ec11b969d296504ee07d94b3267603ec360804b05ce04ec036813704e2092415e81e482770b9c09d804b04e2091c15a833504920af4339883085cf012c2e9933b01f61b041e182e700da09c412482bd0fd20796b4e85e90c320792173c67b056a0cd43b386cd027703eca59804b01f6035424394990d8219ec35785e90c320b9c3e483b11dea04ec3c742e781f619ec357861900ea1cdc173478faca20ca2385c31f0e151d5e2cc90c48db72f644b646cd8d9a0ba460b8e510a56396a366caf3171e14ac5c24543856a0cd41348543058d1b163c7856a8d731dac8be456d80863f12293c10d28e1136e18d84fc85cf1ddc5a840fb809603ec15a8335046e0b9c11a831b04d21fd4165854f003e074c0f0816300410b9626e84db2689046e3ab87530ad503ee17280fb023609c412385270ad91a7e15a8335078609ec1ba86818afa07aa2b6d45308ea012c1ce8dc68a4f5084577449b92f20bb4568856c88eb126c9b28b7c87a705ec2ae4371863e0aaa175c49b26ca2cd215fc6810891046e67780fbab26149c172807501f609c412482451a6e0bac08d82b5066a012c15f83a307a6410414442bf84e20afc122824900d601d403880d5056a0cd41e183710fa209fc04b83e103d637140ac437181aa0f0c29e847506e20ca439683b082372ce47b380f716fa1b6c08d42eb967201d4175452781f6149caf387768a4f03c407d806b01aa0ad419a83c30286534c65e862b0ae211d4af3832881f7564c07d43d384fe1b1207dc2e501f60f4a23ac6b911c10f4e2938d30823745bc36640fb81f60ad419a854329a503ee07882e50e5201ac06a8257056a0cd41e1804b011e11d4315857101f604344258181036a0f4c64b8e171fbe0a948e9811b0d3d212e047884a86e30ad419a837104fa0f8419448518d0a51ac1f0901c909701c405f42ab9762444c155918e90633efc03c8ef500764072413c3a50786174c15e8ef50fd200944348c8a83cb0ca40f2830d004a3bd23f2c75b08911d1634682c68a0b19ec2b542e5856a0cd402582e519de50841e88fbf0a0a074cb6793aa85cb0b9415a833501aa09c428282490e891b161f0877685cb050c15a83350786012c99d827104921b146779453287a0eac1ce8ac10fca0af42e995dd1dea0b942f480251f7e0c343f483288fcb524c3c9d36509361512362c14304e2091c12482b5066a0f0c02580d529a6564c17287930d8a212a3e4d4d301aa091c12482b5066a09ec0f2857102560ca23c9c0f105ee18ac0f283288e8b0b943bb46e387860af42e98ef503d61b760128158852347e4148912a8d8b1b143b5876927964922364c7f312251b1637182a30ceb453c3b291528c6311241c287830eb5174e1ba80971de90a9e1ba81ea843f214472b41218f721122025c04b02422502025c631043e04841e186750c2e50bc5e485d30d820a9c02582cb03a60f3c0ab42a7a862011c30b80272916525431a86370e9e20bc153832703ea1a0c3c487070f2519d631894b30ba518c610f81211585174e090939e87370f0c2be889c87131ea43e442a98736307a153c027047618c2147c54f0fbe050c36486c5104d019603288c88243087cb1d828f043e04843f2821f051e1d1411b8027054e0f2c86f86dd0cea0e243cd85d2854f0a3c1548121054e460441883c7288225943b589731cb52596a208745248d257643786ae92af25c43b5876926410a8610181b6851f048414782a1043e08d49d889648543087c13487452b0600741508957004124364ae82d112f50a3e10f81210e8a08d414782a7121a0a849d891368543087c13487450cf60a144c49583012e24c41508093004a0074b168237004e510403a92470d7a072c07b81eb0d5e05643aa87da8fcb5b7c3f24965a2aa0a4493a43919ffe366a1c4c96507220b441c48b46824304843a2890c927f317c08f412181e61d1410f8237004e51049238121101124361e58d9a8f031abc3c0856a8e8b087c11b802705ce24fc374821f2dbe087c4bf890d004e08dc173854f07960b2c16380932ace24fc24b874503ee314a486c027046e0b9c2a782352cca1fd2175c90d05d625ea49fc97f004e087c11b82e705960b1c0ed868d046a1fd4183867b127d25fe134821e92fb2bb4174897bac8e305a4bbc3e10ee31dfc3b849758152029c585404b81aa0b2c108804a92e742d4af74971a5961d94963439196c60e445bf496790de21b4357496585d20b4c6e883911bd5256e1c1878f05411d163a282e905da398a49fd5a50d5d14163648504908f009c0ed81d30ef606da36ec0270dba1ba233ac67505d20b4c6f5839b190d19d64238674906320c415482a722a1239647282eb26ad239657882ed183521d611e80b10f060cfc437856a9063451c15592c88fcb4c2415591548c631cb43e2454384220b9a1eec17503d50b9e0a1900d0c010b8e13e82a1804e08dc418421f8c620a841ee8725043d0a4e5c082e91c99055e171815682a7094c3d6815303d5087e150863107ba023c01c821f0175090600f87d0843f090410f82a10c62) (q (ReplayFast.packedGroup 6 0x11aa00dc07500350b4641a870109f50a3e3088dd71a2e1ee441b401b80360b5401682d104da0a3a1c8c53f16690dbe18083b085a3006c92342bd8fbe1dca153c7f31092043205fc6331c0d006e016865d2bbe209405f8259005a006ca5c804b035e06d440880eb01e201ac15383af0dcd02fe016865d2bbe20940168653003619740a182a70dca01c405f8e6f1f3e0af43f181e30a2d0af6038801b054e531c47b802d0cba050c136854f2b0a012c83180eb01e2577ca5c86590ca607ac15e86cd0f52254a15ec02d00960af41d2856f070a4fa428683110b5613dc5a842a7805a006c32e814301e61baa148c2bd153d0966b1d802c803700b432e814304b2006c016806b0cba050c136854f2c76096469b880508be20cc1538b3884b3577c01686e507da079c32e814304da153cb1d8659052244cc1b7825912190a46168802d0522012a1b7d133054f23c4486429186ee19ec2b787ed104903ee2be83dc813b03ac07880390d4202cc340402d805a03ec04e836e851b0a9c0cd409d805a03ec371402d81f602741c8802c819b00e48398fbf10622bba016c02d0096027407d83ab1b3500b6066828d12e600b4066428d813a03ec14684b5081650847df9583052203ec346cdf905a62e3a25ac28d01f60334151c27100b60a8a146c09d019a012c13488890c3a050c205942107a2514c14686ec881702743a9428d8042074c02e86af092a19e4235409d819a1a340a1809d01e61bb204ec0cd2bbe1a340a1807100ea012c04e86e90f7a1f043dc93b108162d4441284f5096a0a342248755140e17d2205c68d0286033404e86e900e24ec402587c10f7a577c03a831b17f10276066809d0d1a00b204ec04b019a1d5c36683bf2bbe1a340a1807100d601d407d86ed08da03dc077848f2762204c39d81eb0e7e1ebc2b988270c320274402837727d211242d5850d09ea2d4204ec0fb013a1e642058ec71bf232cc76788bd1d451cfeb0e88130c3a5a7415e873e8eaf03341028ba72bbe1a3403a961d1f3e1d5c3f181e312451d5e0668205174e1a340a186ed10261be403893b101de577c035807501f6012c3d785ad104e18643ab83a32a211d5e04e8b510eae5ae2413c6af2d3a19e404e47af819a1a3453446e78166204c3d7428dac5a0a32346c0fb019a01ac0258889054709c43ba87e30dcd0a36151828d1fa50a8e7e582a31ebd0b4619a82d114a5033606680fb00961a347c683bd0eee22dca2c831d04e2016c4a3468d81f6564c92342d5866a0b5441340cd819a01d407d936f10950ba61ce8282819b03ec02582e907560ea41ce94530d1a4914066468da8a61a32066cbcb1826300c63080cd18d11a3616a80fb0d1a22621bbc68306ed212e07d910685d711ac175483191ba1c5a346c0fb26fe1a32413c33505a2298a1cfc79121a90a961529273051a487a152c2a5276d0206040808f073e0a0a39fc30f070a05e40ba873e859f0cd416a82cf13a91f2620086e904221aec4bb46dd803a1b72148c2910ed644ca3ccc2910eca383a1bbc37705090a46148828d054644f23c7c38507611d4e07d8d9a8dc7564c67b46cdab260ec2364cb450d910bb688682ed05aa2baa364cb5f05a63732346cdf505aa3b12227c20503710ba607d924681eb01142f3939281db03d407681ea82771a343dc85be81f704eca4980fb05d21b04a66815728a6125437642e981f6113cac982e88d1b1b0415a8335078619ce35186a50f72174e08d84488a87017c129413b827650842a141e5803a07922a1c0fb0276564c03f4487817a0ea4025413b827652cc17443538d820f0c02583531672525c01e9003059652640e9887685e7101c9d442e981f6492a173c74f17490a4e15a833507861124165811b0c7a094a09dc04b0ba619ec07d83c305260e943dc83ab1dea007409d87a12d362d5417485e505ce1a3209dc2b5066a0f0c36086a502763792174c04b074a3bd400a8c07004a0074a3585d30f721f042ae83af0f7a19ec15a833507862d5434684490b82094c19f875902361d4c194861b099613d40fc429381f6012c1499593073a3bd4a108015003a01da149c29301f6055a149d61d0d5a012c2e980fb0786526414982e784ee2272149c0fb00960a4c1d195951de90a4e356829329320354360804b2c3a174c07d83c307620ddc224947d01ee0d040f54293a96a1ab2120c5c104a504ee22485c10236094a07dc0fb027652740e983d101f652cc07d813b293a074ca66949300960a4ca5a87c104810a4e07d813b293a0a4c47582e700be078415a8335009600441d8429381f604ec47582450492150c173949d00be03640e994cd056a0cd402582930d4a1f043de83af0f32581405e86c922662bb417485d109ea0bca149c0fb027623ac12285430d120b9ca4e805f03a6076ca669493056a0cd402583b10ef6121c3ff8aef037244cc24a859505261b3417480a7182e057433946cd96da2d945c18b9116522e22339c8e72225121e577897d22650b9e07d813b293a036417386ef0a86363a173c0fb027623ac124949d01b21b042a1848700e61f440ed82b5066a227c18382e6890f03ec09d88eb048a09242a1949d00be076ca6686c1056a0cd402583a3158244cc03c803b05ce2c7c4be42e7870a0ca430c82bd8cee1e2c2b5413b856a0cd407d813b29661a9433d86c10786) (ReplayFast.packedGroup 6 0x1baa155c6570e9e0f044ae419583ea0b9c0fa8195055509666b18486832b1d3c1e0819483eb07d400d95931ad907d6aef854703ea124400d840b090e1d3483341f584ae15a4111890f299a1b049ff8af7296a4e2c0fa82588ad3526400d8dfc8aaf006c15d86ec8a8f006c89845398036102a28ecc81073237221c5c38b1ad513de0948139005d12f65fa8399178112d66c6839918f104ce00d95df226104960998125005d126e0ba86a6890f2f8ca1b8d86869b2fcc6bc834d1aad11d68a9844125f5117e35d86bd1295114605885c0885f17bc2fb875b0ad1102e5f189cd1b0d0eae2ba904287434cdca2d916486ef2584a4840fb807240a407d802e86eb009c0de81bf00761eb21b8c7ad10410d7e2638bd886bb05ec47f41cb8da24f640e54357887a10bc8af41a589fa13ec0d2854d0b550656437819485e716ac4a785a485db1b045eb41f58efe07d2174c1af05d10bae29e810d09f50ba6188878e85a317942f8873c859f148c74642c38afa00bc29e8162855b1a0c142404f87aa013a155c4a50f910a0e155915483370a0c36e819a855710e498242898a7213ea143c09705120a1c0ba86c10fa10a961258210851f03ac0788ec108be278437394c6819b03346178c0b06a2305a121c707064908a607b80f3004e1be4ace42118d461a9411d85d282af1d340ac4153abae1dd209fc71d047103360669646827708f40588255097a251a066c34f06ba38b2040cc211d2214b474a404b855a090a016c0f10815006e09f80cd003604ec025802d0102054c49b8b5707a2074c9d587df10a61ef43b940cd805a020409d80cd04da184409f8796819b04ec00d8f8d284200b400d813b1f1a514c1de804b010218440ab963b04220f4406681d304520eac42986a919f2112433c840908d5084609d801b005a3e34a29804b010218440ab826d2c760aac108913282af055caee42298276006c3c94157aa220e847c6413f810200b44a6813b827e508409d413f827e006c0ab813b07a2074ca4e82c2827f055c016813b07a2074ca4e94530cba04fa0abc28f010219ec09d83bd005a1b7c308801b00320f440e881d3277a18d42b5878302ae046c1a3415782760a3c1e8820d005a012c00d80190102074c9de863503a2184433d856b0452055c12c4229805a4ef431a813b28a60ef404086df0036006432e822910b62092147c081009604ec01686112a22055e1d0969c8277006c0ab82a5010200b409d865d051e227c22842a5805a006c040813b051e1b7c0f2957685230784551428f805a0da400d8157027600b4147826d11d50a3e016801b0032020409d86530c2219ec2b583c30dbe1c0441a82d10db508a61e186df0dca18446f180e12ac60a4469f408181025084114427d812e0d7a12cc2891bca18d46ff40818102006c03f42298036055c040c27d00360a3c12c82cf1a6e00b4114865b0caa02041e1827d00360a94a2983d108ea074c3659567048e18dc3b987490e9a51dc17942a584fa0a92167c04b003602041e180cc845309f400d8229051f50846774229851e514c114827d04b22ce400d88e5144e012c3b4815d06e21472152c01b19dd0a3e12c808104fa006c016822904da559c23a42298286020413e801b005a012c1368ac1058e0e8c38f88b8810309f400d8f8d28a6006c13e8f8d077a00b4025963b01020f44a108fbf03a6033469b847506ee2014114846b08121122040c02d04da58ec00d827d1f1a0ef40258143010234dc59c88050556083438f828f08ea509c1ba846b10d61182040c01b04fa050c016826d2c763e341de804b007241cc04082a5055608341d495810122022c435846105d50aae00d855705da0d5c3648c63093509f6016963b059e0ba49ff826d277a03647d98b390ca607840e98cd911d6012c801865d0cb2174413e889f02c509f60a181e5005a58ec1e1801b0032012c03c803b0556057461787690a3a20d43df856b0e7a09f419c83b085d30b3c016826d2ace58ec243801b05d1121e475801b12910ba624a801b0cd22df2167c02d00360844b1d8d371b36006c02594211f7e0ba209fc01b059e04fc296868c827f006c09f43538a121122169c6870ad50b3e00d8af305a62fea108c13b0036121a09fcb8b05a637d209dcd9b003700b400d813b027e564c25a8d0082a71844a278b53077a054a09fc4f701aa0f0c09f802d2c7634dc1a9801b02760b3c10882cb0c6a51f42a3833d1289151e1a9801b005a13dc06a813b04220b2c31a947d027e58ec69b854700950d4e09d801b026a00b209dc13f003600b402584f70786035457394990d820d4c30886e515ee512407c85ff027608141d84353805a13dca4c8635299a2b9c1e1801b06a64ffc330833d28f919861a9802d09ee526431a86c1299a006c025947d0a8f5654702882e86a700b427b94990c6a533406a83c30036012c1a9820b04ee380c037889d0d3e14fe04b828886a713dc39b813f0036564c1a9807d11e113de00d86e282a7054c33044b595ee30620a9c927284504feac984b501aa0f0c00d813f005a012c27b82050166068405a81530596526410841538c6a1c9c0a944f7896a006c27b924a842308442a344f78d8200e438944b5803633da147c02d00961c7c1478d3c881703ac29e8570870b0e143c586c487bb13ec5ec8c248037564c00d42d58122))))) (q (q (q (ReplayFast.packedGroup 6 0x21ac0c887ad2b01208619a8a8105be294a409c0192cc214623fbd4930fed0b162e094f705891fde3fb8e090bca3462408c0bf1ad2375a145c92b05150b161be82c48fdb1fb49b1847f08f62e2a1b8c13906e107be38081ee8ffb524c70b8b788caf2d7432b847b175d1fe631f8d170c320b34a78846a8fef524c70485c11a460b120dbc1db03a606da3fac37d275509365dc824d1802017c23547f381b61ff23f6d3671d2511a623480db10bd1f363b284628f93042c434454b90e2125a0d4cbf72d71067e0d4819f03d50d4e3db8705145d07be740854b06a607ba3dfd4d1093907be3809474832f065c0f793448f731f5c3ef81c88f5f19e447f435d8cf2115c1ae435790be169c1ab47a9802e009480a80c08abf1e242af47a18ed6460a3c8c3b30f221c2238cc6950e311e6611d87c4872f006c5f343519aa236c41a88d708127024c43c428da84e0a32018c03128c10aa6154839717890aa61ca82a8896b2f946c8852b1b310c5618a84b4806325d401840df803628da02ac055080e007406f885f27490e26055801907111e5e00d8ce08f271ea43e142dd9702393416e8dec8f1f060c63185248f1b006c6be4381a74a0e0406f8406872f0e5c5e64735a8ce2f8a121c2430db50b5604582d4812b02540f542f985f20caa391c7230e6a15aa3b1c59d12b11d5e96c92d5088245223a9c70109851d2e41a84128db70c94b12832a8a371b042e545098a361b6a030c06100a90d361a68bfc815312cc28486e6814f51dc3a5946a8147028c05480a7161d028e65c80a31725149e286852680cb01942354253829a358c70382528ea304bc05e473f8f7e16ba39ec22506f20f8238dc0ab0cd11c5605584948e1f006c50243498fc215aa08dc11b06911b362b9891887e718d41f945bb889205bc3ad43798cfe1a0c2dd417f86f205fa2edc53d2099118e38d85db0e290f161e292d087031ad4231437f86fe0e0413d870e874324ec4559343087e45921abc3570d9a0e8239bc10b0bd517fe0ec85fe8e570f0c1de872781562c72087c01b021d1c4e0558b1d0576153a0d5c1ab034207aa16dc3c1021655d2087c33513960b6c500410b8216043a385c7a1277a2c6a227c1730b32113a321cce51b16190c6c44707a236474c21c91cc8dcf0afc21246e39b2617dc572467d8592345215fc67d057d1b6e7e38c248da30aeca698b1c898b152426246cda2c210dc9964241905e0902128c2511d211b2e0838b4e8d930f043a7886e8a4b360c5f185251b151b169b991488d871244636807e896b12d46b645d38782174a35ed2d70eca4b6a35dcb5510d91a36a49946b16f112963a784a48cc717bc2f3866286df0cac1b7832885e33ab469082f11ca11a065f88db90a3e36ba10bc3a3042d19866cb821d1b29195e5308e908c97299c3854647803634ec7c88ce48c031ad4234445d8c020b2a029c05308b90b26afd805b2bf20354164463f8bee29e2265c4fd09f61644265412196aa04821afc4cd06bd18de00d87628bff07440db45f58c0e191a0ebc60503ad150606885408be714a43fc45f18a521fda2ecc0270bb10d5e23683568973165c25c45cbabe21fd210cc01b0431113622687cc8b8314a42e545758d861e322b4c0d91115158e1e1889c8a532b9c00c44c98a9213842f3842b004a17a4264451d8d4a1a8c05580190ad5114611e8450897b0f0c432400b8c0e002a24cc2b109311296a76864a892302ac03f448f8a3a35e2172c2e5119d0b4e055801905a50a4644f829088bf13ec27e8599099510f600a856286af0d5c1d04401a9da1d421e2d2d5087a45221aec35d03d5043e08781ea809f1bd4027433d804e19c2176c5730a290b4e2f982d2859f06945cf84fc827f100437486bb027d0a2614484fc855f26142948a72850f04344274251859e3082099cd8b1ada0d446a640ab815601d412840ab815604ca0cac6a50bea08ec54f40ababbe02ac00d82af00360a1c0ca8132855f197467242a581ee03bc0f54195832a1974128419584a2006c05582a50922123cb5987c92c3a3e7c0ca42a58dda117cb5989ca851f08f40588223054907260e48448850f102c243872b1b8909de5828dba84a302ac11fc01b19c9065620584871ad21d3415781e310dd02e613b820b0e4e227412840ab832a082c12b806900de08fc05c828f044657ec17680ab0c6a3784a6680d50422228c3758287067a380a17cc329074a0c3205cc23f032a095c00d80b9044657ec17683c50dda1ba424786a50d460be4704877105cf232c49287d7039102e612b823f0ec22b0c05c42ab8efe1dc43d88448847f065403780690416095c14782ab047e02ac7018de1299a035414388a2847f0aac00d8257051e0bb41e28195041601a403795fb047e0b9c6b188ca85cf095c14782ed078a0654105806900de57ec11f82ab0036094c31e89248557095c14782ed2bf606540378069055619440558de104ee533444e882f0d060a1a155c257051e57ec11181950dda1ba4b0e947d29de0cf4a66423f9c1218fc11f428fa932006cac99030847f2e9c147823e832b06540994259875636b20fac4bd17c1065612c8b5503ea1d3c1e082590b8e06543288657094a258212cc19503ea006c15588c105ce12442b48e0904b115a617381f50922006c63184868577006c15d42e7803607d40ca82ab0576) (ReplayFast.packedGroup 6 0xffc28b42ff87720ed470e42f189fa0d4c27d42d197b2150a164cce90f85071610281bd025204e40e2421b843635f2149c2df0c5d0a2600180ab185a11ec615427f8e5e4e4a111c3951955086e6c4847b1b0d082e01283071de902de6c58d4d1ada02dc5f141238156195a08acd1501a702ac23c40d18036030600191308173006c1648c7680d302ac034409d994a35ea03ec0ab0576153c3d340758036000c055836680df006c144406980360aec6b88daf0a9e0b7c6a04003818201f4097807d00d202cc05a8003015624d403a811480d3000c10580ab00ea01bc08a806901f201f410581e101a218e40b1406f800603bc069400380fa01d4001850b0139000e03a806f00fa000c0af8123038a142c4574003841621dc03e812f01de01d4037806900fa082c05585d904360ea41d782230d4221ac13f807500061c4c05c863d0eea0b4213fc20b01de01f4055807500d201bc2ec83af04461a84451800305e201f41d48075292e1c4a111c22504420d1c111421b800655220e2c1b3067a067a087c7d90f8901f603a872b041601f4034810f01aa01bc15a833505860714087820b00fa01a406a806f056a0cd416180752996035433e80f904fe09ec45c41c586aa1fa2087c0ab00ea191a03ec07d01830f0c1de888a80fb082c055806900de01d4077807d022a564c06040d380ea564c105806900de02ac08a80c185861c4c1868635012e02e203ec07500fa03bc03a820b018205344358d632b260d2a060c06f00060f9c07780750416086c06080d31146025ca10830c818303bc10d807504160a4c0af87e9021e0714013849b0a7e0302087c0ef05261fa40af821b00ea01bc0348003041602ac08787770586126c04b853f0cfa1d84393945317390a4e00180750436082c0b1814705e2076403795930e4e0a4c294839b0ad21bfa149c00300ea03bc10d820b02c60bc40ec806f00d202ac393867d097a14a41cd827f05fe0ec440a86250f6a0a4a178c0ab0eee0ca41af82f128a62eda10dc07504361ddc001834c86af006c6c0434d80363fe212cc3ab04b10d2e055810f10f105be0b78406865b169c1ab83a08447088c19643478f5634da196c2210ec2272a186c0ab0da10b6e0558492859331c463f4131826215e42bb8c8285134fb46d7424d8f6216ea09ac3bf076258a2033c22300ce00ba098cdc30b0a31f2093c313070903ee3088493282e403c2354003800604c403a806f015603ec059810f126903ee0018131041621dc001943d0416000c0988bdd089e206c2cf80ab0926222c041cbff0ff9000e10580ab0006020c1e0814b032201a4037807501d6093409a8127044200bc07d810b0f520d1c4388898849b052c1e0834b0585049e00180eb0106052c10583c10322034e03780690782082c161822300ea0cb4105815b05b61d8424086a681831d8411f4083826e564c0018075041602ac0b18147021e01d4353808f05921c4a001c20b049a009c00181e101a2034c093400384162e8c1058083000601d40378c07049a082c0558137113634740b181e30aa9000e10580030107052cafe400380ea01bc034824d061a082c05580030436030409b832709f617a40b186cb0d6e0534144873729622c72001c24d296201d4037824d004e0c3410580ab01ca006c09b889b02c604d4321834d0afa1ca490e914f236e4b1c04180028aab186439c8554849b09340778562849b22241269453192201d403780ab07622c7425ec20b11461a7c25e489986860d1c31e94ee849b564c444824d0782052c1528562849b09342b1c20b191d093603a806f1112082c0558493111614a42b184bd2ace15f404d824c911702ac03a8b1c9113076410595fc90f3126c29f871290ef0fb40b1430dadbe3ff409b832b065258142f480ab00ea082ca658163028e0c34160839d0cfa2c72093c12702c51a5e97b91b70316453a201c4031f3e1d54a2a46078c0e1a5a0bfc09702fd212e35685652d36212a027c0fd009d163e0c5858e8a7f01d4afc947d0592158c2f7853e8fcb006c465449b82f2126a2aad4f11a2e1f92213c555084d21d600d8a0a891302f40d6848890af0aec55d8f8c8b030aec7c683c308910eae1d585811b85150e00d8856858f52742a182c690e31f7c9d54193832624b242dc45104a9092e11e80b10dc2092c434481385225272125c24b10b508461e0821088bb42ac409441b8a52117214ec0270835075e21f81d6829f14a40a7400d853a003216bc20f05ad0d4e33b83528a0b0894282462f803202ac50042e785ce44c21bbc62f06ed03ee1df80fa8c630efc31842a780560a9a428c22510a10a8e32e82a28a07140cb094865924a44c20e5c1cb0ddd0b8e171895a90bf02ac7ff485b844e21d2116c61904591f9631f8cf90fc90dfe184837e82d714540b548539222118a402c2cb0e8a076ca3946dd84121762330c0a5166d087610e8660812b025436e885e876f164c1db47af9256201204ac7af012a217a10ec853043a11f459f4853967a11fc6df484f848a318a425cb67061920de186856904a920ce97d876525ed07be27281ee8d8f029433a4465a74a119436384069063016c0fd424da7122de41264827836e11aa057c437015d142e28589d28e07005c80940e9814a03a2029c03500a508068ba923f04024a022afc17b0abd18ee31d87028f5b)) (q (ReplayFast.packedGroup 6 0x132c2e6836f17ba060c35e41518eee054208ac6110c321ddc08a81518036362a08ac6190c3a184430d86a506521ddc00d815117b20d7c08a83b30f220b046b2815710fe33820abc5af05c904563bb811482a3184430c801b0c3a1b84352846d06520cac1c380ab0d122cdc6d98d9102a2055c1808d610efa0564a2983d104b236b40f694ea82b3006c59b85431ae24cec1778cea82af184430c801b1b561d042638e1b0c3a0cac1c382fb0eee17a42f2875b1aa211243bc83731ac2055c1a88d71038e07f44d441578c32006c30d816882a3184430c801b0c3a186c37083290eee02ac0a8815702b205a6a29942107ba14b46d641598eee0d4435e41579b222cdc70d832b0eee044c434879105820e746b28351017a1b1c63c4151803604566b193ef0916281207dc835069103c6015803d04de3412075c48b2785039615d95ef1f19034e30e80d3145a1d12069c03d0c3a0b1433d80d30d821aaa069c61d058a19ec60385cb02ea082cad288c6818f187429494bb0086039406982f70cf6023c3c383a501d6031c05d40eb848e09241bf856a81cb010c30e80e5197a1ab405580ba81cb1b04a7840d3808618744e49665145a1fd2065c82f02ad02e62018c3880fb1c542494075878611243ed823b04923792029c6f501fa24fa025c0030d8500ae00186c300e2045432d939300fa00ac025800304a1012e02580030d86564c1368c6300361cd2015c05300061b0c13680ab00fa00ac249956701e6564c13780751a6e11e203ac3ef015601f401580ef022a306407d840910dd014e1f782bb00061b0c038806b04da045432a865b005602ac03e849300a6089407b80f301721cf423084090b7a01d449980cb0df2140c2af82f304521692065c96b0b5605ec9f4405387523fc405c404b8056014c00186c304da559c13781150cb6012cac980d281730894065873d01361a14a3b828b1c2e00bc3bf878b0616130203ac63f0a09014e015807d05b5012e07980ab22665a6c59c402b80061b0c08a807d04da09bc12b80ab00563f5c025807501720394075865725de4b7492a92172296183c00d82df0c5a014a075c00300fa04540158fd700960fb4ac98d69043d039600180ab01ca30b408a802b1fae012c1f680ab0a4635a475b40e580fa02ac76240b980061b0c137826d00fa0454015804b07da05a4ac980b901ca1514001873481cb000c055898b0ebe0d3c5ac80030156262c1a78e28817302e400186c3022a012c0f3865b0caa02ac11285050e92247431f40b980061b0c137807d022a00ac7eb804b07da35a4072407583ce564c32a876d00ea0f8415f837901710396055865716fa039205cc86f076901d632d959300e9012e08a804b00fa1ccc034c0030a71012e02580f101d6027c0158fd700061b0c08a865b2b26195403e826d04de054442483290172042c0468091011e05645ec84fb00d1056619480ab28760af44b58687105e212a0a8c15100061b0c038896b01d603c4b0785db09ca14f4035862b2b2608040ac8027064a14641e996be82b3000c36180f101d614f4035959301560c441a2815903222084016420192d6318c3a68d6929fa076410082e9064908061888fbb07650546469801b01cb000c24340b981e203ac04f884911c60ca2025c0030d860454137804b016603c4075809f00d601c400184a501721bec0d08849065207ac11386cc8173009c1958325020e15c2025c1150eda53f408a802b00fa02ac32b80b3013e000c361865504de1ab439980e50ae20f84094884906f22cd4205402b80061b0c08a865b00d609bc03880d70096027c07880b90eda0544012802b054e0bb423087210c01054608a804b00061b0c0a88571105239ba0a8c115017201f439980e580060abc53e40b9822a0af470f84090ee5012e00186c3022a079c05c8281057a000c3618115017200ac012807d04de387c2308409096e012c25f81508097079c32d86550b7a0e3c06b80f9040a095c05580e50fde51dc33c841f1a6e16bc196804b04360802140c02b0eda0a041c78835057e1fba140c02b105102e600186c304de01f408a86552b26196c136956700ea15c421187ef01720a041f080030d8615c4211877f2b2601ac038825701ae03e410283ed1cca000c14983b106121e2c1c283290136192c50684648527035c07c82051cca02ac072801b1262086c2218541084216ac02583a104010a0600186c30ae2108c0f389610e3a0af205cc4230156306203aca530bf602ac3558335044a34dc149406f80de01d408c80b883370e445be41158006151c03ec0030d8609b40559453294203cc1b481150e3e306400d807d03361e3c3ab419b81561c7c60c848d0006066c68883ab0849066e001878e822b006c08a94a100061b0c32d848d1fae19541dc822506d203bca29821304da01ac03883c10bee1a0c33f841b105e0ffcb07819b050200bc17583f887ff1db483383f9800602ac7fa86808783089432d877f160e1fba1dcc22511a61d346b4877303c61bf41bc856a822b000c361826d0036514c08a43b598a6345405587a687571644670407b8d86000c03d43a98c660fe21cdc591096619342e887d724b90d3632e834c86cf02ac9dc81d3293a0e5a117c035045d0d565ff8b78869715148984347802e007c03d41958dc20652071c05701c50cf64758396861b) (q (ReplayFast.packedGroup 6 0x22b4a12941d08ae15f40d584a6838f1384aec41c58c52221440188a707ea191429084828383016c03d41bd83ca01ea0d2d6df23a9068e1b491d4830f00e49bb40b181423d248ec407595de536c02b80590345018603086a52c090186055805500c21f042ce829d17d2202424a80a7072d018603080ab00321a9435181870dc21f5c03a8be9072d018639c806109b61f1a030c1870dc21a94351805501560064138823d08a202c428e87230e0201820c3c05508e620220bcc0bd033a010409781a7017e24f209ac003017902fe1f780bf2c1e1a640bc81e303aa1f8c1e183bd09d213bc28a85d1104a000c7c640bf864202fc058823d07860ef409a40bf8b6202fc32e802b0fba1f8c1de8580817f0c7c0c385b1017e000c3a840bf804e078c3f381dd0fc623cc2508515017e104c76f8bc3045a554a0c3c1e303aa1f8c27584f10a2a17443998186832f534413b419595de016c076417f800600642fe417d80860caa062c6f30189045ea2c90b5048104560e981e1022d029e1e186a30d4a02ac00c86e100ea1ee45ff94932ace020c1aa868d049205f41d280a68023065408380790d16587428285610d1205fc00d8d811b1a362c6708ff90e22053408a8ce5284202ac00c8d6d072e52742e0805f048a04cc19b801118f105fe00d8107032a587403c868b0a0a02ac00c817f28a60e5c6c083030e9a360c28f881317c5065608385cd0f820f3c055801900aa1a943dd86a30ee2534405e859d07ca164c3db86e100620654228835706761c244028396832b02ac01886e1003214748aa8b71077e06543808ff9101e0cec111410780aa155a030c69d09e9015630886e500aa4ee40e981070156175432980610bee0702030c6110dca01542e786df020e09bc055865302f200642b586af12de06f202ac10704de065c08386530cba05e437286df0c2202ac00c805502fe15bc0d2875b00c217dc00d82e6834b05e405580190c22041c329817f0ade01540cb865d0dca1ee433d81a5186619a40e383690389071e0559421287a02f41a541c5803604cc96841c18be60e5a0d2c1790156006430881070ca605fc2b787b90cf61b7c02a86e50fee3f5c9d281d307a20e5a02ac611020e05e436f80ab0032194c33c856b0e0220d40d286e502fe1abc0e4805509720d320dec7830f820c9202ac05508d25ae20d2c67907d24e4ca7386af002a13e42cb842a832f02ac00c86df020e194c10881790dca18440bf86af0ade19ec0cb81c106cd065e3ac865d0fc906463dc851082ff19dc3c041078dca184408386af02f205fc3db85cf015600641bb86330f4a1f5c00d8864820f05e437286df0c2202ac00c85ef0bee19e433d886f1c061d3c3a683f3020e01fc1c0843d2842038c385417f8c2202ac00c856f0fc20ff4332417987860ef4055839682eb09ac2b3416f84da016c01c807a82d718240f48a0282d309a406941598a92385a0abcc85093220f42ee9640826b1c4c58d4131839205ba08ac01b01562cc417794531ad9041e2f7867b058d040e08786e881f71ecc07d40ef8b6e16d477140ed84e21b0a074c10301d901960f08064819719846c840798262514c06580ef01d2187430c86110bda17a42f2827100b601e49f88497064a0cac083803b005e1fcc42b883680f3184430e80cb04e2016c09880ef022a00ec03c81610ba104560989453019603bc074861d0c3218442f483291f1a4cec08a82f9092e082ca49413181de03a424e41218db60c94183837b0bd5032e07480cb0d59045e01d8162819703bc1a3843d00fe186406580e90c3a17b42f4849d092e083ca8385d127e2322419296290bfa05fca498f9881df03a4356861d0c22012c138823d016218643bb80e9022e4fc4035807101de03dc2f685e90bce17941d281210a9604c412a875b13921a3413e850f054904c611e80b106820d740984117809601c407b8003019603a430e86190c221ddc5f5801b0d5a24e489840cb81d21ab408b85ed026a055c0658117040a0ebc0de415781e6045a065c11701e6184430c8117000603a435694d10b46166c2f481571aee3a040ac87b727e208140948b550d76071438b80cb16a105663f181e32bfe05aa0abc1170bda04d600186f90d8504c63ef844508d5045e08a80e90f7d045635680e98c3a18440558115007603a4097815081d3045408b86110c3a18643bb86a50dc202ac30d85ed0bd2179c3448157026a05a40ac801b18f203a40988b3316862cbc2c187eb0e220e6429581f3066e255c13a8ae9125e0d6c18883b11676057c0b0834316320e7c122828c82631ddc08b801b01d231e405580bd02ea16bc0988833032e1ae4a3a80a505ba18dc42783f082eb1ddc08b801b01d202ac6c6801b18f207c405e803b022e1ddc3f587110b0a0ae40ba80a505ba12d46af81e50522083c3f48179058505d63d0867481d331e4055846d091e2d046cc8dc90b0602940748691019237042458da682b3006c05e877718f236c459b8d91014a05641a8867482d302ac01d813702a1055e05586110c3a045401d942102a3499436141158c36186408a84fb0c2218743bb86a50dc217a42f2832b06521b2c35b815102ae05a418082f108921d6419f845f04e242e41d841698656069419484fd09f60ecc16083a306e62164167863082af006c19486cb09fa1ddc2f494532816) (ReplayFast.packedGroup 6 0xb6c5ec414782be007400a8203025a058c0a38003003200bc0418149011e527481d41498106057c2ca82d90406007409681630006006400a814b29a21d0c7d3849704721b049de83170dd100560af808304060074096816302960764001801500e600e415081491f4e125c9de949d1c0a16fa0a4c07328a6000c58d408382be50f4001881f0b2a0bb40418f8c803b000c00c8013003a05240cf893482bf080c2e8412d80060064096815f04550bdea05954885e7000c00c845b00ba08aa178c21519dd0bb6097887e85571a9435182aa834b050c0f840b9834a02e2074c1a501d1078e0d281e285d706949a6417f834a05fa03ac1a500e90ba60d288d0812706940494131834a04c20c8c1a50321045e0d28116849b069412642e7834a1222170c1a50ce502560d28094843f069410f41ef834a07ba0cfc1a5033d0b7e0d287c885bb06943a942db834a1d2a100c1a5040102a60d280a8859f069439e42c9834a0baa085c1a5021506ae0d281aa858b06943734287834a0a1a0e4c1a503910aae0d282aa8587069417342c1834a25a215fc1a511010af60d289668573069421642b3834a1012000c1a500010abe0d2886e8553069443642a7834a21a2152c1a5153d0a760d2886085270694380428d834a20d2145c1a510d50a260d287e8850b06943f04281834a1e0a086c1a5021909fe0d285ac84fb069429e4277834a11220f5c1a503d509a60d2819d09ee069c0004267803634ec59882e11b11097e09785a8813b0e2c04e425d9a221e3212dc71b0cad094e0d289510ab508e633d80790d5d08ae0d282031285083e10785f8844f52d402a93fe800f15fc00340fb834a194c02a80ab0032171c07d422580221ab20efc03f04ed075e12b87611c46075c0ef825d24c1077e96b81d784be098c13391e504be099c12b8e2324a5055e159943e824f020405e411f824e0ec203bc077238e0da48dd40778c8246ec11c91c92c0a55242f3861f038a01dc8de8765023e13848e1800b0a023a541828e8c823f07148dd827d047247248e287cb0f3a09a42208435223246fc456941d188a527c40c84a703bd01de03b8641047247240ab86d7023d055e0d291bb014246fcb0285e513c2552411c91c9087210d488c80b92389047e0d291bb00ee581430f81c52a9209f42f289e10eca19043fd877704ae08e48e48227231618340ab9119017247143e5844a80ef08e48e491c10daa46ec01f827d00ee01743fd822504fe095c9c983e702b613fc30f84cd038a1d942eb86d90a6901de8e0823923921b548dd803f044e462c306827d237a18a408f86490c8a095c12d87652326071402d861f0a7601dc12983eb238a3854273843b0b8a470c2808ee4823f18a41ea823923921b54113918b0c1a46ec47c88fd12120a148cb82990502075c115811f087644648df91c51822005c60681c4850b46ec01f82272316098c113918b04fa08e48e4869b1f8a4462140c2992ccd09f600d80ab047247240158d09238d09e615d8cef29a607fa11cd6d52375032e35882388147028c0658c7881db03b424e41a587860ef40ff411f8c0a069207ec189006603f437a83651f26047a037c0ab00dd09de02e807a844f5b7c8dd420b87d20caa07dc2270cb203ec105427580362e8467241c1807e0702134ce9705923a5212cc2690d86000c33342558c1602fc7a54017899213841f58015002e1b8a120c60d117622c44228917048208ca128c08f27f1090634a8bbe838f552407984a2820b585c12b882c817303cc03a84e1187202e40f181c7093903a608280e92cc108b630586f309ae12bc45d88b1108a245c38c891e818b1384a8540bf9082244442180370de609e4062402d817e00b2114c0550ecd089e02a83888403074410041fb809607ea112c03f2a4101963ef806484471d5418640db81b6369204cc099084d02060558080843f04bc1b8421b8f561fe2108c0551021082e01387988403078429341f5855207d20ffc39701562cb20f9c78515fd07c637680550dd507b604f81fe81db1afc03e4081810207c4a5040818d5a56440f6802b0eee5a6c0f88225010203b439d804a81031874b6a802b000619ec14282f728d63bd4aca933b019a0202076d69b0c3a1594b1786ad005607b400186c301da01c403592fd074a048412a40818fa602020f8c0792d3507b630c969a83cb1594a0b86b1071d077630d8e4483ab314c3c641c5816247520bac61702e9068e356849d29a200c2058c1a30162447c0e280f303aa3efc7d941d59f8202c488f81c503ba03cc24e849703c6475c9e285e72a165be48f1803f192207940f3850123ba13848ef821503aa3a4c5c082f51c99079e75b8e8d0d1e3aea0f2cc3909c2341a0f1c0f3003200fc02e827f2a42116c0a6820f0f5907168ed80b1223e5be48f181c523b210c48f086d503ba3a4a0e2d1e10162447cb7c91e3007e4f14aa485e70bda5094a0e80910daa07747e08e930876477c2cc88ef0b2211747628995051215cc91b41a58daa111c2188f47038a241a058c0b123b647840ee96d523c610fc5bd40b1834a464401a91e10c125b548f182b103c6321441d8843107e20f444188171212200c05891d723c647840d291910c12570a0f1c257009606948c891e104ae096c418919483bb4754b6a81a30431075600c8fc1086a10ec8ec91db0122)))) (q (q (ReplayFast.packedGroup 6 0x215403290811c2e4094b41836302aa02a445a88d5012a423c0ba85cd0b7216d42db84fb0b3e1674164800d1e623c14666868f09161234100400d9c2e40945a493cd054e40dc006814882eb00742da8e8b09f616742c88ef10f3e052618d9060814716e42c885951d16028c7818cc10d1e029478080ab1735028e2ca8591091a028a027c0652102051c0588051003a16dc027908f0f3a110471388d712162f4481281491c2e07cc0accee109663ba20a4c5b3010b065c76e404f80ca420405885b50b6615240ac9025053e36ec032908102b2409404280b10cde0a7c2a48b4902aa02a40a3801d0c16173414982b91d023e8c019809908a6122c83d8131212a05240ba9037009e40120a4cd63061e512c824887f103a060a04cc099058a14340f540a980ca42040a380b1003a3f543c68441211e07bc84581590a9240949ee883b109a5a0c1b18149206e1c241d996bf1ac6114c0544149803a3f54058814700ca42043c681ef2116110484793dd108224442a482b10b7216d42d982950d1e052479d8f211e1a502c2468cd3040302945d941498a9205220f7c035048239ea032c0650161065e2da85b70b663b942598eea831f16e40cb4147803a133409381471e861a648474147899a02c400e8147031e38fc08481ef2102152473f84c516921c1415241ef8b7219b421c8419110624140cb8fd50636055c830419788325a2c44b418f899a1374aa48fa2828f103c0a3418d8b7216dc57a415f88724202093c4d9003903f604385b90b6a10dc72382388163014484d801d024e03f485b8131220a185405841318b6e16cc3b288df1939049e028801d09ba13647de8e3f21f503f6028909b0142433c00e80b10c2a188c8828fef001220ec44188b1082e39ec21b90ef2a92138487d40b180a2581484d40958882389a03ccfdd1fce005c7f1406fa04a02248404051812a0144b6a806f003a02c423880790b6a16cc7b58fa3211e10dc26c8417112e225442288d70b1616240c7879520c20c6c7ea860f01fa002484a40fd8dca577435490250cc60a5c12b822e8163007403796d5012a11c403c8051031a049c07e82bd20f63dac7d18131099a134484582930c9e08043aa82110a0a42540589024826316e42db85b30262409404488951122230c442852f193a0fd43ae90950c4e4422098c0810cf600c435785a30261049e03c80fd012a0144b6a806f003a16e42da8fa303de3dac845808709a239ec45a8893083a19ac0af40fd8dc2403a04ac18d2daa4202028d6d5031a420400e806f031a5b5426e80511ed6021c23885b90b6a02544208895082e022420e8437204a19ac07e908e812b11c47b58051010e16e42da8911012a225c0cb409591ae08e48478845012a19ec07ec0fd20c211dc7ea861d02bd03f6b52861d11510256422885511ae08e48479025012a4fc4055801b001224a47ea82b70cce401204ad02511ae08e484785b5100e12bc845803320c202540c480fd05363f5463c903728a2187409383630d5a1abc1a983b302920abc5898759090908e62da85b3086e3982028c4710b6e16cc26e80511ee63e0c30886e52c8a5a6c38f8f610eba02247b2889502ba230c299405189ba420404390950dca16e42da80512c8a1e54335871f083a1d744298894832f10742f096b0831b0634b6a8470831b19e403c815f8576006c2dc85b70b661aac35786cf0c5e05243c281c91b3e122c6db41498b7216d42d98da1091636ea0a3c4d1211504a6130822e820f23642c640e5908a236a04ad0252102418404a891480df041c2d981290d5a01bc199801b01e620ac6c3406f8252039408386ad2df2000c00d82bb024e051ca6983311f46564403741478b4216d42db85b31b6e39ac6dd41318b6a16cca688b051e3d04a608380e50d5a04a4b119493017a04b6a238f8c8253006c05e81278b6a16cc0cb4107820e02ac07285b30036049c03e9493017a50f44ec41278036041c24596230dca02ac00e85b90b6a16dc05e8da11b3e2c14a058dc51b5236743888da681cb006c04085b301ca04a46df8b3d05ea049c35694471ae904a680f812681cb0aec00d85b90b6635fc6c3848b03e1007600e910f2daa4282058cc9d2746022204ac88f0111007600e8ff32dbe428200ed0a1003a3e2c1d683692216025486980a121760f5c0044095803a3e2c032c4390f19007603290d3003a43fc010c4350f1900768508039075a03cc00e9549038e02c401090752c0a1794a5c910b0d1202e425889e1087a42ec041c2570dae05aa032c3ad008f03cc0c34021806e133430685b50b6608cc41d88431162236472590f309c243fc3d1818d0b19007614c8fc52065004e37280130fae1ec43c38ac3014e0ab43b7801c80272b0c35186a50156006435f82770efe174c0e480a700260a34126962112c60b5411a80ba802700642e981c904ee1f1ca4d8021002607442ff8065025e0252009c277004200640e482dd270a539c0098457033e0b42009c2770efe174c0e480830026011c09888268107020c9b581290fe5020e0db83270c7611aa010d41d00860194173401d9df21a9437280ab0f6e1ec4561801d107259940bc832702da092c010401d837e04bc5a840158406133c0a3815f003a005403d8203025a000ca2982ed010616542cf829d05ee53447d384970022150c15d821901ca) (ReplayFast.packedGroup 6 0x30ac027c15d20910126014801d006616e42d9908f0092013c74f8453210210dc748404f8052423c00e8045006616e42da8209037205cc74e84531d1e10dc84040498052423c00e8045006600342dc85b50092534410481b903b605cc74e848b1d1e086c220909a809300a483d804518ba00cc00685b90b6a16cc75e8e9f14fa14dc0b982eb03722e2c1038e5705de012430c86130c42426c84a8fd507ae3212024c22306d9007602280330b6611c4024804f003a10cc0c585cf1961013e00680e7006610cc0df83af0f1a10dc22083cd03ba0f6a022c00d009e00cc032800d296e16e42da85b3064201147ea909b056236146c38d7f0b26122c405406580660034a5b80450066423c84d805388821e32022c0450b7216cc00d8d871afe114c22c84670916068a022c00d008a0146a5b907a808b0034022804fa96e11c2022c00d008a013c3098065111a2114029909b00a21b94840867906d617243d887bd004e0a1436982cd0352115414640658b7216dc0c683f7200a0134136803b00f5014e006804520920c847ea860d003604a2027c045212a32744468845009d01460068887112616e42da8087082e107421b866b12de423a027c00d212a00241908fd4808f127424b94d108aa07246564045a96e003201ac6f702020662019cf6b00533ff4006401d81ce00360199549001a01140288f87006600a400e84cd006a3dec2708f7f00ca3dcc0508f6f02620da47c14035801a011401a8f55003a01447c385b5008e3d64116878c808f5b7c0194035801a01440228f870066007401a8f7b0de6011c26684ef1cf63dfc458879d122e181c6028f82808f1a640194045806601147348033008a0f9c00e8033009e138402381310eca014c027803300524f142f294b90b6a16cc9f789e10eee078c2598f3c80a700a4028801d0b6a16cc85890b701e61e7403290a508ba118c0c081071235011e01480332972014400e910521ee019402390ca809f013c27c8029006652e4028801d00a643ac0989605215a179405c89e080a7013c01480332972007473d88b3117e5b7c079960500ea180c0ad80531f723fb407f810480a716dc2d987650a65013e01481c7006500d60278033806a00cc0068051003a3dac84d908f00a601940c3908080cb10d420a40538066229400e4035805200340798f6a806700a401980f3006a02f4019403d8122023c0374035803a014484d8033036a41843cf81b11f46137400d80350b3e53446d940358b6a16cc6dd859b1b8500ce0068f6a805311c400683df00521334a854029805200341ef805107b60074238804500660eec73d88b51162224c48b950b09de012464f84a904a206d420880891c660f32019c029001a0f7c0628470805311c4219812700a20f6c00e800d07be0114014804907ce16d49e285e50bce1854311846f081a00cc21a822d079a0eeca0e84b3026227841c940338f3a389c46c891b0f9900a6219812700a20f6c00e879d0c16552427483bb005239ea006c00d003a01441ed8035077600f42198471006601242748065081a188c56a403389be03f41e6879d088216cc2c788d712162f44208809b0d0a236448d818b0066182c9ad80530bc210a40ab96a70951019626c8084807b003400e805107b611c401a83bb002e13841e6818f2c7e103201ac471006a10cc01e84ef00920954b6f840c807b11c42688e7b11762114b1f93dd081900d622084d4801b00d40068065028e02c400e96df007a013c03c8f8f1f6a021604a968b11b501e600e80b1028e019400696df006a00f40278079010a0284858813106d243da042c1470162014400e85b70b661e74220809511b6235c422890b1e962f447e68e1702b207cc04240799fba431c7d4809501ca3d2a027c4e90d3100f6b6f849f0b6e16cc2b08e3f002e138403c8fa928fe3d2c8658843118a5a8a01ac00d00ca051c058801d006a430c73d88bb116a211446a8095218e38fcb6f8fa91e963f7201ac00d028e02c400e85b70b66028401a9549007a01f4210809f1dca110405190b1003a13e4602804e814716dc2d985990b2e052204fc07d0aea55241828c39140e06441f188f4807b0e6c02881f3016216e42db803d1da63c2c34a8d9e809f04c487b403d8b6e122c0f340358b7216d42db85b3006a03bc7958f0509163cb43498db4806b385c05085b90b6a3a8401a803d1872310201ec5b501423a8404f848d007a38fc2898c3903b2313461b8afb067202945e3403d8b6a341c6144035806a40b401e8bd111f6025201ad6df0de639ec28981d10ba238fc0278f8f006a08c47cd404f9cf622ec4228f4b1fb204c41b48fec807b439c71f8fb102ba413a006c065028e0074058860b0b6a16dc2d990810152013c84583d90de639ec45d88b3100e2154442800d00fa114c83d818d200a00f470b8ac91e564094ad3866f1c4a178c15a86270c52093c1359094807b0194840800d003a02c4027908b00fa114c22b81471cf622d446a8095211e02a42db85b30aa210840518597007a3c62051d08b1cf622d446a8095211e16dc2d980a30b3200f477281499e6e333c34780a51e6602ac5d5403d9c7208840f5803d0ae5028e2d98edd1e521a546d6400d803a02c40a3804f211639ec45a88d5012a423c028800d03e6028a006c1470b6a3aa40588147003a013c8458e7b1176)) (q (ReplayFast.packedGroup 6 0x6c055804102f200e417284fd00b602ac0bc84fd0cba2812020c05507420104499865d04da011417284fd00b9011605580190076011403682e902c200bc0fb804b04f9011600d80ab1f7e07dc02b852518c6011202ec01b0cba281402dc0ab0ba2085413681d3277a150a01cc26d008202ac01c8fc5008223ac055885f072d010632e80ab008209b44758057042a0e5a02bc01b015644c4a10839680a3004c05e404f80ae06aa025c45701c5011600d945303060112023cd8718f2010e6ae951b1b19010602a86530c2624cc0a1828d28ed00f604982d28027004c39c872d29a21c3a016c27100b6216a000c0010399004e021803d005a0064a2380470b36168c00981b300363e3415d854308e6010435286a30f6e335409781c90ba61acc0c188ec802700b402194471f1a011c2d1803d29a20ebc0288041009e004c0f84041821e257c0204047808e012c028c3af0655012e70983af008e0144021804b005a06140df83272cca0a9a028c047008600f40168019288e384c30e8f8d05760a3c35182e1188a046a025cef9074e56140df4047808e00b4021812c808f010c01e802d00325344023804b009e07c4374806100a20c6c009c01300f901463748271051e016c42d813b0485013e01e84730285012e02a8792808f1e1c13240458eae1e32021c043007a00b400c83af1c26011411b80d3049208ec3e34045807a010c1d7818502da00b400c832b0ef60b2c1238fbf09ed010e0168043075e011401e4043857600b401e83af0032010c19583250ef604e40cf828105964eac03182450241010e023802d007a089c1d785a32c7e010c11b81d5108e5a6c9d5404380865994063856d06fa043c9d540478b362484a4982d8808b5344a34807d014e11343e2404181f6040a01ec03d075e097c361403d808200f409786c2807b00f41d7802d064e0caca5d8e13299215b40d68ef905be0ebc19594bb1c2600b40f082e6807b0ebc0168019007a076c0e981e10082011417381ba808b022c1d781b109ee04f402f840080830ebc020403d875e00f4020c04102f900f60168019007a1b0c0a5822a807b20e4016c03d01e600b201ec03d0b465344034403d840a000c361806b075e0dd2016c00329a200b42d18538805b081401680f9075e4da2016c02d01aa02d4055803d008a011c338804b2c320c1ca56404ba88e02ac13c402d840a012c0358045016602d4055803d008e09fc37c802d000653441d78a650b461422023d4d10bf617b411080270a52509435581b5160a066c4fd89ed13fa1d1c4f94045807a02ac02580470bf617b411085290d56066c4f3403d840a02aca68803d008a012c5428047809e06840da806b01ae02cc05a82050ae209fc08684652776011a027c06b01ae02cc05a8205004e00b437c827f14ca11942cd8047a83a059c2f789e0808b5344091403d81f2035c091403582d22b0a00ec055003900a63518228803b255400e86c328421c9400e86e50dc202ac58d93ab11d6037408b401d815602f437286e1003a010c05d877510722bbc204801505aa01f200ec0ab2cca1b8401c87250fea0a8a006c613051a15aa000c047003a003400095e720f50006000801d001a00a4238803901e63414027825702b6006c01a8897101a211401e8fd5063a03c4830909520920f1c3b58360807b095caf5403588e200740798019009e00e401e857d2b020054179807c8003007400680012bce3e8a000c01d0002069c01a813500c900d600e81a7001a00d400e81a717dd0006028801d00ba000c00c804500ce0674000863880cf0174001801d29f2011600e800d01160244046828b0632587c0338c11007a422c022903680cf000c2dc85b50b6e16cc2ac8f0517523cac40f82151e5a0bd4739405d803a017403280b302f1019600e808f0122010400681f900ca13cc18c8321063e422c8409025206e3f54088906080bb003402e8035a96e003400e804100ca422c18c9037006a4122032c4eb134d00d62388051003a010408086f7006a22ec43182fd065e03a4033900480bb014400e81af004e09a2028c04700a20032027c05d15dd01262ae87d901b6152a023c049005200742389095008e3272024c02908e200740b7801d005240140c68047910e224c01e8fb2808b217401a4033886e1e3200ec01d008a00cc2dc85b50b6e16cc0238eb31d6a3a6c2468e8d170e0294656859502e608240dc4047808a00a47d1801d006600342dc85b50b6e16cc024804f211e062c6548cb1195e26cc653848d091610dc22090812136107c30c836b0f0a011a027c049008a00a47d1801d006616e402785cd00ca01e40378e8b1f46329c08c887f184101e60018f631d3232a408c8c2280df16e42da801900f202946548caf00de32aa03cc0190b7216d45c48b85170601be2698079057e422a032c5b90b6a16446578e9d1d1e12340528b88809f012402280291f4616d42db85b31d7a019426684b32116392c45988bf009e14c2032c5b3001a00a40228fa3006632c40c4873f20c1012602280291f46007401985b90b6a16cc024806500de3af474f8a7d1d2216647558079801a134c84586fd0a92057c84d86192c421ad40568d6880df16d42ca8015009e30a2032c5b90b6a01942e685950b3e3a74754845908b6134c143908a80cb16e42da85b31d7a3a7c0b9845b0582) (q (ReplayFast.packedGroup 6 0x153c124824729a6008c01d802d2b26000c055801b04b200ac0388d890e6a005c975811901ee03cc0028c790bb2214412e4013804200743e087bb0eee004c0128031017a19d48a38b8f1d963a546c58cb308fe0e548a58b691cb500963dd801d0eee000c012859d0a8d009600187bb003a1ddc3cb40218f821eec00e8027005202ac00980bd0062006c33a8d8a803b1edc14286110f82007402a80250042127403e80812882524c0ff40258f821edc1428611003a0094968802700aa008412d81e50fd9009630887c10f760102010c7bb0eee1674a7387c128961eec1db881d004201542b284c311da2dca010c7bb0f82009c055856501961674a7382a90e9a0edc16e88ed06ad0076332800d0cbd002e0058651001a02ac00e874f0ee60b3ca4e829100fd0076005800d0d8202ac03f8317037a0454165400ba96600d400e94b30d82002c2f786c90cf60b1c2f385f70be6074c1e880ab003201140ed867711d61ddc08f838305220374376957701560c8c381824a803b00740558019045252ca00ec01d0d8252cc2f7867b0d9205dc163401da9661b0400585ef0bce17dc2f980d901ba074c0ed867b2926007405580190dda13dc02b400b815600641144005800a3ff40104005adaa005c3868025000a00bcb6f80a11672002c3c640058e1a0012017c70d004a5b5400b954909c25b7cb028b390c061e340178037046620ec421883f017e220c40b8909229a4bcc7a492e2805f487c90a84392245002eb02954909c2180c1b496df2daa00bc90c9213243a002c90f402f806e08cc028883d017e200c96f939d25e10016b6a80252dbe2ce4aa48369004213e43bb800529820302002c3692dbe00fc0a896050bda552426683692dbe00fcb6a815b103600bc2be948902c601f407681d3041a00cc002846b04ae077a019c0ed2c0a179caa4803f085612ec3e881fe805f5b54b6f8b3906d2005c21e825718f2233401c8696800b2ce400b802f000a4be48a880af25cd001600b8037172a210c420883d1046244440180050d2e1d94b5884630dae17d2017d21b224600cc90a4025807e5b54a5c96df278a542c07985ed009600942568271009a0ca4079819509f200f40898519005e022c024805329bd01261948113005e022c01e80492d7e014e16080bc8093012467a83d2809b03cc3ea804a80430084025d6df06550086b6a930100964becb6f803f00424ba41b495492c0a1e342f385ed08ea5094a0e80f3032a024422e80250a32115c0bd857d0406042cab2404b802e5b7c910836925fe1824b6a93012a92133427092f501fe0144025915301e601d40ad961680975b7c91092ff0c1200dc1588c851076210c41f88011106205c484804d1e92012a028c2570382075a026d2ff0a0218a41fd804d010607ea025d2e901424b8200bc0532356005c07381c4802f01448dc8053009646c48d583692a92005c8db84e100b2445a029c05b222e46d402880532371016e8d591b500b646bcb7c80212371016e02d80f52839016e02591b1297246dc8da95e72df207148dc879d00b2154c3bb87650f863b3a025d1ab0096016ca5c9116809746ac025861b00b9012e8db805b222e46ac23691b90f1a10ec8da8c110096071202ec05b222e4f148d5405b80a246e421f878c80b346cc3868641237201648d6870d0c821ddc0058c3480b358142f2954913c202e427c4051adaa46aa00bd1b72c0a187c0e2878d087210fc22091af235646c48da8017014246cc00591ac80971ddc320876523621b5434486ef1d9500b611f802d0095013e1c684aa809709d40558b26808b0aac09f402d84ae42e200fc01f287a037a00fc0ab0032012c00f85f70451007e02580ab0032007c2f78228803f011402580ab0032072c3ba874f0e9a1f5c027801d0d861ddc1668051003e00b42f8835503b6074c02bc1b9002201f200fc04b008a1ddc027801d0d86258c18e8235003e1b7429c401f8026007c77d82252d0d014602286f0809f01143bb80450d86012c0558019064209c415186c104920a343bd85f08097054c022c00d09210106b6f820a807b073c283403b8102534a01cc765006e240447488410bbe2444b584025a1560164027400f81560142006c78d0cba050c025800d052600e400d8055001e00ec27184e1004a00f489885250a9203ac2e68155013100f60068039003619740a18293001e00ec271805501560094898852528a6502c13680bd18c603346884025803600ec32c865d01560064a10826d00e600f446584cb004a083a01ec01912061cc41cb403b8cba3384502887f0699003e32c865d00aa194c055801909ca3a04084864f1cfe33843c4854d029a058401e817e801b006c32c865d00aa0034007804500b609b41f4803b0f5e23ac02b9453008100ee01d801b015634440678769025604dc28d913128a621d202dc00f06d213ea022c659278a011427d400d80360034007c65d0ca63384502834d05ae30e2006c653009602ac00c865d02860034146803909da006c137865900aa095c26684f100b6514c2e6859d281609b400794770081003e05580bd181e3444383815d06b2047407f933f00ba0a0c189800e80bb31e40fa809d10fe532c217405b8cba006c02d94212261016e025807d01560e5c1369566809719740d24045815605e201cc36900710106055833c8073) (ReplayFast.packedGroup 5 0x4001959300030014000802c800b33bc003802c8003003400381ff029e1b0400d8001003a1ba4239800f02661e34a7380130011000600381ff0d82003400286e91b7a37c43c6801b1ada3634b0e87f1001608240008387071a357400b80232b1d000600d800d000e07fc0a78d4d002a2f8c0a0873504122cc46de8d7f019235b40fe86c10dd20bfc1e4887b10fa219c0008165056600443a2823d016e05142ad8d8280230034367801b04ae0e8c17192c72586005c907816b00ed002e5988d6d03fa36343f88689062a31e4018858729ea070c6ae8d8529ae16440084005800e006c0028d6d16620c546c38c791b1a1fc40c9878c800b00143cd81710746001c0ff801b1ada2cc46c38d8d0fe21e3423e857b001658741718017065600842f8400b801a0862002c00b000a001c0ff801b00321e34012807d2ace091c0708d6d1b0e36346ae868d071a2ffc25588a1003d0096005800d000e07fc0a7801b0ffe35b40998d871b1a013c6ae400b800e07fc00d846d0049001600381ff0036002c0028025aac64152002c00d000e07fc3ff814f00360012005c00d000e07fc0a7801b08da002c002c1330009002e00580078036001c006802508e6514ca1e8a9112aa11b436789e913ca011c5984025a87a006c5488c79000e514c0d2846d0d9e006c5f489e913ca2cc40218d86800f001c00d94531b0d001e00385c326ca006c1e8943d03a60aec1338c7927562fa454882730049001ea298be9287a508400d8267043a361c6c68c79292609cc1e583d110e6001c6ae40259b1a21cc6ae4005800a31e2004c7570012020401294932b2607fa012c009078a530403e40098eae1b141e2802500120f14178849c80131d5c1e286c50cf2114c22a80190d9e1b94245822922924b3496b802724221f3c13181e90011009e30e801b05850096b4b807d1a0e3efa011c0bd107200545774021818607b40db400b801607fa00ec00d00c21ba200bc397002e037444f9576802f009c01682bb27560b2c1239577024a025c1444003800607fa003c39d042d00166c68d87000e35b2001c0050036005c15d854f047a00b4011803b0006564400e8be31b1602dc1c387630a560d5a00ec00501a1005eac980050036007415d802d0046517c2a78247047a534c06a803b000602ac294802b00e236246b68d8d016e03449758387071a0c5410980f31aba176413d8016803b006c00e40058036001400ec00317c50016002802b0de1001601682bb0a9e091ca6980d5004614a4002801d040a087c3a68252803b00b429480d5000a000c0fc8017042601a200bc27d0ae100161ab802d0576)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35631 : (runProg 6 (evenMask 217) (s35631,get4 s35631 0) p35631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h36 h44 h68 h86 h88 h90 h92 h100 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35631 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,Z6250,(R u1 Z3 1)⟩,⟨(R u15 Z768 15),(R Z4302 u86 86),Z7218,(R u15 Z768 15)⟩,⟨(R Z1812 u100 100),Z4962,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2540 113),(R Z5478 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R (R u68 Z193 68) u100 100),Z3620,(R Z6539 u34 34),(R (R u68 Z193 68) u100 100)⟩,⟨Z1069,(R (R Z4578 u36 36) u100 100),Z7470,Z1069⟩,⟨Z2050,(R Z5086 u86 86),Z2050,Z2050⟩,⟨(R u113 Z2743 113),Z5749,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3799,Z6700,(R u1 Z426 1)⟩,⟨(R u90 Z1262 90),Z4749,(R Z7687 u92 92),(R u90 Z1262 90)⟩,⟨(R u44 Z2191 44),Z5219,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u113 Z2952 113),Z5820,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z671,Z4078,Z7034,Z671⟩,⟨Z1496,(R (R (R Z4859 u36 36) u100 100) u102 102),Z1496,Z1496⟩,⟨Z2365,(R (R (R Z5375 u36 36) u86 86) u100 100),Z2365,Z2365⟩,⟨(R u127 Z3151 127),Z6088,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3417,Z6308,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4352,(R Z7237 u92 92),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1912,(R (R (R Z5012 u36 36) u100 100) u102 102),Z1912,Z1912⟩,⟨(R u113 Z2576 113),Z5605,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z256,Z3686,(R Z6567 u34 34),Z256⟩,⟨(R u24 Z1087 24),(R Z4620 u102 102),Z7604,(R u24 Z1087 24)⟩,⟨Z2084,Z5145,Z2084,Z2084⟩,⟨Z2779,(R (R Z5765 u36 36) u100 100),Z2779,Z2779⟩⟩,⟨⟨(R Z485 u26 26),Z3861,Z6902,(R Z485 u26 26)⟩,⟨(R u90 Z1334 90),(R (R Z4774 u36 36) u100 100),Z7731,(R u90 Z1334 90)⟩,⟨(R u44 Z2248 44),(R (R Z5270 u36 36) u100 100),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u90 Z2995 90),Z5844,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z705,Z4116,Z7100,Z705⟩,⟨Z1530,Z4882,Z1530,Z1530⟩,⟨Z2390,(R Z5392 u86 86),Z2390,Z2390⟩,⟨Z3196,(R Z6130 u34 34),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,Z6440,(R u65 Z66 65)⟩,⟨Z939,Z4482,Z7275,Z939⟩,⟨Z1944,Z5031,Z1944,Z1944⟩,⟨Z2647,Z5683,Z2647,Z2647⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3727,Z6604,(R (R Z299 u86 86) u102 102)⟩,⟨Z1171,Z4685,(R (R Z7633 u34 34) u92 92),Z1171⟩,⟨Z2128,Z5165,Z2128,Z2128⟩,⟨(R u127 Z2841 127),(R (R Z5781 u36 36) u100 100),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3980,Z6945,(R u15 Z518 15)⟩,⟨Z1387,(R Z4797 u86 86),(R Z7758 u34 34),Z1387⟩,⟨Z2317,(R Z5320 u86 86),Z2317,Z2317⟩,⟨(R u63 Z3024 63),Z5869,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z723,Z4174,Z7121,Z723⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4905 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5413 u86 86),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3223,Z6166,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3560,(R Z6495 u34 34),(R u65 Z127 65)⟩,⟨(R u24 Z981 24),Z4540,(R Z7359 u34 34),(R u24 Z981 24)⟩,⟨Z2022,Z5051,Z2022,Z2022⟩,⟨Z2695,(R Z5721 u102 102),Z2695,Z2695⟩⟩,⟨⟨(R u79 Z346 79),Z3759,Z6647,(R u79 Z346 79)⟩,⟨(R u24 Z1192 24),Z4731,(R Z7659 u92 92),(R u24 Z1192 24)⟩,⟨Z2167,(R Z5196 u86 86),Z2167,Z2167⟩,⟨Z2888,(R Z5801 u102 102),Z2888,Z2888⟩⟩,⟨⟨(R u68 Z602 68),Z4028,(R Z6994 u34 34),(R u68 Z602 68)⟩,⟨(R Z1420 u26 26),Z4836,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2348,(R Z5356 u86 86),Z2348,Z2348⟩,⟨(R u44 Z3079 44),Z6043,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4271 u86 86),Z7171,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4941 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),Z5458,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),Z6207,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3325,Z6260,(R u1 Z7 1)⟩,⟨(R u79 Z788 79),(R Z4306 u86 86),Z7223,(R u79 Z788 79)⟩,⟨Z1817,Z4980,Z1817,Z1817⟩,⟨(R u49 Z2545 49),Z5494,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3647,(R Z6545 u34 34),(R u1 Z213 1)⟩,⟨(R Z1074 u86 86),(R (R Z4586 u36 36) u100 100),(R (R Z7568 u34 34) u92 92),(R Z1074 u86 86)⟩,⟨(R Z2055 u36 36),(R (R Z5092 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2753,(R (R (R Z5753 u36 36) u100 100) u102 102),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z441 65),Z3813,Z6706,(R u65 Z441 65)⟩,⟨(R u90 Z1268 90),Z4757,(R Z7695 u34 34),(R u90 Z1268 90)⟩,⟨Z2229,Z5247,Z2229,Z2229⟩,⟨(R u113 Z2958 113),Z5826,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z688,(R Z4086 u102 102),(R Z7041 u92 92),Z688⟩,⟨Z1502,(R (R Z4863 u36 36) u100 100),Z1502,Z1502⟩,⟨Z2369,(R (R (R Z5379 u36 36) u86 86) u100 100),Z2369,Z2369⟩,⟨(R u127 Z3162 127),Z6096,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3455,Z6316,(R u65 Z30 65)⟩,⟨Z864,Z4364,Z7241,Z864⟩,⟨(R Z1920 u102 102),(R (R Z5016 u36 36) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2597 49),(R (R Z5613 u36 36) u100 100),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z267,Z3691,Z6575,Z267⟩,⟨(R u24 Z1091 24),Z4636,Z7609,(R u24 Z1091 24)⟩,⟨Z2104,(R (R Z5149 u36 36) u100 100),Z2104,Z2104⟩,⟨(R Z2801 u86 86),(R (R Z5769 u36 36) u100 100),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u90 Z491 90),Z3874,Z6910,(R u90 Z491 90)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z4784 u86 86),(R Z7739 u34 34),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u44 Z2255 44),(R Z5282 u102 102),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3002,Z5849,Z3002,Z3002⟩⟩,⟨⟨Z710,Z4132,Z7106,Z710⟩,⟨(R u90 Z1538 90),Z4889,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2397,(R Z5396 u86 86),Z2397,Z2397⟩,⟨Z3200,Z6139,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R (R Z6455 u34 34) u92 92),(R u65 Z70 65)⟩,⟨Z950,Z4498,Z7291,Z950⟩,⟨Z1989,Z5035,Z1989,Z1989⟩,⟨(R Z2670 u36 36),Z5704,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u15 Z309 15),Z3735,Z6616,(R u15 Z309 15)⟩,⟨(R Z1179 u88 88),Z4693,(R Z7641 u92 92),(R Z1179 u88 88)⟩,⟨Z2134,Z5172,Z2134,Z2134⟩,⟨(R u127 Z2850 127),(R (R Z5785 u36 36) u100 100),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z543 79),Z3992,(R (R Z6972 u34 34) u92 92),(R u79 Z543 79)⟩,⟨(R Z1392 u92 92),Z4802,(R Z7768 u34 34),(R Z1392 u92 92)⟩,⟨Z2326,(R Z5326 u86 86),Z2326,Z2326⟩,⟨(R u127 Z3045 127),Z5891,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4188,Z7126,(R u15 Z732 15)⟩,⟨Z1629,Z4917,Z1629,Z1629⟩,⟨(R u44 Z2467 44),(R Z5417 u86 86),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R Z3227 u128 128),Z6172,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3578,Z6507,(R u68 Z172 68)⟩,⟨(R u68 Z999 68),Z4548,Z7412,(R u68 Z999 68)⟩,⟨Z2028,Z5055,Z2028,Z2028⟩,⟨(R Z2699 u100 100),Z5728,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R Z375 u4 4),Z3763,Z6660,(R Z375 u4 4)⟩,⟨(R u24 Z1196 24),(R Z4735 u86 86),(R Z7666 u92 92),(R u24 Z1196 24)⟩,⟨Z2171,(R Z5200 u86 86),Z2171,Z2171⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z5806 u102 102),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z622 15),Z4038,(R Z6999 u34 34),(R u15 Z622 15)⟩,⟨Z1464,Z4845,Z1464,Z1464⟩,⟨Z2352,(R Z5361 u86 86),Z2352,Z2352⟩,⟨(R u44 Z3087 44),(R Z6062 u34 34),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4275 u36 36) u86 86) u100 100),(R Z7178 u34 34),(R u79 Z755 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z4945 u86 86),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2527 113),Z5462,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R (R u127 Z3263 127) u128 128),Z6220,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,Z6270,(R u1 Z18 1)⟩,⟨(R u79 Z792 79),(R Z4312 u86 86),(R (R Z7228 u34 34) u92 92),(R u79 Z792 79)⟩,⟨Z1879,Z4991,Z1879,Z1879⟩,⟨(R u113 Z2568 113),Z5500,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3663,(R Z6556 u34 34),(R u65 Z227 65)⟩,⟨(R u24 Z1079 24),(R Z4594 u102 102),(R Z7590 u34 34),(R u24 Z1079 24)⟩,⟨Z2076,Z5098,Z2076,Z2076⟩,⟨Z2768,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z450 65),Z3823,Z6712,(R u65 Z450 65)⟩,⟨(R u90 Z1320 90),Z4764,Z7703,(R u90 Z1320 90)⟩,⟨(R Z2236 u108 108),(R Z5259 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2977,Z5833,Z2977,Z2977⟩⟩,⟨⟨Z692,Z4096,Z7052,Z692⟩,⟨Z1509,(R (R Z4867 u36 36) u100 100),Z1509,Z1509⟩,⟨Z2375,(R (R Z5383 u86 86) u102 102),Z2375,Z2375⟩,⟨(R u127 Z3166 127),Z6104,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z35,Z3462,Z6344,Z35⟩,⟨(R Z888 u26 26),(R (R Z4432 u36 36) u100 100),(R Z7248 u34 34),(R Z888 u26 26)⟩,⟨Z1927,(R (R Z5020 u36 36) u100 100),Z1927,Z1927⟩,⟨(R u113 Z2622 113),Z5639,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z273,Z3697,Z6587,Z273⟩,⟨Z1095,Z4652,Z7615,Z1095⟩,⟨Z2109,(R (R Z5153 u36 36) u100 100),Z2109,Z2109⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z5773 u36 36) u100 100),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z498,Z3880,Z6930,Z498⟩,⟨Z1344,(R (R (R Z4789 u36 36) u86 86) u100 100),(R Z7744 u34 34),Z1344⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5310,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u90 Z3006 90),Z5856,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z715,Z4146,(R Z7111 u92 92),Z715⟩,⟨(R Z1550 u86 86),Z4894,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2401,(R Z5401 u86 86),Z2401,Z2401⟩,⟨Z3208,Z6147,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3521,(R Z6480 u92 92),(R u1 Z103 1)⟩,⟨Z966,Z4512,(R Z7332 u92 92),Z966⟩,⟨Z2002,Z5039,Z2002,Z2002⟩,⟨Z2678,(R (R Z5710 u36 36) u100 100),Z2678,Z2678⟩⟩,⟨⟨(R u79 Z328 79),Z3741,Z6624,(R u79 Z328 79)⟩,⟨(R u24 Z1184 24),Z4710,(R (R Z7645 u34 34) u92 92),(R u24 Z1184 24)⟩,⟨(R u44 Z2139 44),Z5183,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2860,(R Z5789 u102 102),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z551 79),Z4006,(R Z6980 u92 92),(R u79 Z551 79)⟩,⟨Z1401,Z4807,Z7801,Z1401⟩,⟨Z2330,(R Z5345 u86 86),Z2330,Z2330⟩,⟨(R u127 Z3056 127),Z5938,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4210,(R Z7133 u34 34),(R u79 Z743 79)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),Z4924,(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,⟨(R (R Z2503 u108 108) u128 128),Z5443,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨(R u63 Z3238 63),Z6192,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3595,Z6523,(R u68 Z179 68)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z4560 u36 36) u100 100),(R Z7431 u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2033,(R Z5073 u86 86),Z2033,Z2033⟩,⟨(R u49 Z2718 49),Z5735,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u68 Z390 68),Z3769,Z6668,(R u68 Z390 68)⟩,⟨(R u24 Z1200 24),Z4740,(R Z7675 u92 92),(R u24 Z1200 24)⟩,⟨Z2181,(R Z5206 u86 86),Z2181,Z2181⟩,⟨Z2912,(R Z5810 u102 102),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z647 79),Z4050,Z7010,(R u79 Z647 79)⟩,⟨Z1478,Z4851,Z1478,Z1478⟩,⟨Z2357,(R Z5366 u86 86),Z2357,Z2357⟩,⟨(R (R Z3119 u92 92) u128 128),Z6068,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4280 u86 86) u102 102),(R Z7190 u92 92),(R u15 Z760 15)⟩,⟨Z1783,(R Z4949 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2531 113),(R (R Z5466 u36 36) u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),Z6228,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,Z6282,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4332 u36 36) u100 100),(R Z7232 u92 92),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1894,Z5008,Z1894,Z1894⟩,⟨(R u113 Z2572 113),Z5507,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3675,(R Z6562 u34 34),(R u65 Z238 65)⟩,⟨Z1083,(R Z4608 u102 102),(R Z7596 u34 34),Z1083⟩,⟨(R Z2080 u102 102),Z5137,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2775,(R (R Z5761 u36 36) u100 100),Z2775,Z2775⟩⟩,⟨⟨Z472,Z3847,Z6890,Z472⟩,⟨(R u90 Z1324 90),(R Z4768 u86 86),Z7716,(R u90 Z1324 90)⟩,⟨Z2241,Z5265,Z2241,Z2241⟩,⟨(R Z2990 u26 26),Z5839,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z696,Z4106,Z7078,Z696⟩,⟨Z1516,(R Z4874 u102 102),Z1516,Z1516⟩,⟨Z2381,(R (R Z5388 u86 86) u102 102),Z2381,Z2381⟩,⟨Z3184,Z6120,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3467,(R Z6412 u34 34),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u90 Z910 90),Z4470,(R Z7254 u34 34),(R u90 Z910 90)⟩,⟨Z1934,(R Z5025 u102 102),Z1934,Z1934⟩,⟨(R u113 Z2633 113),(R (R Z5653 u36 36) u100 100),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3704,Z6596,(R Z295 u102 102)⟩,⟨(R u24 Z1135 24),Z4676,Z7622,(R u24 Z1135 24)⟩,⟨Z2115,(R Z5158 u102 102),Z2115,Z2115⟩,⟨(R u63 Z2826 63),(R (R Z5777 u36 36) u100 100),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u90 Z502 90),Z3884,Z6939,(R u90 Z502 90)⟩,⟨Z1366,(R Z4793 u86 86),(R Z7751 u34 34),Z1366⟩,⟨Z2295,(R Z5316 u86 86),Z2295,Z2295⟩,⟨(R u90 Z3010 90),Z5860,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z719,Z4158,(R Z7116 u92 92),Z719⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4900,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5405 u86 86),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3212,Z6159,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3546,(R Z6490 u92 92),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z971 24),Z4522,(R Z7341 u92 92),(R u24 Z971 24)⟩,⟨Z2009,Z5045,Z2009,Z2009⟩,⟨Z2686,(R (R Z5714 u36 36) u100 100),Z2686,Z2686⟩⟩,⟨⟨(R u79 Z340 79),Z3747,Z6639,(R u79 Z340 79)⟩,⟨(R u24 Z1188 24),Z4720,(R (R Z7650 u34 34) u92 92),(R u24 Z1188 24)⟩,⟨(R u44 Z2148 44),Z5187,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u24 Z2875 24),(R Z5795 u102 102),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z562,(R Z4016 u102 102),Z6989,Z562⟩,⟨Z1411,Z4811,Z7852,Z1411⟩,⟨Z2343,(R Z5351 u86 86),Z2343,Z2343⟩,⟨(R u127 Z3063 127),Z6035,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4255 u86 86),Z7151,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4935,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2510 49),(R (R Z5454 u36 36) u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),Z6199,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),Z3615,(R Z6534 u34 34),(R (R u68 Z189 68) u100 100)⟩,⟨Z1048,(R (R Z4570 u36 36) u100 100),Z7441,Z1048⟩,⟨Z2040,(R (R (R Z5078 u36 36) u86 86) u100 100),Z2040,Z2040⟩,⟨(R u113 Z2732 113),Z5743,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3793,Z6692,(R Z403 u88 88)⟩,⟨(R u24 Z1205 24),Z4745,(R Z7683 u92 92),(R u24 Z1205 24)⟩,⟨(R Z2185 u108 108),Z5214,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2940 113),(R Z5814 u102 102),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4060 u86 86),Z7020,(R u79 Z658 79)⟩,⟨Z1490,Z4855,Z1490,Z1490⟩,⟨Z2361,(R Z5371 u86 86),Z2361,Z2361⟩,⟨Z3124,Z6076,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z764 15),(R Z4292 u86 86),Z7199,(R u15 Z764 15)⟩,⟨(R Z1788 u36 36),Z4955,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2535 113),(R (R Z5471 u36 36) u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),Z6242,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R Z6254 u34 34),(R u1 Z4 1)⟩,⟨(R u79 Z785 79),(R Z4303 u86 86),Z7219,(R u79 Z785 79)⟩,⟨(R Z1813 u100 100),Z4963,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2541,Z5484,Z2541,Z2541⟩⟩,⟨⟨Z194,Z3642,(R Z6540 u34 34),Z194⟩,⟨(R Z1070 u86 86),(R (R Z4580 u36 36) u100 100),Z7471,(R Z1070 u86 86)⟩,⟨(R Z2051 u36 36),(R Z5087 u86 86),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u113 Z2744 113),Z5750,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3800,Z6701,(R u65 Z434 65)⟩,⟨(R u90 Z1264 90),Z4750,(R Z7688 u34 34),(R u90 Z1264 90)⟩,⟨(R u44 Z2193 44),Z5236,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u113 Z2953 113),Z5822,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z676,Z4080,Z7035,Z676⟩,⟨Z1497,(R (R Z4860 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2366,(R (R (R Z5376 u36 36) u86 86) u100 100),Z2366,Z2366⟩,⟨(R u127 Z3152 127),Z6091,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3418,(R Z6310 u34 34),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4354,(R Z7238 u34 34),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1913,(R (R Z5013 u36 36) u100 100),Z1913,Z1913⟩,⟨(R u113 Z2577 113),Z5606,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z261,Z3688,(R Z6568 u34 34),Z261⟩,⟨(R u24 Z1088 24),Z4622,Z7605,(R u24 Z1088 24)⟩,⟨Z2089,Z5146,Z2089,Z2089⟩,⟨Z2781,(R (R Z5766 u36 36) u100 100),Z2781,Z2781⟩⟩,⟨⟨Z486,Z3866,(R Z6905 u92 92),Z486⟩,⟨(R (R u90 Z1335 90) u92 92),Z4780,Z7732,(R (R u90 Z1335 90) u92 92)⟩,⟨(R u44 Z2249 44),(R (R Z5273 u36 36) u100 100),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z2997,Z5845,Z2997,Z2997⟩⟩,⟨⟨Z706,Z4120,Z7101,Z706⟩,⟨(R u90 Z1532 90),Z4883,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2393,(R Z5393 u86 86),Z2393,Z2393⟩,⟨Z3197,(R Z6131 u34 34),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,Z6444,(R u65 Z67 65)⟩,⟨Z940,Z4488,Z7276,Z940⟩,⟨Z1948,Z5032,Z1948,Z1948⟩,⟨Z2665,Z5694,Z2665,Z2665⟩⟩,⟨⟨Z300,Z3729,Z6607,Z300⟩,⟨Z1174,Z4686,(R Z7634 u92 92),Z1174⟩,⟨Z2130,Z5166,Z2130,Z2130⟩,⟨(R u127 Z2846 127),(R (R Z5782 u36 36) u100 100),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z3986 u86 86),(R Z6961 u34 34),(R u15 Z519 15)⟩,⟨(R Z1388 u92 92),(R Z4798 u86 86),(R Z7764 u34 34),(R Z1388 u92 92)⟩,⟨Z2318,(R Z5323 u86 86),Z2318,Z2318⟩,⟨(R u63 Z3025 63),Z5870,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4176,Z7122,(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4906,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2454,(R Z5414 u86 86),Z2454,Z2454⟩,⟨(R Z3224 u128 128),Z6167,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3561,(R Z6496 u34 34),(R u65 Z128 65)⟩,⟨(R u24 Z983 24),Z4542,Z7380,(R u24 Z983 24)⟩,⟨Z2024,Z5052,Z2024,Z2024⟩,⟨(R Z2696 u100 100),(R Z5722 u102 102),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z349,Z3760,Z6648,Z349⟩,⟨(R u24 Z1193 24),Z4732,(R Z7661 u92 92),(R u24 Z1193 24)⟩,⟨Z2168,(R Z5197 u86 86),Z2168,Z2168⟩,⟨Z2891,(R Z5802 u102 102),Z2891,Z2891⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4032,(R Z6995 u34 34),(R (R Z614 u92 92) u108 108)⟩,⟨Z1447,Z4838,Z1447,Z1447⟩,⟨Z2349,(R Z5358 u86 86),Z2349,Z2349⟩,⟨Z3084,Z6044,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z752 79),(R Z4272 u86 86),Z7172,(R u79 Z752 79)⟩,⟨Z1758,(R (R (R Z4942 u36 36) u86 86) u100 100),Z1758,Z1758⟩,⟨(R u49 Z2524 49),Z5459,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),Z6211,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3327,Z6262,(R u1 Z9 1)⟩,⟨(R u79 Z789 79),(R Z4307 u86 86),Z7224,(R u79 Z789 79)⟩,⟨Z1871,(R (R Z4981 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u49 Z2546 49),Z5495,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,(R Z6547 u34 34),(R u65 Z221 65)⟩,⟨Z1075,(R (R Z4588 u36 36) u100 100),(R Z7578 u34 34),Z1075⟩,⟨Z2064,(R Z5093 u102 102),Z2064,Z2064⟩,⟨Z2755,(R (R (R Z5754 u36 36) u100 100) u102 102),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z446 65),Z3814,Z6707,(R u65 Z446 65)⟩,⟨Z1280,(R (R Z4758 u36 36) u100 100),(R Z7696 u34 34),Z1280⟩,⟨Z2230,(R (R Z5248 u36 36) u100 100),Z2230,Z2230⟩,⟨Z2961,Z5827,Z2961,Z2961⟩⟩,⟨⟨Z689,(R Z4088 u102 102),Z7042,Z689⟩,⟨Z1503,(R (R Z4864 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2370,(R (R (R Z5380 u36 36) u86 86) u100 100),Z2370,Z2370⟩,⟨(R u127 Z3163 127),Z6099,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,Z6323,(R u65 Z31 65)⟩,⟨(R Z885 u26 26),Z4368,Z7245,(R Z885 u26 26)⟩,⟨(R Z1922 u102 102),(R (R Z5017 u36 36) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2598 49),(R (R Z5614 u36 36) u100 100),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z268,Z3692,Z6576,Z268⟩,⟨(R u24 Z1092 24),Z4644,Z7611,(R u24 Z1092 24)⟩,⟨Z2105,(R (R Z5150 u36 36) u100 100),Z2105,Z2105⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z5770 u36 36) u100 100),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u90 Z495 90),Z3875,Z6914,(R u90 Z495 90)⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z4786 u86 86),(R Z7740 u34 34),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u44 Z2258 44),Z5289,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3003,Z5853,Z3003,Z3003⟩⟩,⟨⟨Z711,Z4140,(R (R Z7108 u34 34) u92 92),Z711⟩,⟨(R u90 Z1539 90),Z4890,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2398 u102 102),(R Z5397 u86 86),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3201,Z6140,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R (R Z6456 u34 34) u92 92),(R u65 Z71 65)⟩,⟨Z952,Z4500,Z7292,Z952⟩,⟨Z1990,Z5036,Z1990,Z1990⟩,⟨(R Z2671 u36 36),Z5707,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u15 Z315 15),Z3737,Z6619,(R u15 Z315 15)⟩,⟨(R Z1180 u88 88),Z4696,(R Z7642 u92 92),(R Z1180 u88 88)⟩,⟨Z2135,Z5173,Z2135,Z2135⟩,⟨(R u127 Z2852 127),(R (R Z5786 u36 36) u100 100),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4000,(R Z6975 u92 92),(R u79 Z544 79)⟩,⟨Z1393,(R (R Z4803 u36 36) u100 100),Z7774,Z1393⟩,⟨Z2327,(R Z5341 u86 86),Z2327,Z2327⟩,⟨(R u127 Z3049 127),(R Z5914 u34 34),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4190 u86 86),(R Z7128 u34 34),(R u15 Z734 15)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),Z4918,(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨Z2478,Z5439,Z2478,Z2478⟩,⟨(R Z3229 u128 128),Z6174,(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3587,Z6512,(R u68 Z173 68)⟩,⟨Z1000,Z4550,(R Z7413 u34 34),Z1000⟩,⟨Z2029,(R Z5057 u86 86),Z2029,Z2029⟩,⟨Z2700,Z5729,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z380 68),Z3764,Z6663,(R u68 Z380 68)⟩,⟨(R u24 Z1197 24),Z4736,(R Z7670 u92 92),(R u24 Z1197 24)⟩,⟨Z2172,(R Z5201 u86 86),Z2172,Z2172⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z5807 u102 102),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z634 15),Z4040,(R Z7000 u34 34),(R u15 Z634 15)⟩,⟨Z1465,Z4847,Z1465,Z1465⟩,⟨Z2353,(R Z5362 u86 86),Z2353,Z2353⟩,⟨(R u44 Z3091 44),(R Z6063 u34 34),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4276 u36 36) u86 86) u100 100),Z7185,(R u79 Z757 79)⟩,⟨(R Z1763 u102 102),(R Z4946 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2528 113),Z5463,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),Z6222,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,Z6272,(R u65 Z19 65)⟩,⟨(R u79 Z793 79),Z4326,(R Z7229 u92 92),(R u79 Z793 79)⟩,⟨Z1885,Z4999,Z1885,Z1885⟩,⟨(R u113 Z2569 113),Z5503,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3665,(R Z6558 u34 34),(R u65 Z232 65)⟩,⟨(R u24 Z1080 24),(R Z4596 u102 102),(R Z7591 u34 34),(R u24 Z1080 24)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5099,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2769,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z452 65),Z3829,Z6884,(R u65 Z452 65)⟩,⟨(R u90 Z1321 90),Z4765,Z7706,(R u90 Z1321 90)⟩,⟨(R Z2237 u108 108),Z5260,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2986,Z5835,Z2986,Z2986⟩⟩,⟨⟨Z693,Z4098,Z7057,Z693⟩,⟨Z1510,(R Z4869 u102 102),Z1510,Z1510⟩,⟨Z2377,(R (R Z5385 u86 86) u102 102),Z2377,Z2377⟩,⟨Z3175,Z6106,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,Z6347,(R u1 Z40 1)⟩,⟨(R Z889 u26 26),Z4448,(R Z7249 u34 34),(R Z889 u26 26)⟩,⟨Z1928,(R Z5021 u102 102),Z1928,Z1928⟩,⟨(R u113 Z2623 113),Z5645,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z275,Z3699,Z6588,Z275⟩,⟨Z1096,Z4660,Z7617,Z1096⟩,⟨Z2110,(R (R Z5155 u36 36) u100 100),Z2110,Z2110⟩,⟨Z2806,(R (R Z5774 u36 36) u100 100),Z2806,Z2806⟩⟩,⟨⟨(R u90 Z499 90),Z3881,(R Z6934 u92 92),(R u90 Z499 90)⟩,⟨Z1345,(R (R Z4790 u86 86) u102 102),(R Z7746 u34 34),Z1345⟩,⟨(R u44 Z2265 44),Z5311,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u90 Z3007 90),Z5857,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z716,(R (R Z4150 u36 36) u100 100),(R Z7112 u92 92),Z716⟩,⟨Z1553,Z4895,Z1553,Z1553⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5402 u86 86),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3209,Z6148,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3524,(R Z6482 u92 92),(R u1 Z104 1)⟩,⟨Z967,(R (R Z4514 u36 36) u100 100),(R (R Z7333 u34 34) u92 92),Z967⟩,⟨Z2004,Z5040,Z2004,Z2004⟩,⟨Z2680,(R (R Z5711 u36 36) u100 100),Z2680,Z2680⟩⟩,⟨⟨(R u79 Z331 79),Z3742,Z6627,(R u79 Z331 79)⟩,⟨(R u24 Z1185 24),Z4712,(R (R Z7646 u34 34) u92 92),(R u24 Z1185 24)⟩,⟨(R u44 Z2140 44),Z5184,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2870,(R Z5790 u102 102),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z555 79),Z4008,(R Z6981 u92 92),(R u79 Z555 79)⟩,⟨Z1402,Z4808,Z7806,Z1402⟩,⟨Z2338,(R Z5348 u86 86),Z2338,Z2338⟩,⟨(R u127 Z3057 127),Z5939,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4214 u36 36) u100 100),(R Z7135 u34 34),(R u79 Z744 79)⟩,⟨Z1659,Z4926,Z1659,Z1659⟩,⟨(R Z2504 u128 128),(R (R Z5444 u36 36) u100 100),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R u63 Z3239 63),(R Z6194 u34 34),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3596,Z6528,(R u68 Z181 68)⟩,⟨Z1023,(R (R Z4562 u36 36) u100 100),(R Z7432 u92 92),Z1023⟩,⟨Z2034,(R Z5075 u86 86),Z2034,Z2034⟩,⟨(R u49 Z2719 49),Z5738,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u68 Z392 68),Z3771,Z6671,(R u68 Z392 68)⟩,⟨(R u24 Z1201 24),(R (R Z4741 u36 36) u100 100),(R Z7676 u92 92),(R u24 Z1201 24)⟩,⟨Z2182,(R Z5207 u86 86),Z2182,Z2182⟩,⟨(R u49 Z2920 49),(R Z5811 u102 102),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z648 79),Z4052,Z7014,(R u79 Z648 79)⟩,⟨Z1480,Z4852,Z1480,Z1480⟩,⟨Z2358,(R Z5367 u86 86),Z2358,Z2358⟩,⟨(R (R (R Z3120 u92 92) u108 108) u128 128),Z6071,(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4282 u86 86),Z7191,(R u15 Z761 15)⟩,⟨Z1785,(R Z4950 u86 86),Z1785,Z1785⟩,⟨(R u113 Z2532 113),(R (R Z5468 u36 36) u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),Z6231,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,Z6286,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4336 u102 102),(R Z7234 u92 92),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1896,Z5009,Z1896,Z1896⟩,⟨(R u113 Z2573 113),Z5596,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3680,(R Z6563 u34 34),(R u65 Z239 65)⟩,⟨Z1084,(R Z4612 u102 102),Z7599,Z1084⟩,⟨(R Z2081 u100 100),(R (R Z5138 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2776,(R (R Z5762 u36 36) u100 100),Z2776,Z2776⟩⟩,⟨⟨(R Z482 u26 26),Z3848,(R Z6891 u34 34),(R Z482 u26 26)⟩,⟨(R u90 Z1331 90),Z4769,Z7721,(R u90 Z1331 90)⟩,⟨(R u44 Z2243 44),Z5266,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z2991 u26 26),Z5840,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z697,Z4108,(R Z7097 u34 34),Z697⟩,⟨Z1520,Z4876,Z1520,Z1520⟩,⟨Z2384,(R (R Z5389 u86 86) u102 102),Z2384,Z2384⟩,⟨Z3190,(R Z6123 u92 92),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3488,Z6416,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z913 u86 86),(R (R Z4474 u36 36) u100 100),(R Z7255 u34 34),(R Z913 u86 86)⟩,⟨Z1938,(R Z5026 u102 102),Z1938,Z1938⟩,⟨(R u113 Z2634 113),Z5659,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3706,Z6599,(R (R Z296 u86 86) u102 102)⟩,⟨Z1155,Z4678,Z7627,Z1155⟩,⟨Z2116,(R Z5160 u102 102),Z2116,Z2116⟩,⟨(R u127 Z2834 127),(R (R Z5778 u36 36) u100 100),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u90 Z504 90),Z3885,Z6942,(R u90 Z504 90)⟩,⟨Z1367,(R Z4794 u86 86),(R Z7752 u34 34),Z1367⟩,⟨Z2300,(R (R (R Z5317 u36 36) u86 86) u100 100),Z2300,Z2300⟩,⟨(R u90 Z3011 90),Z5863,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z720,Z4164,(R Z7118 u34 34),Z720⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4901,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5408 u86 86),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3220,Z6160,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3553,(R Z6491 u92 92),(R u68 (R u65 Z117 65) 68)⟩,⟨Z974,Z4526,Z7345,Z974⟩,⟨Z2010,Z5047,Z2010,Z2010⟩,⟨Z2688,(R (R Z5715 u36 36) u100 100),Z2688,Z2688⟩⟩,⟨⟨(R u79 Z341 79),Z3749,Z6640,(R u79 Z341 79)⟩,⟨(R u24 Z1189 24),Z4721,(R (R Z7651 u34 34) u92 92),(R u24 Z1189 24)⟩,⟨(R u44 Z2149 44),Z5188,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u24 Z2878 24),(R Z5797 u102 102),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z565,Z4020,Z6990,Z565⟩,⟨Z1412,Z4827,Z1412,Z1412⟩,⟨Z2344,(R Z5352 u86 86),Z2344,Z2344⟩,⟨Z3068,Z6038,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z748 79),(R Z4262 u86 86),Z7157,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4937 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2511 49),(R Z5455 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),Z6200,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3616,(R Z6535 u34 34),(R (R u68 Z190 68) u100 100)⟩,⟨Z1063,(R (R Z4572 u36 36) u100 100),Z7442,Z1063⟩,⟨Z2044,(R (R Z5079 u86 86) u102 102),Z2044,Z2044⟩,⟨(R u113 Z2733 113),Z5744,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z406,Z3794,Z6695,Z406⟩,⟨Z1235,Z4746,(R Z7684 u92 92),Z1235⟩,⟨(R Z2186 u108 108),Z5215,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2943 113),(R Z5815 u102 102),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z659 79),Z4064,Z7021,(R u79 Z659 79)⟩,⟨Z1491,Z4856,Z1491,Z1491⟩,⟨Z2362,(R Z5372 u86 86),Z2362,Z2362⟩,⟨(R u63 Z3127 63),Z6079,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4294 u86 86),Z7200,(R u15 Z765 15)⟩,⟨(R Z1789 u36 36),(R (R Z4956 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2536 113),(R (R Z5472 u36 36) u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3273 63),Z6244,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R Z6255 u34 34),(R u1 Z5 1)⟩,⟨(R u79 Z786 79),(R Z4304 u86 86),Z7220,(R u79 Z786 79)⟩,⟨(R Z1814 u100 100),Z4964,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2542 49),Z5490,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3644,(R Z6543 u34 34),(R u1 Z200 1)⟩,⟨(R Z1071 u86 86),(R (R Z4582 u36 36) u100 100),Z7472,(R Z1071 u86 86)⟩,⟨(R Z2052 u36 36),Z5090,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u113 Z2745 113),Z5751,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3810,Z6703,(R u65 Z437 65)⟩,⟨(R u90 Z1265 90),Z4751,(R Z7689 u34 34),(R u90 Z1265 90)⟩,⟨(R u44 Z2197 44),Z5244,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u113 Z2955 113),Z5823,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z679,(R (R Z4082 u36 36) u100 100),Z7036,Z679⟩,⟨Z1499,(R (R Z4861 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2367,(R (R (R Z5377 u36 36) u86 86) u100 100),Z2367,Z2367⟩,⟨(R u127 Z3153 127),Z6092,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3451,(R Z6311 u34 34),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4356,Z7239,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),(R (R Z5014 u36 36) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2593,Z5607,Z2593,Z2593⟩⟩,⟨⟨Z262,Z3689,Z6571,Z262⟩,⟨(R u24 Z1089 24),Z4626,Z7606,(R u24 Z1089 24)⟩,⟨Z2095,Z5147,Z2095,Z2095⟩,⟨Z2790,(R (R Z5767 u36 36) u100 100),Z2790,Z2790⟩⟩,⟨⟨(R u90 Z488 90),Z3868,Z6906,(R u90 Z488 90)⟩,⟨(R (R u90 Z1336 90) u92 92),Z4781,(R Z7733 u34 34),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u44 Z2252 44),(R (R Z5274 u36 36) u100 100),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u90 Z2998 90),Z5847,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z707,(R Z4126 u86 86),Z7103,Z707⟩,⟨(R u90 Z1533 90),Z4885,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2395 u102 102),(R Z5394 u86 86),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3198,(R Z6132 u34 34),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,Z6445,(R u65 Z68 65)⟩,⟨Z948,Z4492,Z7288,Z948⟩,⟨Z1977,Z5033,Z1977,Z1977⟩,⟨(R Z2668 u36 36),Z5701,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u15 Z305 15),Z3730,Z6608,(R u15 Z305 15)⟩,⟨(R Z1176 u88 88),Z4688,(R Z7635 u92 92),(R Z1176 u88 88)⟩,⟨Z2131,Z5169,Z2131,Z2131⟩,⟨(R u127 Z2847 127),(R (R Z5783 u36 36) u100 100),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z3988 u86 86),Z6965,(R u15 Z531 15)⟩,⟨(R Z1389 u92 92),Z4800,(R Z7765 u34 34),(R Z1389 u92 92)⟩,⟨Z2319,(R Z5324 u86 86),Z2319,Z2319⟩,⟨(R u63 Z3036 63),Z5872,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4182,Z7124,(R u15 Z730 15)⟩,⟨Z1606,Z4910,Z1606,Z1606⟩,⟨(R u44 Z2465 44),(R Z5415 u86 86),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R Z3225 u128 128),Z6168,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,Z6500,(R u65 Z129 65)⟩,⟨Z985,Z4544,Z7381,Z985⟩,⟨Z2025,Z5053,Z2025,Z2025⟩,⟨(R Z2697 u100 100),(R Z5724 u102 102),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z353,Z3761,Z6651,Z353⟩,⟨(R u24 Z1194 24),Z4733,(R Z7664 u92 92),(R u24 Z1194 24)⟩,⟨Z2169,(R (R (R Z5198 u36 36) u86 86) u100 100),Z2169,Z2169⟩,⟨Z2897,(R Z5803 u102 102),Z2897,Z2897⟩⟩,⟨⟨Z618,Z4034,(R Z6997 u34 34),Z618⟩,⟨Z1452,(R (R Z4839 u36 36) u100 100),Z1452,Z1452⟩,⟨Z2350,(R Z5359 u86 86),Z2350,Z2350⟩,⟨(R u44 Z3085 44),(R Z6055 u92 92),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4273 u36 36) u86 86) u100 100),(R Z7176 u92 92),(R u79 Z753 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z4943 u86 86) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2525 113),Z5460,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),Z6212,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3328,Z6264,(R u1 Z12 1)⟩,⟨(R u79 Z790 79),(R Z4308 u86 86),Z7226,(R u79 Z790 79)⟩,⟨Z1873,Z4988,Z1873,Z1873⟩,⟨(R u49 Z2548 49),Z5496,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3651,(R Z6548 u34 34),(R u65 Z225 65)⟩,⟨(R u24 Z1077 24),(R Z4590 u102 102),(R Z7588 u34 34),(R u24 Z1077 24)⟩,⟨Z2065,Z5094,Z2065,Z2065⟩,⟨Z2761,(R (R (R Z5755 u36 36) u100 100) u102 102),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z447 65),Z3816,Z6708,(R u65 Z447 65)⟩,⟨Z1287,Z4760,Z7697,Z1287⟩,⟨Z2231,Z5255,Z2231,Z2231⟩,⟨Z2965,Z5829,Z2965,Z2965⟩⟩,⟨⟨Z690,Z4090,Z7050,Z690⟩,⟨Z1504,(R (R Z4865 u36 36) u100 100),Z1504,Z1504⟩,⟨Z2371,(R (R (R Z5381 u36 36) u86 86) u100 100),Z2371,Z2371⟩,⟨(R u127 Z3164 127),Z6100,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,Z6327,(R u65 Z32 65)⟩,⟨(R Z886 u26 26),Z4428,Z7246,(R Z886 u26 26)⟩,⟨Z1923,(R (R Z5018 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u49 Z2610 49),(R (R Z5615 u36 36) u100 100),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z270,Z3694,Z6579,Z270⟩,⟨Z1093,Z4646,Z7612,Z1093⟩,⟨Z2107,(R (R Z5151 u36 36) u100 100),Z2107,Z2107⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z5771 u36 36) u100 100),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z496,Z3878,Z6915,Z496⟩,⟨Z1341,(R Z4787 u86 86),(R Z7741 u34 34),Z1341⟩,⟨(R u44 Z2261 44),Z5299,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u90 Z3004 90),Z5854,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z712,Z4142,(R Z7109 u92 92),Z712⟩,⟨Z1542,Z4891,Z1542,Z1542⟩,⟨(R Z2399 u102 102),(R Z5399 u86 86),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3202,Z6143,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z88,Z3517,(R Z6460 u92 92),Z88⟩,⟨Z964,Z4502,Z7296,Z964⟩,⟨Z1998,Z5037,Z1998,Z1998⟩,⟨(R Z2672 u36 36),(R (R (R Z5708 u36 36) u100 100) u102 102),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u15 Z318 15),Z3738,Z6620,(R u15 Z318 15)⟩,⟨Z1181,Z4704,(R (R Z7643 u34 34) u92 92),Z1181⟩,⟨Z2136,Z5178,Z2136,Z2136⟩,⟨Z2855,(R (R Z5787 u36 36) u100 100),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z545 79),Z4002,(R Z6976 u92 92),(R u79 Z545 79)⟩,⟨Z1399,(R Z4804 u102 102),Z7779,Z1399⟩,⟨Z2328,(R (R (R Z5342 u36 36) u86 86) u100 100),Z2328,Z2328⟩,⟨(R u127 Z3050 127),(R Z5915 u34 34),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4192 u86 86),(R Z7129 u34 34),(R u15 Z741 15)⟩,⟨(R (R Z1655 u92 92) u128 128),Z4920,(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨Z2495,Z5440,Z2495,Z2495⟩,⟨(R u63 Z3232 63),Z6175,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3589,Z6519,(R u68 Z175 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z4554 u36 36) u100 100) u102 102),Z7422,(R u68 Z1006 68)⟩,⟨Z2030,Z5062,Z2030,Z2030⟩,⟨(R u49 Z2706 49),Z5730,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z383,Z3765,Z6664,Z383⟩,⟨(R u24 Z1198 24),Z4738,(R Z7671 u92 92),(R u24 Z1198 24)⟩,⟨Z2179,(R Z5204 u86 86),Z2179,Z2179⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z5808 u102 102),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z645 79),Z4044,Z7001,(R u79 Z645 79)⟩,⟨Z1470,(R (R Z4849 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2354,(R (R (R Z5363 u36 36) u86 86) u100 100),Z2354,Z2354⟩,⟨Z3099,(R Z6064 u34 34),Z3099,Z3099⟩⟩,⟨⟨Z758,(R (R Z4278 u86 86) u102 102),Z7186,Z758⟩,⟨Z1765,(R Z4947 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2529 113),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),Z6223,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3376,Z6278,(R u65 Z20 65)⟩,⟨(R u79 Z794 79),Z4328,(R Z7230 u92 92),(R u79 Z794 79)⟩,⟨Z1892,Z5000,Z1892,Z1892⟩,⟨(R u113 Z2570 113),Z5505,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3666,(R Z6559 u34 34),(R u65 Z233 65)⟩,⟨Z1081,(R Z4600 u102 102),(R Z7593 u34 34),Z1081⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5128 u36 36) u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2773,(R (R (R Z5759 u36 36) u100 100) u102 102),Z2773,Z2773⟩⟩,⟨⟨Z455,Z3830,Z6886,Z455⟩,⟨(R u90 Z1322 90),Z4766,Z7710,(R u90 Z1322 90)⟩,⟨(R Z2238 u108 108),Z5263,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2988 u26 26),Z5836,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z694,Z4100,Z7067,Z694⟩,⟨Z1514,(R Z4872 u102 102),Z1514,Z1514⟩,⟨Z2378,(R (R Z5386 u86 86) u102 102),Z2378,Z2378⟩,⟨Z3177,Z6108,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,(R Z6410 u34 34),(R u1 Z41 1)⟩,⟨(R u90 Z904 90),Z4456,(R Z7251 u34 34),(R u90 Z904 90)⟩,⟨Z1932,(R Z5023 u102 102),Z1932,Z1932⟩,⟨(R u113 Z2624 113),Z5647,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z284,Z3701,Z6592,Z284⟩,⟨Z1129,Z4668,Z7619,Z1129⟩,⟨Z2112,(R (R Z5156 u36 36) u100 100),Z2112,Z2112⟩,⟨(R u63 Z2814 63),(R (R Z5775 u36 36) u100 100),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z500,Z3882,Z6935,Z500⟩,⟨Z1355,(R Z4791 u86 86),(R Z7747 u34 34),Z1355⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5314 u86 86),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3008,Z5858,Z3008,Z3008⟩⟩,⟨⟨Z717,(R (R Z4152 u36 36) u100 100),(R Z7114 u92 92),Z717⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4898,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5403 u86 86),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3210,Z6155,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3525,(R Z6487 u92 92),(R Z113 u4 4)⟩,⟨Z969,(R (R Z4516 u36 36) u100 100),(R Z7336 u92 92),Z969⟩,⟨Z2006,Z5043,Z2006,Z2006⟩,⟨Z2682,(R (R Z5712 u36 36) u100 100),Z2682,Z2682⟩⟩,⟨⟨(R u79 Z334 79),Z3745,Z6628,(R u79 Z334 79)⟩,⟨(R u24 Z1186 24),Z4714,(R (R Z7648 u34 34) u92 92),(R u24 Z1186 24)⟩,⟨Z2142,Z5185,Z2142,Z2142⟩,⟨Z2871,(R Z5792 u102 102),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4010 u36 36) u100 100),(R Z6982 u34 34),(R u79 Z556 79)⟩,⟨Z1403,Z4809,Z7813,Z1403⟩,⟨Z2339,(R Z5349 u86 86),Z2339,Z2339⟩,⟨(R u127 Z3061 127),Z6031,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4242,(R Z7136 u34 34),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4927 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5450,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨(R u63 Z3247 63),(R Z6195 u34 34),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3613,Z6531,(R u68 Z184 68)⟩,⟨Z1025,(R (R Z4564 u36 36) u100 100),(R Z7434 u34 34),Z1025⟩,⟨Z2038,(R Z5076 u86 86),Z2038,Z2038⟩,⟨(R u113 Z2727 113),Z5739,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z394,Z3773,Z6672,Z394⟩,⟨(R u24 Z1202 24),(R Z4742 u102 102),(R Z7677 u92 92),(R u24 Z1202 24)⟩,⟨(R Z2183 u108 108),Z5211,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u49 Z2921 49),(R Z5812 u102 102),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z656 79),Z4054,Z7018,(R u79 Z656 79)⟩,⟨Z1481,Z4853,Z1481,Z1481⟩,⟨Z2359,(R Z5369 u86 86),Z2359,Z2359⟩,⟨(R (R (R Z3122 u92 92) u108 108) u128 128),Z6072,(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R (R Z3122 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4284 u86 86),(R Z7192 u34 34),(R u15 Z762 15)⟩,⟨(R Z1786 u36 36),(R Z4951 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2533 113),(R (R Z5469 u36 36) u100 100),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3270 63),Z6232,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,Z6290,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4340,(R Z7235 u92 92),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,Z5010,Z1897,Z1897⟩,⟨(R u113 Z2574 113),(R (R Z5598 u36 36) u100 100),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z244,Z3682,(R Z6564 u34 34),Z244⟩,⟨Z1085,(R Z4616 u102 102),Z7601,Z1085⟩,⟨(R (R Z2082 u100 100) u102 102),Z5141,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2777,(R (R Z5763 u36 36) u100 100),Z2777,Z2777⟩⟩,⟨⟨(R Z483 u26 26),Z3849,Z6899,(R Z483 u26 26)⟩,⟨(R u90 Z1332 90),Z4772,Z7728,(R u90 Z1332 90)⟩,⟨(R u44 Z2245 44),Z5267,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2992,Z5841,Z2992,Z2992⟩⟩,⟨⟨Z702,Z4112,Z7098,Z702⟩,⟨(R u90 Z1527 90),Z4879,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2386,(R Z5390 u86 86),Z2386,Z2386⟩,⟨Z3194,(R Z6124 u92 92),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3489,Z6423,(R u68 (R u65 Z64 65) 68)⟩,⟨Z917,(R (R Z4476 u36 36) u100 100),Z7270,Z917⟩,⟨Z1939,(R Z5027 u102 102),Z1939,Z1939⟩,⟨(R u113 Z2635 113),Z5660,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3725,Z6600,(R (R Z297 u86 86) u102 102)⟩,⟨Z1167,Z4680,Z7629,Z1167⟩,⟨Z2121,(R Z5163 u102 102),Z2121,Z2121⟩,⟨(R u127 Z2837 127),(R (R Z5779 u36 36) u100 100),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z507,Z3976,Z6943,Z507⟩,⟨Z1381,(R Z4795 u86 86),(R Z7755 u34 34),Z1381⟩,⟨Z2303,(R (R Z5318 u86 86) u102 102),Z2303,Z2303⟩,⟨Z3012,Z5864,Z3012,Z3012⟩⟩,⟨⟨Z721,Z4168,Z7119,Z721⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4902,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5409 u86 86),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3221,Z6163,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3555,(R Z6492 u92 92),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 Z975 24),Z4534,Z7350,(R u24 Z975 24)⟩,⟨Z2015,Z5049,Z2015,Z2015⟩,⟨Z2691,(R (R Z5716 u36 36) u100 100),Z2691,Z2691⟩⟩,⟨⟨(R u79 Z343 79),Z3756,Z6643,(R u79 Z343 79)⟩,⟨(R u24 Z1190 24),Z4722,(R Z7653 u92 92),(R u24 Z1190 24)⟩,⟨(R u44 Z2152 44),(R Z5193 u86 86),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2880,(R Z5798 u102 102),Z2880,Z2880⟩⟩,⟨⟨(R u44 Z581 44),Z4022,(R Z6992 u34 34),(R u44 Z581 44)⟩,⟨Z1413,Z4834,Z1413,Z1413⟩,⟨Z2345,(R (R (R Z5353 u36 36) u86 86) u100 100),Z2345,Z2345⟩,⟨Z3071,Z6040,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z749 79),(R Z4266 u86 86),Z7162,(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4939 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),Z5456,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),Z6203,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3618,(R Z6536 u34 34),(R (R u68 Z191 68) u100 100)⟩,⟨Z1064,(R (R Z4574 u36 36) u100 100),Z7443,Z1064⟩,⟨Z2045,(R Z5084 u86 86),Z2045,Z2045⟩,⟨(R u113 Z2738 113),Z5747,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3795,Z6696,(R u1 Z414 1)⟩,⟨(R Z1259 u26 26),Z4747,(R Z7685 u92 92),(R Z1259 u26 26)⟩,⟨(R Z2188 u108 108),Z5216,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2946 113),(R Z5816 u102 102),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z660 79),Z4072,Z7031,(R u79 Z660 79)⟩,⟨Z1494,Z4857,Z1494,Z1494⟩,⟨Z2363,(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102),Z2363,Z2363⟩,⟨(R u63 Z3128 63),Z6080,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4298 u86 86),Z7201,(R u15 Z766 15)⟩,⟨Z1791,(R Z4957 u102 102),Z1791,Z1791⟩,⟨(R u113 Z2537 113),(R Z5473 u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3274 63),(R Z6246 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3324,(R Z6256 u34 34),(R u1 Z6 1)⟩,⟨(R u79 Z787 79),(R Z4305 u86 86),Z7221,(R u79 Z787 79)⟩,⟨(R Z1815 u100 100),Z4965,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2543 49),Z5491,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3645,(R Z6544 u34 34),(R u1 Z201 1)⟩,⟨(R Z1072 u86 86),(R (R Z4584 u36 36) u100 100),Z7486,(R Z1072 u86 86)⟩,⟨(R Z2053 u36 36),Z5091,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2750,Z5752,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z440 65),Z3811,Z6704,(R u65 Z440 65)⟩,⟨(R u90 Z1267 90),(R Z4752 u86 86),(R Z7691 u34 34),(R u90 Z1267 90)⟩,⟨(R u44 Z2198 44),Z5245,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u113 Z2956 113),Z5824,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z682,(R (R Z4084 u36 36) u100 100),Z7040,Z682⟩,⟨Z1500,(R (R Z4862 u36 36) u100 100),Z1500,Z1500⟩,⟨Z2368,(R (R (R Z5378 u36 36) u86 86) u100 100),Z2368,Z2368⟩,⟨(R u127 Z3154 127),Z6095,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3452,(R Z6312 u34 34),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4362,Z7240,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),(R (R Z5015 u36 36) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2594,(R (R Z5609 u36 36) u100 100),Z2594,Z2594⟩⟩,⟨⟨Z263,Z3690,Z6572,Z263⟩,⟨(R u24 Z1090 24),Z4628,Z7608,(R u24 Z1090 24)⟩,⟨Z2096,(R (R (R Z5148 u36 36) u100 100) u102 102),Z2096,Z2096⟩,⟨(R Z2800 u102 102),(R (R Z5768 u36 36) u100 100),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z489,Z3873,(R Z6907 u34 34),Z489⟩,⟨(R (R u90 Z1337 90) u92 92),Z4783,(R Z7735 u34 34),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u44 Z2254 44),(R (R Z5275 u36 36) u100 100),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u90 Z3001 90),Z5848,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z708,Z4130,Z7104,Z708⟩,⟨Z1536,Z4886,Z1536,Z1536⟩,⟨(R Z2396 u102 102),(R Z5395 u86 86),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3199,Z6136,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R (R Z6454 u34 34) u92 92),(R u65 Z69 65)⟩,⟨Z949,Z4496,Z7290,Z949⟩,⟨Z1978,Z5034,Z1978,Z1978⟩,⟨Z2669,Z5702,Z2669,Z2669⟩⟩,⟨⟨(R u15 Z308 15),Z3733,Z6615,(R u15 Z308 15)⟩,⟨(R Z1177 u88 88),Z4692,(R Z7640 u92 92),(R Z1177 u88 88)⟩,⟨Z2133,Z5170,Z2133,Z2133⟩,⟨(R u127 Z2849 127),(R (R Z5784 u36 36) u100 100),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z539 79),Z3990,(R Z6971 u92 92),(R u79 Z539 79)⟩,⟨(R Z1390 u92 92),Z4801,(R Z7766 u34 34),(R Z1390 u92 92)⟩,⟨Z2321,(R Z5325 u86 86),Z2321,Z2321⟩,⟨(R u63 Z3037 63),Z5890,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4184,Z7125,(R u15 Z731 15)⟩,⟨(R u24 Z1617 24),Z4916,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u44 Z2466 44),(R Z5416 u86 86),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R Z3226 u128 128),Z6170,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,Z6504,(R u65 Z130 65)⟩,⟨(R u24 Z988 24),Z4546,Z7395,(R u24 Z988 24)⟩,⟨Z2027,Z5054,Z2027,Z2027⟩,⟨(R Z2698 u100 100),Z5726,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u24 Z369 24),Z3762,Z6659,(R u24 Z369 24)⟩,⟨(R u24 Z1195 24),Z4734,(R Z7665 u92 92),(R u24 Z1195 24)⟩,⟨Z2170,(R (R Z5199 u86 86) u102 102),Z2170,Z2170⟩,⟨(R Z2906 u128 128),(R Z5805 u102 102),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z621 15),Z4036,(R Z6998 u34 34),(R u15 Z621 15)⟩,⟨Z1456,Z4841,Z1456,Z1456⟩,⟨Z2351,(R Z5360 u86 86),Z2351,Z2351⟩,⟨Z3086,Z6060,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4274 u36 36) u86 86) u100 100),Z7177,(R u79 Z754 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z4944 u86 86),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2526 113),Z5461,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),Z6219,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3345,Z6266,(R u1 Z15 1)⟩,⟨(R u79 Z791 79),(R Z4310 u86 86),(R Z7227 u92 92),(R u79 Z791 79)⟩,⟨Z1874,Z4989,Z1874,Z1874⟩,⟨(R u49 Z2550 49),Z5499,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3661,(R Z6555 u34 34),(R u65 Z226 65)⟩,⟨(R u24 Z1078 24),(R Z4592 u102 102),(R Z7589 u34 34),(R u24 Z1078 24)⟩,⟨Z2066,Z5097,Z2066,Z2066⟩,⟨Z2767,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z449 65),Z3817,Z6711,(R u65 Z449 65)⟩,⟨(R u90 Z1319 90),Z4761,Z7699,(R u90 Z1319 90)⟩,⟨Z2235,(R (R Z5258 u36 36) u100 100),Z2235,Z2235⟩,⟨Z2966,Z5832,Z2966,Z2966⟩⟩,⟨⟨Z691,Z4092,Z7051,Z691⟩,⟨Z1508,(R (R Z4866 u36 36) u100 100),Z1508,Z1508⟩,⟨Z2374,(R (R Z5382 u86 86) u102 102),Z2374,Z2374⟩,⟨(R u127 Z3165 127),Z6103,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,Z6336,(R u65 Z34 65)⟩,⟨Z887,(R (R Z4430 u36 36) u100 100),Z7247,Z887⟩,⟨Z1926,(R (R Z5019 u36 36) u100 100),Z1926,Z1926⟩,⟨(R u113 Z2621 113),Z5630,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z272,Z3696,Z6580,Z272⟩,⟨Z1094,Z4648,Z7614,Z1094⟩,⟨Z2108,(R (R Z5152 u36 36) u100 100),Z2108,Z2108⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z5772 u36 36) u100 100),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u90 Z497 90),Z3879,Z6916,(R u90 Z497 90)⟩,⟨Z1343,(R Z4788 u86 86),(R Z7742 u34 34),Z1343⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5307,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3005,Z5855,Z3005,Z3005⟩⟩,⟨⟨Z714,Z4144,(R Z7110 u92 92),Z714⟩,⟨(R u90 Z1545 90),Z4892,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2400 u102 102),(R Z5400 u86 86),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3203,Z6144,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3519,(R Z6471 u92 92),(R u1 Z101 1)⟩,⟨Z965,Z4508,(R Z7322 u34 34),Z965⟩,⟨Z2001,Z5038,Z2001,Z2001⟩,⟨(R Z2673 u36 36),(R (R Z5709 u36 36) u100 100),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u15 Z320 15),Z3739,Z6623,(R u15 Z320 15)⟩,⟨(R u24 Z1183 24),Z4708,(R (R Z7644 u34 34) u92 92),(R u24 Z1183 24)⟩,⟨(R u44 Z2137 44),Z5179,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2859,(R (R Z5788 u36 36) u100 100),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z550 79),Z4004,(R Z6979 u92 92),(R u79 Z550 79)⟩,⟨Z1400,Z4805,Z7799,Z1400⟩,⟨Z2329,(R (R Z5343 u86 86) u102 102),Z2329,Z2329⟩,⟨(R u127 Z3051 127),Z5918,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4202,(R Z7131 u34 34),(R u79 Z742 79)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z4921 u86 86),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R (R Z2501 u108 108) u128 128),Z5441,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨(R u63 Z3235 63),Z6176,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3591,Z6520,(R u68 Z178 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z4556 u36 36) u100 100) u102 102),(R Z7423 u92 92),(R u68 Z1012 68)⟩,⟨Z2032,Z5070,Z2032,Z2032⟩,⟨(R u49 Z2707 49),Z5734,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u68 Z386 68),Z3767,Z6667,(R u68 Z386 68)⟩,⟨(R u24 Z1199 24),Z4739,(R Z7672 u92 92),(R u24 Z1199 24)⟩,⟨Z2180,(R Z5205 u86 86),Z2180,Z2180⟩,⟨(R (R Z2911 u88 88) u128 128),(R Z5809 u102 102),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z646 79),Z4046,Z7007,(R u79 Z646 79)⟩,⟨Z1471,(R Z4850 u102 102),Z1471,Z1471⟩,⟨Z2356,(R (R Z5364 u86 86) u102 102),Z2356,Z2356⟩,⟨(R (R Z3118 u108 108) u128 128),Z6067,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4279 u86 86) u102 102),Z7189,(R u15 Z759 15)⟩,⟨Z1782,(R Z4948 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2530 113),(R (R Z5465 u36 36) u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),Z6227,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z6280,(R u65 Z21 65)⟩,⟨Z810,(R (R Z4330 u36 36) u100 100),(R Z7231 u92 92),Z810⟩,⟨Z1893,(R (R Z5002 u36 36) u100 100),Z1893,Z1893⟩,⟨(R u113 Z2571 113),Z5506,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3670,(R Z6560 u34 34),(R u65 Z237 65)⟩,⟨Z1082,(R Z4604 u102 102),(R Z7594 u34 34),Z1082⟩,⟨(R (R Z2079 u100 100) u102 102),Z5136,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2774,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2774,Z2774⟩⟩,⟨⟨Z459,Z3842,(R Z6889 u92 92),Z459⟩,⟨(R u90 Z1323 90),Z4767,Z7715,(R u90 Z1323 90)⟩,⟨(R Z2240 u108 108),Z5264,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2989 u26 26),Z5837,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z695,Z4104,Z7071,Z695⟩,⟨Z1515,(R Z4873 u102 102),Z1515,Z1515⟩,⟨Z2380,(R (R Z5387 u86 86) u102 102),Z2380,Z2380⟩,⟨Z3183,Z6112,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R Z6411 u34 34),(R u1 Z43 1)⟩,⟨(R u90 Z905 90),Z4464,(R Z7253 u34 34),(R u90 Z905 90)⟩,⟨Z1933,(R Z5024 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2632 113),Z5650,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3703,Z6595,(R Z294 u86 86)⟩,⟨(R u24 Z1130 24),Z4672,Z7620,(R u24 Z1130 24)⟩,⟨Z2113,(R Z5157 u102 102),Z2113,Z2113⟩,⟨(R u63 Z2824 63),(R (R Z5776 u36 36) u100 100),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u90 Z501 90),Z3883,(R Z6936 u34 34),(R u90 Z501 90)⟩,⟨Z1364,(R Z4792 u86 86),(R Z7750 u34 34),Z1364⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z5315 u86 86),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u90 Z3009 90),Z5859,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z718,(R Z4156 u102 102),(R Z7115 u92 92),Z718⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4899,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5404 u86 86),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3211,Z6156,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3536,(R Z6488 u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨Z970,(R Z4518 u102 102),(R Z7340 u92 92),Z970⟩,⟨Z2007,Z5044,Z2007,Z2007⟩,⟨Z2684,(R (R Z5713 u36 36) u100 100),Z2684,Z2684⟩⟩,⟨⟨(R u79 Z335 79),Z3746,Z6631,(R u79 Z335 79)⟩,⟨(R u24 Z1187 24),Z4716,(R (R Z7649 u34 34) u92 92),(R u24 Z1187 24)⟩,⟨Z2146,Z5186,Z2146,Z2146⟩,⟨(R u24 Z2872 24),(R Z5794 u102 102),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4012 u36 36) u100 100),Z6984,(R u79 Z557 79)⟩,⟨Z1404,Z4810,Z7830,Z1404⟩,⟨Z2342,(R Z5350 u86 86),Z2342,Z2342⟩,⟨(R u127 Z3062 127),Z6032,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4253 u86 86),Z7144,(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4934,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),Z5451,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),(R Z6196 u34 34),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3614,Z6532,(R u68 Z188 68)⟩,⟨Z1046,(R (R Z4568 u36 36) u100 100),Z7436,Z1046⟩,⟨Z2039,(R Z5077 u86 86),Z2039,Z2039⟩,⟨(R u113 Z2731 113),Z5740,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u68 Z397 68),Z3774,Z6691,(R u68 Z397 68)⟩,⟨(R u24 Z1204 24),Z4743,(R Z7682 u92 92),(R u24 Z1204 24)⟩,⟨(R Z2184 u108 108),(R (R Z5212 u36 36) u100 100),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u49 Z2932 49),(R Z5813 u102 102),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4058 u86 86),Z7019,(R u79 Z657 79)⟩,⟨Z1482,Z4854,Z1482,Z1482⟩,⟨Z2360,(R Z5370 u86 86),Z2360,Z2360⟩,⟨(R (R (R Z3123 u92 92) u108 108) u128 128),Z6075,(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4288 u86 86),Z7195,(R u15 Z763 15)⟩,⟨(R Z1787 u36 36),Z4954,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2534 113),(R (R Z5470 u36 36) u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),Z6234,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,Z6292,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4348,(R Z7236 u92 92),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,Z5011,Z1911,Z1911⟩,⟨(R u113 Z2575 113),Z5604,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z247,Z3684,(R Z6566 u34 34),Z247⟩,⟨Z1086,(R Z4617 u102 102),Z7602,Z1086⟩,⟨Z2083,Z5144,Z2083,Z2083⟩,⟨Z2778,(R (R Z5764 u36 36) u100 100),Z2778,Z2778⟩⟩,⟨⟨(R Z484 u26 26),Z3854,Z6900,(R Z484 u26 26)⟩,⟨(R u90 Z1333 90),Z4773,Z7730,(R u90 Z1333 90)⟩,⟨(R u44 Z2246 44),(R (R (R Z5268 u36 36) u100 100) u102 102),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2994,Z5843,Z2994,Z2994⟩⟩,⟨⟨Z704,Z4114,Z7099,Z704⟩,⟨Z1529,Z4881,Z1529,Z1529⟩,⟨Z2387,(R Z5391 u86 86),Z2387,Z2387⟩,⟨Z3195,Z6128,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3491,Z6436,(R u68 (R u65 Z65 65) 68)⟩,⟨Z922,(R Z4478 u102 102),Z7274,Z922⟩,⟨Z1940,Z5030,Z1940,Z1940⟩,⟨(R u113 Z2636 113),Z5661,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3726,Z6603,(R (R Z298 u86 86) u102 102)⟩,⟨Z1168,Z4684,Z7631,Z1168⟩,⟨Z2125,(R Z5164 u102 102),Z2125,Z2125⟩,⟨(R u127 Z2840 127),(R (R Z5780 u36 36) u100 100),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z512,Z3978,Z6944,Z512⟩,⟨Z1382,(R Z4796 u86 86),(R Z7757 u34 34),Z1382⟩,⟨Z2304,(R Z5319 u86 86),Z2304,Z2304⟩,⟨Z3018,Z5867,Z3018,Z3018⟩⟩,⟨⟨Z722,Z4172,Z7120,Z722⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4903,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5412 u86 86),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3222,Z6164,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3557,(R Z6494 u34 34),(R u65 Z126 65)⟩,⟨(R u24 Z977 24),Z4538,Z7351,(R u24 Z977 24)⟩,⟨Z2016,Z5050,Z2016,Z2016⟩,⟨(R Z2694 u100 100),(R Z5717 u102 102),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u79 Z344 79),Z3758,Z6644,(R u79 Z344 79)⟩,⟨(R u24 Z1191 24),Z4724,(R Z7654 u92 92),(R u24 Z1191 24)⟩,⟨Z2155,(R Z5195 u86 86),Z2155,Z2155⟩,⟨Z2886,(R Z5800 u102 102),Z2886,Z2886⟩⟩,⟨⟨(R u68 Z593 68),Z4024,(R Z6993 u34 34),(R u68 Z593 68)⟩,⟨Z1414,Z4835,Z1414,Z1414⟩,⟨Z2347,(R (R Z5354 u86 86) u102 102),Z2347,Z2347⟩,⟨Z3075,Z6042,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z750 79),(R Z4270 u86 86),Z7169,(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4940 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),Z5457,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),Z6204,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u100 100),Z3619,(R Z6538 u34 34),(R (R u68 Z192 68) u100 100)⟩,⟨Z1065,(R (R Z4576 u36 36) u100 100),Z7466,Z1065⟩,⟨Z2046,(R Z5085 u86 86),Z2046,Z2046⟩,⟨(R u113 Z2739 113),Z5748,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3797,Z6699,(R u1 Z415 1)⟩,⟨(R Z1260 u26 26),Z4748,(R Z7686 u92 92),(R Z1260 u26 26)⟩,⟨Z2189,Z5218,Z2189,Z2189⟩,⟨(R u113 Z2947 113),Z5817,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z669,Z4076,Z7032,Z669⟩,⟨Z1495,Z4858,Z1495,Z1495⟩,⟨Z2364,(R (R (R Z5374 u36 36) u86 86) u100 100),Z2364,Z2364⟩,⟨(R u63 Z3140 63),Z6087,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4300 u86 86),(R Z7217 u34 34),(R u15 Z767 15)⟩,⟨Z1808,Z4958,Z1808,Z1808⟩,⟨(R u113 Z2538 113),(R Z5477 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,(R Z6248 u92 92),Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35631 ok35631)
