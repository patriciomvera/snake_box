import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s17486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981879282807144492) (lf 57349) (lf 57349)) (node (lf 59927477723173) (lf 1044942872669356044) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241869853) (lf 8560181066288524214332) (lf 6241869853) (lf 6241869853)) (lf 3260709)) (node (node (lf 11476885643) (lf 860277697908342792) (lf 11476885643) (lf 11476885643)) (node (lf 3825655849) (lf 8560117993903508357140) (lf 3825655849) (lf 3825655849)) (lf 1908841) (lf 3178857)) (node (node (lf 1220745) (lf 1044909887320064008) (lf 1220745) (lf 1220745)) (node (lf 97926681115941660810297348) (lf 7674737337554715590692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852679219) (lf 138549404860468)) (node (node (lf 1351717) (lf 7748569334452799012872) (lf 1351717) (lf 1351717)) (node (lf 114912858300559) (lf 114362363281476) (lf 114912858300559) (lf 114912858300559)) (lf 141304224719037) (lf 85767544537116))) (node (node (node (lf 1409359877) (lf 95665565270062) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971407) (lf 990907372917112844) (lf 131403384971407) (lf 131403384971407)) (node (lf 2105553) (lf 936856481880997956) (lf 2105553) (lf 2105553)) (lf 3424567)) (node (node (lf 9731956875) (lf 860277698713649172) (lf 9731956875) (lf 9731956875)) (node (lf 103916399583387) (lf 9002920916466635718676) (lf 103916399583387) (lf 103916399583387)) (lf 7315742795) (lf 3277175)) (node (node (lf 14698111123) (lf 6567779555349635563528) (lf 14698111123) (lf 14698111123)) (node (lf 57729796874311) (lf 97867675353126) (lf 57729796874311) (lf 57729796874311)) (lf 66528305913909) (lf 6420223621556246741008)) (node (node (lf 8486322024707362447522) (lf 846758097832804364) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7583965257) (lf 115462680232016) (lf 7583965257) (lf 7583965257)) (lf 2105583) (lf 774711500521963560))) (node (node (node (lf 1105927) (lf 113257751363636) (lf 1105927) (lf 1105927)) (node (lf 31339638579237) (lf 8560027921910960783380) (lf 31339638579237) (lf 31339638579237)) (node (lf 1876069) (lf 936859780415881290) (lf 1876069) (lf 1876069)) (lf 3342663)) (node (node (lf 13959831694) (lf 12819333180) (lf 13959831694) (lf 13959831694)) (node (lf 4094074909) (lf 93469494558756) (lf 4094074909) (lf 4094074909)) (lf 8389500973) (lf 774708755769425936)) (node (node (lf 121506572230805) (lf 108860778528776) (lf 121506572230805) (lf 121506572230805)) (node (lf 1053955576127045770) (lf 6936777505910978658346) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16577880247) (lf 783705505637187600)) (node (node (lf 92919941079177) (lf 1044925280483049484) (lf 92919941079177) (lf 92919941079177)) (node (lf 133055068520594) (lf 7748524321546269409330) (lf 133055068520594) (lf 133055068520594)) (lf 17249050865) (lf 927833887450136616))) (node (node (node (lf 9740205138888510980100) (lf 131948912214088) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1499191) (lf 114359142055956) (lf 1499191) (lf 1499191)) (lf 15369543845) (lf 3195219)) (node (node (lf 46732801187861) (lf 108864469827654) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564847) (lf 134151425392676) (lf 1564847) (lf 1564847)) (lf 1974385) (lf 783720904101576748)) (node (node (lf 1564827) (lf 7305757404690416893960) (lf 1564827) (lf 1564827)) (node (lf 6241787917) (lf 108863999754296) (lf 6241787917) (lf 6241787917)) (lf 16980599019) (lf 756690504942682140)) (node (node (lf 96218878664843) (lf 15570108428) (lf 96218878664843) (lf 96218878664843)) (node (lf 104576584825608357357961290) (lf 8117450199120411656248) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3408145) (lf 1080956277599633448)))) (node (node (node (node (lf 1138821) (lf 981879282807242796) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856010252) (lf 1044943972181000204) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 68725718556701) (lf 8560280145480326545468) (lf 68725718556701) (lf 68725718556701)) (lf 3326247)) (node (node (lf 1946263563) (lf 909832137216704520) (lf 1946263563) (lf 1946263563)) (node (lf 8120639541) (lf 9002857866071852417044) (lf 8120639541) (lf 8120639541)) (lf 62129453998121) (lf 3285391)) (node (node (lf 1269787) (lf 6124985639985762959368) (lf 1269787) (lf 1269787)) (node (lf 125357547602052) (lf 9002902910864219226148) (lf 125357547602052) (lf 125357547602052)) (lf 16846332147) (lf 1135007172595253302)) (node (node (lf 95119098552453) (lf 8117513223126915891208) (lf 95119098552453) (lf 95119098552453)) (node (lf 131405532717255) (lf 13154222148) (lf 131405532717255) (lf 131405532717255)) (lf 9445872513900345000124) (lf 85767544700956))) (node (node (node (lf 2483134469) (lf 95665565368366) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664227982) (lf 1098999263142838284) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1892581) (lf 1044942872938086468) (lf 1892581) (lf 1892581)) (lf 3408193)) (node (node (lf 11745222795) (lf 882810541331480612) (lf 11745222795) (lf 11745222795)) (node (lf 7010609527555859234970) (lf 8560280123490093989908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16040943787) (lf 3539321)) (node (node (lf 8043618171440365453450) (lf 8117306057544056471560) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 44535120437257) (lf 108862791794726) (lf 44535120437257) (lf 44535120437257)) (lf 112434676543674628493180980) (lf 756683907872915472)) (node (node (lf 1384489) (lf 1044916484389896204) (lf 1384489) (lf 1384489)) (node (lf 16174948559) (lf 134154378182736) (lf 16174948559) (lf 16174948559)) (lf 2056383) (lf 783718699776720936))) (node (node (node (lf 10134560903) (lf 119854821228596) (lf 10134560903) (lf 10134560903)) (node (lf 33538661834773) (lf 8560036929110215540756) (lf 33538661834773) (lf 33538661834773)) (node (lf 7047258149) (lf 990906274479308880) (lf 7047258149) (lf 7047258149)) (lf 3490121)) (node (node (lf 5570207763) (lf 13557555274) (lf 5570207763) (lf 5570207763)) (node (lf 8389107741) (lf 7305676355290286866468) (lf 8389107741) (lf 8389107741)) (lf 7449960527) (lf 1080953530431176720)) (node (node (lf 120956816408724) (lf 9127690248) (lf 120956816408724) (lf 120956816408724)) (node (lf 7315529803) (lf 891806191956049962) (lf 7315529803) (lf 7315529803)) (lf 13872528070710259515496) (lf 79172890689552)) (node (node (lf 128104447402121) (lf 1098969576328445964) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327135158341) (lf 7748569357542543196210) (lf 64327135158341) (lf 64327135158341)) (lf 3187075) (lf 92367030386728))) (node (node (node (lf 9740205152083120300036) (lf 1135026961187029064) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 65424633258023) (lf 9932996628) (lf 65424633258023) (lf 65424633258023)) (lf 7047274535) (lf 3424599)) (node (node (lf 83418980840616371454885892) (lf 120959097733212) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 175930450870304) (lf 7674647265562168016932) (lf 175930450870304) (lf 175930450870304)) (lf 13577380161132323242064) (lf 927836092177694764)) (node (node (lf 104463940632718) (lf 7453367386077380771848) (lf 104463940632718) (lf 104463940632718)) (node (lf 7315431437) (lf 127555697705016) (lf 7315431437) (lf 7315431437)) (lf 16846315707) (lf 9297915703657241051164)) (node (node (lf 8633913991695816810658) (lf 1098976173398310924) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 138003542139091) (lf 8560181064089500958776) (lf 138003542139091) (lf 138003542139091)) (lf 3178773) (lf 783720897994670124)))) (node (node (node (node (lf 1204359) (lf 8855419034664868462636) (lf 1204359) (lf 1204359)) (node (lf 11611226276) (lf 990902974870536204) (lf 11611226276) (lf 11611226276)) (node (lf 139103053766813) (lf 7674737355146901635140) (lf 139103053766813) (lf 139103053766813)) (lf 3375405)) (node (node (lf 3020038157) (lf 1564684) (lf 3020038157) (lf 3020038157)) (node (lf 1531963) (lf 882786898073387028) (lf 1531963) (lf 1531963)) (lf 108807751456828358694338600) (lf 3457393)) (node (node (lf 6107127827) (lf 6789068426640514777096) (lf 6107127827) (lf 6107127827)) (node (lf 98531217785703672605851654) (lf 9002920925262728740900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577880243) (lf 10939727944)) (node (node (lf 8412490009117514285188) (lf 9003001974662858768392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1071971074416623758) (lf 127556637229126) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1056891) (lf 85769960620060))) (node (node (node (lf 4630814725) (lf 100063611633716) (lf 4630814725) (lf 4630814725)) (node (lf 92487031301390908245950482) (lf 6272631656766815633428) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1876131) (lf 7748569368537659473990) (lf 1876131) (lf 1876131)) (lf 3522881)) (node (node (lf 1187857) (lf 105014367191076) (lf 1187857) (lf 1187857)) (node (lf 9224227823600260169882) (lf 9003056024455457079316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1126030764498567338) (lf 3416479)) (node (node (lf 51131384569877) (lf 91268592222216) (lf 51131384569877) (lf 51131384569877)) (node (lf 12101532530700077006856) (lf 134151559610406) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 16443654372) (lf 756683910288834576)) (node (node (lf 31338833174537) (lf 765702099425329164) (lf 31338833174537) (lf 31338833174537)) (node (lf 131955422773392) (lf 14764834908) (lf 131955422773392) (lf 131955422773392)) (lf 1153058960071049406) (lf 92363808997416))) (node (node (node (lf 13355835527) (lf 100063611781174) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412501) (lf 765693307761541140) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852564549) (lf 1099005860212736104) (lf 7852564549) (lf 7852564549)) (lf 3490125)) (node (node (lf 12013707411) (lf 1564780) (lf 12013707411) (lf 12013707411)) (node (lf 139100906021021) (lf 101166076067876) (lf 139100906021021) (lf 139100906021021)) (lf 16175194319) (lf 837759151358033948)) (node (node (lf 270363) (lf 8117369107938839773192) (lf 270363) (lf 270363)) (node (lf 5033730061) (lf 101167015591986) (lf 5033730061) (lf 5033730061)) (lf 13872528070710125199416) (lf 79170609152016)) (node (node (lf 1044936279962468516) (lf 1098971775351734284) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 51132995510293) (lf 1098976173398786098) (lf 51132995510293) (lf 51132995510293)) (lf 3293443) (lf 92364748783656))) (node (node (node (lf 92918464454789) (lf 1080977167783460942) (lf 92918464454789) (lf 92918464454789)) (node (lf 135802102669491) (lf 7674647256766074994708) (lf 135802102669491) (lf 135802102669491)) (lf 16577798375) (lf 3490139)) (node (node (lf 1237015) (lf 666607512983797768) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 9002812838871671652388) (lf 614467) (lf 614467)) (lf 141303419314385) (lf 1080958479508570156)) (node (node (lf 303139) (lf 9002893888271801679880) (lf 303139) (lf 303139)) (node (lf 12249124504285399777292) (lf 108864268189756) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 2072701) (lf 774704903586414620)) (node (node (lf 1417261) (lf 990893079265738764) (lf 1417261) (lf 1417261)) (node (lf 1126020867820241098) (lf 9002956965054864048184) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3326229) (lf 94563637559340)))) (node (node (node (node (lf 1335443) (lf 95663149187118) (lf 1335443) (lf 1335443)) (node (lf 25841409253391) (lf 990906273405468684) (lf 25841409253391) (lf 25841409253391)) (node (lf 778327) (lf 8560199085085080240196) (lf 778327) (lf 778327)) (lf 3506479)) (node (node (lf 1140973575) (lf 120959097602060) (lf 1140973575) (lf 1140973575)) (node (lf 11585104750433446215706) (lf 8560181044298291658772) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 1080992019110461608) (lf 3178869)) (node (node (lf 10537361547) (lf 666607518889443336) (lf 10537361547) (lf 10537361547)) (node (lf 126457193447558) (lf 9003056033251550101540) (lf 126457193447558) (lf 126457193447558)) (lf 2007157) (lf 6346382602065745772560)) (node (node (lf 30239724216359) (lf 738671705165299724) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965263) (lf 120959835799626) (lf 7583965263) (lf 7583965263)) (lf 974959) (lf 6420241649148895789096))) (node (node (node (lf 11074183301) (lf 5637734452) (lf 11074183301) (lf 11074183301)) (node (lf 1089973376620322978) (lf 7305649324896429572116) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1990891) (lf 9003002008747719229510) (lf 1990891) (lf 1990891)) (lf 3342661)) (node (node (lf 10035389081661512712200) (lf 882810541734133802) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 4094124061) (lf 6936723459416915230756) (lf 4094124061) (lf 4094124061)) (lf 8389533805) (lf 3473791)) (node (node (lf 85837127663781805736280076) (lf 9002776794681489833992) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 6107521035) (lf 1098969576329019430) (lf 6107521035) (lf 6107521035)) (lf 8121147479) (lf 7600833256674315042832)) (node (node (lf 57728185999397) (lf 846766893925957644) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020455122562727954) (lf 16375513196) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1056893) (lf 819747495990444072))) (node (node (node (lf 7305658333200028598407) (lf 1080966172667183162) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538661720085) (lf 103364025614356) (lf 33538661720085) (lf 33538661720085)) (lf 15638241477) (lf 3457359)) (node (node (lf 14161240211) (lf 936856487451033668) (lf 14161240211) (lf 14161240211)) (node (lf 138551150198940) (lf 114360215797796) (lf 138551150198940) (lf 138551150198940)) (lf 16040911055) (lf 92369916067880)) (node (node (lf 188431) (lf 7305739390291907379208) (lf 188431) (lf 188431)) (node (lf 6241787973) (lf 127555295051826) (lf 6241787973) (lf 6241787973)) (lf 8389615707) (lf 1080943082922999824)) (node (node (lf 1400875) (lf 13288128524) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672278) (lf 7305793459875714990136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211529) (lf 1134999473396285480))) (node (node (node (lf 2885787659) (lf 1135039055815114836) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651826838) (lf 9002812830075578630164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040911015) (lf 3195235)) (node (node (lf 1237141) (lf 882780298318807048) (lf 1237141) (lf 1237141)) (node (lf 1663171) (lf 828752498637864996) (lf 1663171) (lf 1663171)) (lf 140753663541456) (lf 8053489699)) (node (node (lf 1351843) (lf 9002902895471056437256) (lf 1351843) (lf 1351843)) (node (lf 100948774286038799349235726) (lf 12617351228) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 114852675792889672121417788) (lf 783712101901647900)) (node (node (lf 33538124898317) (lf 1098981670956531724) (lf 33538124898317) (lf 33538124898317)) (node (lf 1810525) (lf 7305793462074738245692) (lf 1810525) (lf 1810525)) (lf 3359007) (lf 819749695013699628))))) (node (node (node (node (node (lf 155655) (lf 1080958476085690412) (lf 155655) (lf 155655)) (node (lf 59926403915789) (lf 107759387836428) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725718605853) (lf 9002902924058358759484) (lf 68725718605853) (lf 68725718605853)) (lf 3309861)) (node (node (lf 13624369291) (lf 860280996443275272) (lf 13624369291) (lf 13624369291)) (node (lf 8120639543) (lf 9002839851673342902292) (lf 8120639543) (lf 8120639543)) (lf 66527500754985) (lf 3211625)) (node (node (lf 1515669) (lf 74774038544392) (lf 1515669) (lf 1515669)) (node (lf 15302435010) (lf 8117459195324550135844) (lf 15302435010) (lf 15302435010)) (lf 7986896979) (lf 100066497577014)) (node (node (lf 88255274378863047984037892) (lf 8560226073697495678984) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131405666967751) (lf 115461874925636) (lf 131405666967751) (lf 131405666967751)) (lf 139104664395965) (lf 85769960456220))) (node (node (node (lf 2483101701) (lf 927837186387722286) (lf 2483101701) (lf 2483101701)) (node (lf 855780147877691534) (lf 1044950569250865164) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 17181671632) (lf 9002947964452679057476) (lf 17181671632) (lf 17181671632)) (lf 3359035)) (node (node (lf 9731956871) (lf 12819005460) (lf 9731956871) (lf 9731956871)) (node (lf 138001394393259) (lf 8560226080294565445652) (lf 138001394393259) (lf 138001394393259)) (lf 7315742763) (lf 3424633)) (node (node (lf 12550627467) (lf 6936714436824497684488) (lf 12550627467) (lf 12550627467)) (node (lf 44535120453641) (lf 101166210285606) (lf 44535120453641) (lf 44535120453641)) (lf 68727329169461) (lf 756683905725431824)) (node (node (lf 8486285992611741450374) (lf 882786895388639244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416017) (lf 120960238452816) (lf 5436416017) (lf 5436416017)) (lf 2105535) (lf 774711500656181288))) (node (node (node (lf 2617319431) (lf 131948912214068) (lf 2617319431) (lf 2617319431)) (node (lf 31339638579221) (lf 738671709997269012) (lf 31339638579221) (lf 31339638579221)) (node (lf 7315726437) (lf 8560280153176907939914) (lf 7315726437) (lf 7315726437)) (lf 3375433)) (node (node (lf 114358941237384) (lf 12617244732) (lf 114358941237384) (lf 114358941237384)) (node (lf 8389107765) (lf 6567806592340562624548) (lf 8389107765) (lf 8389107765)) (lf 1957999) (lf 819744752043212816)) (node (node (lf 121508719730843) (lf 114358336749576) (lf 121508719730843) (lf 121508719730843)) (node (lf 1053962173196812426) (lf 9002812842170206535722) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577781943) (lf 819734300642934800)) (node (node (lf 128104447402149) (lf 90167201529868) (lf 128104447402149) (lf 128104447402149)) (node (lf 1089990970752647314) (lf 9002902918560800620594) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2105597) (lf 92364614467624))) (node (node (node (lf 79791760605864921497911300) (lf 8053751880) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339772796967) (lf 115458653700116) (lf 31339772796967) (lf 31339772796967)) (lf 1892455) (lf 3277139)) (node (node (lf 10182836931262867980292) (lf 111063493083210) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 175925887434784) (lf 6936777502612443775012) (lf 175925887434784) (lf 175925887434784)) (lf 62129722695761) (lf 94568939159596)) (node (node (lf 1237135) (lf 8560136001704948105224) (lf 1237135) (lf 1237135)) (node (lf 7315529741) (lf 111063023042616) (lf 7315529741) (lf 7315529741)) (lf 16980599003) (lf 8043537106642709839900)) (node (node (lf 129204361732267) (lf 884748) (lf 129204361732267) (lf 129204361732267)) (node (lf 104576584825608357357961242) (lf 8560172056890246201400) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3457297) (lf 9298239969427482083368)))) (node (node (node (node (lf 1204357) (lf 1080958476085788716) (lf 1204357) (lf 1204357)) (node (lf 103915460059301) (lf 108858899480588) (lf 103915460059301) (lf 103915460059301)) (node (lf 8389369885) (lf 1044938474891575356) (lf 8389369885) (lf 8389369885)) (lf 3162411)) (node (node (lf 1140957189) (lf 105012488142856) (lf 1140957189) (lf 1140957189)) (node (lf 8120639529) (lf 7674728321559367811092) (lf 8120639529) (lf 8120639529)) (lf 66527500509225) (lf 3375473)) (node (node (lf 1946378251) (lf 6272559592575707807752) (lf 1946378251) (lf 1946378251)) (node (lf 1630279) (lf 8117477209723059650596) (lf 1630279) (lf 1630279)) (lf 16443662547) (lf 102265521111098)) (node (node (lf 125905692598437) (lf 8560235080896750436360) (lf 125905692598437) (lf 125905692598437)) (node (lf 113813078204559) (lf 134153572876356) (lf 113813078204559) (lf 113813078204559)) (lf 1153060609606779068) (lf 85767678918684))) (node (node (node (lf 4630618117) (lf 1135002771931168814) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959233624260750) (lf 127550597431308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1925349) (lf 9003056050843736145988) (lf 1925349) (lf 1925349)) (lf 3440961)) (node (node (lf 11745222791) (lf 891817740586237988) (lf 11745222791) (lf 11745222791)) (node (lf 9224227824150620029098) (lf 990873289130475540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16846250187) (lf 3187075)) (node (node (lf 1286173) (lf 8560027915313891016712) (lf 1286173) (lf 1286173)) (node (lf 57729259970569) (lf 114360350015526) (lf 57729259970569) (lf 57729259970569)) (lf 112434676557187076642734132) (lf 756683908007133200)) (node (node (lf 31338833174565) (lf 81371108376588) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027448465) (lf 120960372670546) (lf 14027448465) (lf 14027448465)) (lf 2023663) (lf 783718702192640040))) (node (node (node (lf 11208302727) (lf 131949449314356) (lf 11208302727) (lf 11208302727)) (node (lf 64325524299827) (lf 6567806583544469602324) (lf 64325524299827) (lf 64325524299827)) (node (lf 7852630117) (lf 1044949470007853136) (lf 7852630117) (lf 7852630117)) (lf 3162443)) (node (node (lf 5570453523) (lf 14094426194) (lf 5570453523) (lf 5570453523)) (node (lf 68723570745373) (lf 8560054952304818077732) (lf 68723570745373) (lf 68723570745373)) (lf 7449731119) (lf 89619862323216)) (node (node (lf 990895282651873428) (lf 134149546344456) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5436432397) (lf 9002902914162754109482) (lf 5436432397) (lf 5436432397)) (lf 13872528070710259515448) (lf 819734305072136208)) (node (node (lf 101716168319113) (lf 11408850956) (lf 101716168319113) (lf 101716168319113)) (node (lf 46734814781461) (lf 9002947954557074407474) (lf 46734814781461) (lf 46734814781461)) (lf 3195139) (lf 1134999473396187176))) (node (node (node (lf 9731907719) (lf 131949449314376) (lf 9731907719) (lf 9731907719)) (node (lf 11437512781245968695318) (lf 134150351650836) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 7449927751) (lf 3490135)) (node (node (lf 10537312403) (lf 1098999268176199772) (lf 10537312403) (lf 10537312403)) (node (lf 175930450837536) (lf 7748434241857140441124) (lf 175930450837536) (lf 175930450837536)) (lf 13577380161132323209296) (lf 94568939421740)) (node (node (lf 2214830097) (lf 7674728314962298044424) (lf 2214830097) (lf 2214830097)) (node (lf 7315628045) (lf 12348915768) (lf 7315628045) (lf 7315628045)) (lf 16846250171) (lf 774704901304713244)) (node (node (lf 8633859947400709554314) (lf 882806686598234124) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510733439131) (lf 9002902921859335503928) (lf 121510733439131) (lf 121510733439131)) (lf 3195157) (lf 819749693805723692)))) (node (node (node (node (lf 1335431) (lf 1080958476622889004) (lf 1335431) (lf 1335431)) (node (lf 12617883818) (lf 1044946171204288524) (lf 12617883818) (lf 12617883818)) (node (lf 16980353181) (lf 8560181070686570725444) (lf 16980353181) (lf 16980353181)) (lf 3391789)) (node (node (lf 3020136461) (lf 107764957872140) (lf 3020136461) (lf 3020136461)) (node (lf 32439015923739) (lf 7453376399873705295892) (lf 32439015923739) (lf 32439015923739)) (lf 132506789404841) (lf 3482023)) (node (node (lf 6107127819) (lf 6936642379230459625480) (lf 6107127819) (lf 6107127819)) (node (lf 126457663250626) (lf 9002947946860493013028) (lf 126457663250626) (lf 126457663250626)) (lf 16846315731) (lf 1135026963804553306)) (node (node (lf 1026913085091496068) (lf 1044909887589253128) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1071970524325265550) (lf 13288439878) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1056887) (lf 1134992876326420508))) (node (node (node (lf 10000343173) (lf 102262634922036) (lf 10000343173) (lf 10000343173)) (node (lf 92487031319405306755432466) (lf 90169885884436) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1925351) (lf 8560226107782356140102) (lf 1925351) (lf 1925351)) (lf 3547567)) (node (node (lf 82209907356971112272592904) (lf 12819152934) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1548349) (lf 1098959680724369428) (lf 1548349) (lf 1548349)) (lf 7584194667) (lf 3506557)) (node (node (lf 51131384569869) (lf 9002758780282980319240) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663051) (lf 6936804525309719674918) (lf 1663051) (lf 1663051)) (lf 138554908754148) (lf 9297915697060171284496)) (node (node (lf 57728185999399) (lf 11006148620) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728595) (lf 134155183489116) (lf 1728595) (lf 1728595)) (lf 2105473) (lf 92364614303784))) (node (node (node (lf 11208417415) (lf 1080963973643927606) (lf 11208417415) (lf 11208417415)) (node (lf 31339638464533) (lf 9002776801278559600660) (lf 31339638464533) (lf 31339638464533)) (lf 7852564517) (lf 3359055)) (node (node (lf 14161191059) (lf 16376127604) (lf 14161191059) (lf 14161191059)) (node (lf 139100905906333) (lf 103365099356196) (lf 139100905906333) (lf 139100905906333)) (lf 16175194287) (lf 1134996726765027356)) (node (node (lf 270359) (lf 9002812823478508863496) (lf 270359) (lf 270359)) (node (lf 7315628107) (lf 103366038880306) (lf 7315628107) (lf 7315628107)) (lf 2056315) (lf 981863889644355600)) (node (node (lf 1044928033423917192) (lf 12348489740) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327672045589) (lf 7231970454783723536440) (lf 64327672045589) (lf 64327672045589)) (lf 3326211) (lf 981877083783987240))) (node (node (node (lf 11342520453) (lf 131948912230484) (lf 11342520453) (lf 11342520453)) (node (lf 135802102669479) (lf 8117369114535909539860) (lf 135802102669479) (lf 135802102669479)) (lf 15638257863) (lf 3318163)) (node (node (lf 5838921751) (lf 738665108095467528) (lf 5838921751) (lf 5838921751)) (node (lf 680003) (lf 6936804524210208047140) (lf 680003) (lf 680003)) (lf 1153054011731804368) (lf 94568939716652)) (node (node (lf 319523) (lf 7674737322161552801800) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 111063291478076) (lf 1695823) (lf 1695823)) (lf 68727329366109) (lf 8855211860285916020764)) (node (node (lf 33538124898341) (lf 101162317971468) (lf 33538124898341) (lf 33538124898341)) (node (lf 1126020867820241050) (lf 990893080339775544) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3391773) (lf 1080958476085526572)))) (node (node (node (node (lf 7158066364012550996100) (lf 95665565106222) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 1044949469739221004) (lf 61026049810471) (lf 61026049810471)) (node (lf 778319) (lf 909834884116725828) (lf 778319) (lf 778319)) (lf 3522863)) (node (node (lf 3154255887) (lf 127556167467020) (lf 3154255887) (lf 3154255887)) (node (lf 103916399648939) (lf 891794097328144404) (lf 103916399648939) (lf 103916399648939)) (lf 128108541542568) (lf 3277173)) (node (node (lf 12550643867) (lf 9002677715489687502856) (lf 12550643867) (lf 12550643867)) (node (lf 44535120453701) (lf 1098968476817391652) (lf 44535120453701) (lf 44535120453701)) (lf 66528306159701) (lf 702640711539064848)) (node (node (lf 88859811120682653817520134) (lf 765693303332175884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465169) (lf 127556905664586) (lf 5436465169) (lf 5436465169)) (lf 14093889000144529899614) (lf 774711498374479912))) (node (node (node (lf 13221666949) (lf 131948912115764) (lf 13221666949) (lf 13221666949)) (node (lf 1089971177395601554) (lf 7453223277486374420500) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1925283) (lf 1044943972449714246) (lf 1925283) (lf 1925283)) (lf 3162439)) (node (node (lf 114908697059465) (lf 105014769844266) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389107771) (lf 7453232293481722200100) (lf 8389107771) (lf 8389107771)) (lf 68727060930605) (lf 3506559)) (node (node (lf 85837127663780156267462668) (lf 101164197019656) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99740291233317385788735498) (lf 103365502009386) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8121147447) (lf 8855211853688846254096)) (node (node (lf 57727112224777) (lf 882795691481792524) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605361344659) (lf 6936804531906789441586) (lf 133605361344659) (lf 133605361344659)) (lf 8658034801) (lf 819747496795750440))) (node (node (node (lf 1122313) (lf 113255335444552) (lf 1122313) (lf 1122313)) (node (lf 64325524299813) (lf 107762072190996) (lf 64325524299813) (lf 64325524299813)) (lf 15638241445) (lf 3490127)) (node (node (lf 14161436819) (lf 1044942878508122180) (lf 14161436819) (lf 14161436819)) (node (lf 138551150084252) (lf 120957285662756) (lf 138551150084252) (lf 138551150084252)) (lf 16040911023) (lf 92369916166184)) (node (node (lf 10551960966120767406094) (lf 8560117987306438590472) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 7315529797) (lf 11946262578) (lf 7315529797) (lf 7315529797)) (lf 8389615675) (lf 756690502795198492)) (node (node (lf 32438747504683) (lf 13556596748) (lf 32438747504683) (lf 32438747504683)) (node (lf 12618104422856248573974) (lf 7453367412465659838520) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3293449) (lf 1080956277062549544))) (node (node (node (lf 5033271307) (lf 138546787582038) (lf 5033271307) (lf 5033271307)) (node (lf 9076653868811560468630) (lf 6936804515414115024916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16577781959) (lf 3260771)) (node (node (lf 1237129) (lf 891787497707765768) (lf 1237129) (lf 1237129)) (node (lf 1728707) (lf 8560136017098110894116) (lf 1728707) (lf 1728707)) (lf 1153054011731804368) (lf 10939727924)) (node (node (lf 1368227) (lf 8560199052099731406856) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 134153036005436) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 114852565098911132447113276) (lf 783712102706954268)) (node (node (lf 59927477723179) (lf 909834881834975244) (lf 59927477723179) (lf 59927477723179)) (node (lf 6241869909) (lf 7453367414664683094076) (lf 6241869909) (lf 6241869909)) (lf 3490079) (lf 819749698234925100))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94566053642284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723149) (lf 1098986069003108364) (lf 59927477723149) (lf 59927477723149)) (node (lf 8389369941) (lf 8117477222917199183932) (lf 8389369941) (lf 8389369941)) (lf 3326245)) (node (node (lf 13624500363) (lf 12818907144) (lf 13624500363) (lf 13624500363)) (node (lf 66524279136297) (lf 8560136008302017871892) (lf 66524279136297) (lf 66524279136297)) (lf 66528037642313) (lf 3309929)) (node (node (lf 1515657) (lf 1098953083653816328) (lf 1515657) (lf 1515657)) (node (lf 13222035588) (lf 8560181053094384680996) (lf 13222035588) (lf 13222035588)) (lf 7718199347) (lf 1080963977066709046)) (node (node (lf 88255274414891845003001860) (lf 936823496532164616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912858267791) (lf 120959433146436) (lf 114912858267791) (lf 114912858267791)) (lf 1153060609606975708) (lf 1134992876326256668))) (node (node (node (lf 4630585349) (lf 95663283666990) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260774) (lf 1044956066809085964) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 942181) (lf 8560280149878373056580) (lf 942181) (lf 942181)) (lf 3350935)) (node (node (lf 11745239183) (lf 860280998322323492) (lf 11745239183) (lf 11745239183)) (node (lf 102816351084699) (lf 936830093601931284) (lf 102816351084699) (lf 102816351084699)) (lf 7181262891) (lf 3449251)) (node (node (lf 14698111115) (lf 7453223270889304653832) (lf 14698111115) (lf 14698111115)) (node (lf 57729259986953) (lf 103365233573926) (lf 57729259986953) (lf 57729259986953)) (lf 112434676557187077582258228) (lf 756683907067609104)) (node (node (lf 8486322021408760414342) (lf 891794094777597964) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7583965201) (lf 127557308317776) (lf 7583965201) (lf 7583965201)) (lf 2056439) (lf 8855211866882985787432))) (node (node (node (lf 4764803079) (lf 8053751860) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864371) (lf 9002749779680795328532) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852597349) (lf 1044946171472969802) (lf 7852597349) (lf 7852597349)) (lf 3408201)) (node (node (lf 13959831688) (lf 13154902084) (lf 13959831688) (lf 13959831688)) (node (lf 4094009373) (lf 6789167521225479897124) (lf 4094009373) (lf 4094009373)) (lf 7584211023) (lf 837759150552727568)) (node (node (lf 121508719730837) (lf 120955406614536) (lf 121508719730837) (lf 121508719730837)) (node (lf 8634058124478159274122) (lf 6936804527508742930474) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 135805928259766) (lf 79169669464080)) (node (node (lf 101716168335497) (lf 1098968476816801804) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327672045651) (lf 7748542335944778924082) (lf 64327672045651) (lf 64327672045651)) (lf 2105585) (lf 981877083783888936))) (node (node (node (lf 9740205152082650513412) (lf 138546787287112) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 65424767508519) (lf 120956211920916) (lf 65424767508519) (lf 65424767508519)) (lf 7449944167) (lf 3293523)) (node (node (lf 10182981046450943836164) (lf 1098992671106433104) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 175930450870328) (lf 7305712384087305895972) (lf 175930450870328) (lf 175930450870328)) (lf 111225898279995991999184976) (lf 819749701120606252)) (node (node (lf 1564823) (lf 9002857859474782650376) (lf 1564823) (lf 1564823)) (node (lf 7315628101) (lf 114361557975096) (lf 7315628101) (lf 7315628101)) (lf 16980598971) (lf 8855193845887406506012)) (node (node (lf 129205167038635) (lf 16375513100) (lf 129205167038635) (lf 129205167038635)) (node (lf 104576584825608357357895706) (lf 882806689282687032) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3490065) (lf 1134999473396580392)))) (node (node (node (node (lf 1335429) (lf 1135001672419541036) (lf 1335429) (lf 1335429)) (node (lf 103365704237220) (lf 1098987168514752524) (lf 103365704237220) (lf 103365704237220)) (node (lf 16980353243) (lf 9003056046445689634876) (lf 16980353243) (lf 16980353243)) (lf 3309867)) (node (node (lf 24740957921293) (lf 105014366601228) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639145) (lf 7748515297854340235284) (lf 12416639145) (lf 12416639145)) (lf 108807751488355205487820840) (lf 3408241)) (node (node (lf 3959660571) (lf 81372987424776) (lf 3959660571) (lf 3959660571)) (node (lf 47834058006599) (lf 8560199067492894195748) (lf 47834058006599) (lf 47834058006599)) (lf 16443662515) (lf 1135009371618508858)) (node (node (lf 774711505958748292) (lf 9002956938666584981512) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 936862535504150670) (lf 114362497499206) (lf 936862535504150670) (lf 936862535504150670)) (lf 1139548161054572732) (lf 981870486714122268))) (node (node (node (lf 2483200005) (lf 100060390408244) (lf 2483200005) (lf 2483200005)) (node (lf 32439284441139) (lf 1099005860212703244) (lf 32439284441139) (lf 32439284441139)) (node (lf 1990885) (lf 1098986069003436100) (lf 1990885) (lf 1990885)) (lf 3473729)) (node (node (lf 13892968591) (lf 945860936114782244) (lf 13892968591) (lf 13892968591)) (node (lf 9224227824150620029082) (lf 9003001981259928535060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16846250155) (lf 3219847)) (node (node (lf 33537050976269) (lf 738665112927502344) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729796874249) (lf 127554489745446) (lf 57729796874249) (lf 57729796874249)) (lf 138554908754148) (lf 8043537100045640073232)) (node (node (lf 22542605918217) (lf 1098959680723648524) (lf 22542605918217) (lf 22542605918217)) (node (lf 132505178595473) (lf 134154512400466) (lf 132505178595473) (lf 132505178595473)) (lf 2023615) (lf 819747494782468136))) (node (node (node (lf 13355786375) (lf 138546787582004) (lf 13355786375) (lf 13355786375)) (node (lf 29140480991253) (lf 6936741465019331723284) (lf 29140480991253) (lf 29140480991253)) (node (lf 7315693637) (lf 1098992666073202768) (lf 7315693637) (lf 7315693637)) (lf 3375437)) (node (node (lf 10134659219) (lf 14765514844) (lf 10134659219) (lf 10134659219)) (node (lf 103916399599773) (lf 9002776810074652622884) (lf 103916399599773) (lf 103916399599773)) (lf 16175194347) (lf 774708756574732316)) (node (node (lf 120958896808090) (lf 7453286321284087955464) (lf 120958896808090) (lf 120958896808090)) (node (lf 6241738821) (lf 9003056036550084984874) (lf 6241738821) (lf 6241738821)) (lf 13872496543863466164280) (lf 927820693310603280)) (node (node (lf 128104447385737) (lf 846770192460890124) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327135158293) (lf 8560235103986494619698) (lf 64327135158293) (lf 64327135158293)) (lf 3219847) (lf 927833887852838952))) (node (node (node (lf 11342520455) (lf 1135039055815114824) (lf 11342520455) (lf 11342520455)) (node (lf 11437512781245968597014) (lf 6936777493816350752788) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 7986798631) (lf 3359067)) (node (node (lf 10537312389) (lf 127556167499880) (lf 10537312389) (lf 10537312389)) (node (lf 565315) (lf 8560090981101837107236) (lf 565315) (lf 565315)) (lf 13577380161132188991568) (lf 94568939438124)) (node (node (lf 270365) (lf 8560172030501967134728) (lf 270365) (lf 270365)) (node (lf 12249124504285802479684) (lf 134152767569976) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 16846119099) (lf 774704902646890524)) (node (node (lf 8633913990596238000266) (lf 909828284765110284) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510733373595) (lf 909828287046959160) (lf 121510733373595) (lf 121510733373595)) (lf 3277077) (lf 94562832252972)))) (node (node (node (node (lf 1204363) (lf 9298239971626505338924) (lf 1204363) (lf 1204363)) (node (lf 12617883812) (lf 111057922768908) (lf 12617883812) (lf 12617883812)) (node (lf 138553297944732) (lf 9002902928456405270596) (lf 138553297944732) (lf 138553297944732)) (lf 3457325)) (node (node (lf 1171471) (lf 108864469516300) (lf 1171471) (lf 1171471)) (node (lf 67623924949035) (lf 7674737328758622568468) (lf 67623924949035) (lf 67623924949035)) (lf 132506789388457) (lf 3506545)) (node (node (lf 6107389979) (lf 7453151213295266594824) (lf 6107389979) (lf 6107389979)) (node (lf 113263053914246) (lf 990882085223497764) (lf 113263053914246) (lf 113263053914246)) (lf 16846315699) (lf 138549404860536)) (node (node (lf 1026915284114751620) (lf 9003056017858387312648) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712209) (lf 134153707094086) (lf 1712209) (lf 1712209)) (lf 1056879) (lf 1080949679992766492))) (node (node (node (lf 11074084997) (lf 1135009369000722484) (lf 11074084997) (lf 11074084997)) (node (lf 102816619585683) (lf 6567779561946705330196) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990887) (lf 8560235114981610897478) (lf 1990887) (lf 1990887)) (lf 3178821)) (node (node (lf 10035389081661512728588) (lf 12819185706) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 4094124085) (lf 6272640672762163413028) (lf 4094124085) (lf 4094124085)) (lf 8389501035) (lf 3359103)) (node (node (lf 85835946946058649289785356) (lf 93467615510536) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 6107553867) (lf 9002902911963730853926) (lf 6107553867) (lf 6107553867)) (lf 16913440996) (lf 774698304234946576)) (node (node (lf 57727112241161) (lf 801730896981164044) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033618231379) (lf 15570141288) (lf 50033618231379) (lf 50033618231379)) (lf 8658067577) (lf 1080956277062271016))) (node (node (node (lf 13355901063) (lf 100063611879478) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864357) (lf 97866467393556) (lf 64325255864357) (lf 64325255864357)) (lf 6778560549) (lf 3408207)) (node (node (lf 14161207443) (lf 891817741525762098) (lf 14161207443) (lf 14161207443)) (node (lf 103916332482716) (lf 107763145932836) (lf 103916332482716) (lf 103916332482716)) (lf 16040943823) (lf 774711505823563816)) (node (node (lf 270351) (lf 6936804508817045258248) (lf 270351) (lf 270351)) (node (lf 6241738765) (lf 107764085456946) (lf 6241738765) (lf 6241738765)) (lf 8389615731) (lf 1080943082922901520)) (node (node (lf 1044936279962468488) (lf 12616957964) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135043605) (lf 7305757431078695960632) (lf 64327135043605) (lf 64327135043605)) (lf 3350935) (lf 1080956277062533160))) (node (node (node (lf 11342585993) (lf 1080983764853276756) (lf 11342585993) (lf 11342585993)) (node (lf 7010591510958326464662) (lf 8560090972305744085012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15638257831) (lf 3514795)) (node (node (lf 1499287) (lf 765686706262343688) (lf 1499287) (lf 1499287)) (node (lf 1614019) (lf 7453313358275015016484) (lf 1614019) (lf 1614019)) (lf 140753663541480) (lf 1135001675037114412)) (node (node (lf 352291) (lf 7748524298456525225992) (lf 352291) (lf 352291)) (node (lf 44535523139655) (lf 114361826410556) (lf 44535523139655) (lf 44535523139655)) (lf 68727329366077) (lf 774704905868115996)) (node (node (lf 24741897609229) (lf 1098979471933243404) (lf 24741897609229) (lf 24741897609229)) (node (lf 1126020867820175514) (lf 9003056044246666379320) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3473693) (lf 94566053478444)))) (node (node (node (node (lf 1089541) (lf 927837185985019950) (lf 1089541) (lf 1089541)) (node (lf 1360147563759878158) (lf 114356457701388) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1810641) (lf 8117504248913009967172) (lf 1810641) (lf 1810641)) (lf 3162419)) (node (node (lf 5301739535) (lf 12818677772) (lf 5301739535) (lf 5301739535)) (node (lf 103916399648923) (lf 9002902902068126203924) (lf 103916399648923) (lf 103916399648923)) (lf 131957033582760) (lf 3309941)) (node (node (lf 14698127515) (lf 6272631650169745866760) (lf 14698127515) (lf 14698127515)) (node (lf 57729259987013) (lf 93469628776486) (lf 57729259987013) (lf 57729259987013)) (lf 68727597867093) (lf 702640714760290320)) (node (node (lf 100617059377319) (lf 9932275724) (lf 100617059377319) (lf 100617059377319)) (node (lf 62127843434569) (lf 13556875338) (lf 62127843434569) (lf 62127843434569)) (lf 2105595) (lf 774711499716657192))) (node (node (node (lf 13221798021) (lf 8053653556) (lf 13221798021) (lf 13221798021)) (node (lf 1089973376418857106) (lf 7674584206371291693076) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990819) (lf 9003056051943247773766) (lf 1990819) (lf 1990819)) (lf 3211591)) (node (node (lf 9731948680) (lf 12819251250) (lf 9731948680) (lf 9731948680)) (node (lf 68723570860077) (lf 8560036937906308562980) (lf 68723570860077) (lf 68723570860077)) (lf 7584194605) (lf 734172510832263184)) (node (node (lf 85837127663781805736230924) (lf 103363220307976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1053962173398212802) (lf 127554758180906) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 7986667575) (lf 774698308798349328)) (node (node (lf 57728185999369) (lf 891802890870751244) (lf 57728185999369) (lf 57728185999369)) (node (lf 133055538421954) (lf 9002857882564526833714) (lf 133055538421954) (lf 133055538421954)) (lf 1056889) (lf 819747499211669544))) (node (node (node (lf 40133315338245) (lf 113255469662280) (lf 40133315338245) (lf 40133315338245)) (node (lf 64325524299797) (lf 108861583835156) (lf 64325524299797) (lf 64325524299797)) (lf 16443547845) (lf 3539279)) (node (node (lf 7748434236364146507923) (lf 107764958199876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564859) (lf 127554355527716) (lf 1564859) (lf 1564859)) (lf 16040714415) (lf 1080956280485314600)) (node (node (lf 1269911) (lf 9002839845076273135624) (lf 1269911) (lf 1269911)) (node (lf 5436383245) (lf 134152364916786) (lf 5436383245) (lf 5436383245)) (lf 8255135803) (lf 6862945485923151052828)) (node (node (lf 90068884532266470469812234) (lf 13959299084) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1794139) (lf 7674728341350577111096) (lf 1794139) (lf 1794139)) (lf 3326217) (lf 92367030501416))) (node (node (node (lf 11476787339) (lf 1135026961187274842) (lf 11476787339) (lf 11476787339)) (node (lf 1515577) (lf 7231952420594004721684) (lf 1515577) (lf 1515577)) (lf 16577781927) (lf 3309923)) (node (node (lf 1515671) (lf 909801896485683208) (lf 1515671) (lf 1515671)) (node (lf 1613893) (lf 9002857874867945439268) (lf 1613893) (lf 1613893)) (lf 140753663492304) (lf 8053612596)) (node (node (lf 1400995) (lf 909801898767892488) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 108864805060676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 114852675792886373586534460) (lf 837755296490618908)) (node (node (lf 59926403964941) (lf 936856480001851404) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133398294557) (lf 8117450201319434911804) (lf 51133398294557) (lf 51133398294557)) (lf 3178789) (lf 927836086473392172))))) (node (node (node (node (node (lf 1106053) (lf 1135001672419442732) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856059404) (lf 990900775847247884) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6241820701) (lf 8560235109484052758588) (lf 6241820701) (lf 6241820701)) (lf 3211559)) (node (node (lf 1140957195) (lf 891817738707189768) (lf 1140957195) (lf 1140957195)) (node (lf 3825639465) (lf 846758101054357524) (lf 3825639465) (lf 3825639465)) (lf 66528037642281) (lf 3342697)) (node (node (lf 101165137297544) (lf 6051198663690790535176) (lf 101165137297544) (lf 101165137297544)) (node (lf 125357547602052) (lf 891802893421166628) (lf 125357547602052) (lf 125357547602052)) (lf 16577896691) (lf 100066497855542)) (node (node (lf 88255274414894044026257412) (lf 9002947931467330224136) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 131405666967695) (lf 127556503011396) (lf 131405666967695) (lf 131405666967695)) (lf 1153060609606975676) (lf 9297996768450533867548))) (node (node (node (lf 1409392645) (lf 1080959575597416494) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260750) (lf 120953527566348) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 106994141370981130044981282) (lf 990899677409542212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425)) (node (node (lf 13892722831) (lf 12819136548) (lf 13892722831) (lf 13892722831)) (node (lf 138001260109979) (lf 9002947938064399990804) (lf 138001260109979) (lf 138001260109979)) (lf 16040943819) (lf 3506553)) (node (node (lf 14698373275) (lf 7674584199774221926408) (lf 14698373275) (lf 14698373275)) (node (lf 57729796874309) (lf 107763280150566) (lf 57729796874309) (lf 57729796874309)) (lf 112434528969722038816768052) (lf 7600815242275805528080)) (node (node (lf 8486322024707295297670) (lf 909808493555515404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843385361) (lf 13959528528) (lf 62127843385361) (lf 62127843385361)) (lf 2056431) (lf 774711502937882664))) (node (node (node (lf 9597689991) (lf 8053768244) (lf 9597689991) (lf 9597689991)) (node (lf 33538661834789) (lf 91269397528596) (lf 33538661834789) (lf 33538661834789)) (node (lf 7047258181) (lf 8560235120479169036368) (lf 7047258181) (lf 7047258181)) (lf 3424585)) (node (node (lf 3422724115) (lf 13289119814) (lf 3422724115) (lf 3422724115)) (node (lf 8389107757) (lf 6936741473815424745508) (lf 8389107757) (lf 8389107757)) (lf 7584210991) (lf 89619861930000)) (node (node (lf 103364630364308) (lf 127552476479496) (lf 103364630364308) (lf 103364630364308)) (node (lf 5436432453) (lf 9002857878166480322602) (lf 5436432453) (lf 5436432453)) (lf 66528306077753) (lf 79170474770448)) (node (node (lf 128105521160359) (lf 11140382732) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132995624981) (lf 9002920932959310135346) (lf 51132995624981) (lf 51132995624981)) (lf 3162371) (lf 1080956277062434856))) (node (node (node (lf 9740205152083120300038) (lf 131948912230472) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 30239992635415) (lf 127553281785876) (lf 30239992635415) (lf 30239992635415)) (lf 7047274567) (lf 3342675)) (node (node (lf 10182981059645083369476) (lf 115461539594322) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1441222253529727008) (lf 7453286336677250744356) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 13577312605488510992464) (lf 837764099630121004)) (node (node (lf 1564815) (lf 7305793433487435923464) (lf 1564815) (lf 1564815)) (node (lf 6241689613) (lf 120958627840056) (lf 6241689613) (lf 6241689613)) (lf 16846315739) (lf 756690507358601244)) (node (node (lf 6862972516324592599178) (lf 882803388063301644) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510733439179) (lf 9002893914660080746552) (lf 121510733439179) (lf 121510733439179)) (lf 3522833) (lf 783720896652492844)))) (node (node (node (node (lf 1138823) (lf 1080958476085805100) (lf 1138823) (lf 1138823)) (node (lf 103365704237220) (lf 936859778536783884) (lf 103365704237220) (lf 103365704237220)) (node (lf 14832853149) (lf 1098981670956924988) (lf 14832853149) (lf 14832853149)) (lf 3326251)) (node (node (lf 1946296333) (lf 105014769303564) (lf 1946296333) (lf 1946296333)) (node (lf 12416630952) (lf 8117450179329202356244) (lf 12416630952) (lf 12416630952)) (lf 108807456308923179341512744) (lf 3441009)) (node (node (lf 6107144219) (lf 6567707497755597504520) (lf 6107144219) (lf 6107144219)) (node (lf 43435608825863) (lf 909817291930681380) (lf 43435608825863) (lf 43435608825863)) (lf 16577880275) (lf 5637734435)) (node (node (lf 1026915284316102818) (lf 990866692060708872) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1071971074416656526) (lf 120959567364166) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1153060609204125884) (lf 1080949679992668188))) (node (node (node (lf 4630683653) (lf 100061195714612) (lf 4630683653) (lf 4630683653)) (node (lf 32439284424723) (lf 134148204101644) (lf 32439284424723) (lf 32439284424723)) (node (lf 1876163) (lf 9002920943954426413126) (lf 1876163) (lf 1876163)) (lf 3506497)) (node (node (lf 7600842263877932630150) (lf 1044940127917113380) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9224227824150619963546) (lf 1044916484659019796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15772246187) (lf 3391869)) (node (node (lf 51129237020685) (lf 9002749773083725561864) (lf 51129237020685) (lf 51129237020685)) (node (lf 12101532530700077023300) (lf 11140956198) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 16913441010) (lf 8855193839290336739344)) (node (node (lf 57727112241189) (lf 747687700647411724) (lf 57727112241189) (lf 57727112241189)) (node (lf 16174948497) (lf 127558113624156) (lf 16174948497) (lf 16174948497)) (lf 1958079) (lf 837761893560385576))) (node (node (node (lf 11208351879) (lf 100061195862070) (lf 11208351879) (lf 11208351879)) (node (lf 64324987412517) (lf 8560054943508725055508) (lf 64324987412517) (lf 64324987412517)) (node (lf 7315693605) (lf 1044956067077619804) (lf 7315693605) (lf 7315693605)) (lf 3391821)) (node (node (lf 10403094675) (lf 15570821224) (lf 10403094675) (lf 10403094675)) (node (lf 139100906021037) (lf 97867541135396) (lf 139100906021037) (lf 139100906021037)) (lf 16175194343) (lf 89620667072540)) (node (node (lf 120958896808084) (lf 7748434226463977652232) (lf 120958896808084) (lf 120958896808084)) (node (lf 7315480645) (lf 1098971775352274986) (lf 7315480645) (lf 7315480645)) (lf 13872528070710259417144) (lf 79170474934288)) (node (node (lf 828755251310133384) (lf 891806189405683724) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327672045637) (lf 9003056040948131495986) (lf 64327672045637) (lf 64327672045637)) (lf 3285391) (lf 927833890268758056))) (node (node (node (lf 9731907717) (lf 138546787582024) (lf 9731907717) (lf 9731907717)) (node (lf 101717107957927) (lf 7305712375291212873748) (lf 101717107957927) (lf 101717107957927)) (lf 16040927463) (lf 3391835)) (node (node (lf 85771907383428) (lf 134153237332076) (lf 85771907383428) (lf 85771907383428)) (node (lf 581699) (lf 801730900873592868) (lf 581699) (lf 581699)) (lf 132507192074449) (lf 981879287706239020)) (node (node (lf 270353) (lf 882780301003620360) (lf 270353) (lf 270353)) (node (lf 12249052440094292082700) (lf 107764756545596) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 9298289549712696230074) (lf 774704903452196892)) (node (node (lf 8633913991695749628042) (lf 936849882931986444) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138003407790235) (lf 936849884811231288) (lf 138003407790235) (lf 138003407790235)) (lf 3293461) (lf 927836086473228332)))) (node (node (node (node (lf 1335435) (lf 95662343880750) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 945870276460675084) (lf 1433647) (lf 1433647)) (node (lf 778331) (lf 7674755369545411149892) (lf 778331) (lf 778331)) (lf 3359023)) (node (node (lf 1140973579) (lf 111063492804620) (lf 1140973579) (lf 1140973579)) (node (lf 11585104750433446281242) (lf 8117459186528457113620) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 131957033582820) (lf 3539313)) (node (node (lf 10537361555) (lf 8559955857719852957704) (lf 10537361555) (lf 10537361555)) (node (lf 1035941177349128326) (lf 1044925280752042020) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16309182643) (lf 6198808649475800924176)) (node (node (lf 1368103) (lf 1098953083654602760) (lf 1368103) (lf 1368103)) (node (lf 5436465225) (lf 114362765934666) (lf 5436465225) (lf 5436465225)) (lf 1007727) (lf 1080949680529866780))) (node (node (node (lf 13221568645) (lf 113254932742196) (lf 13221568645) (lf 13221568645)) (node (lf 837769598262853778) (lf 6936714443421567451156) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1892515) (lf 990900776921169990) (lf 1892515) (lf 1892515)) (lf 3293509)) (node (node (lf 10035389081661512728584) (lf 860288695306485802) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 4094124077) (lf 91270471270436) (lf 4094124077) (lf 4094124077)) (lf 68726792478765) (lf 3383707)) (node (node (lf 85837127663781805736280084) (lf 765686710691774472) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7181295691) (lf 9003056034351061729318) (lf 7181295691) (lf 7181295691)) (lf 2023543) (lf 774698305577123856)) (node (node (lf 31338833158153) (lf 828752495148040204) (lf 31338833158153) (lf 31338833158153)) (node (lf 63228026200147) (lf 134155988795496) (lf 63228026200147) (lf 63228026200147)) (lf 8658067569) (lf 92367030222888))) (node (node (node (lf 13356032135) (lf 102260219117626) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864341) (lf 101165002326036) (lf 64325255864341) (lf 64325255864341)) (lf 16443580645) (lf 3440975)) (node (node (lf 12013756563) (lf 105015709368376) (lf 12013756563) (lf 12013756563)) (node (lf 138551150198956) (lf 108862657576996) (lf 138551150198956) (lf 138551150198956)) (lf 16040943791) (lf 819747502097350696)) (node (node (lf 221199) (lf 7231952413996934955016) (lf 221199) (lf 221199)) (node (lf 7315480589) (lf 114361155321906) (lf 7315480589) (lf 7315480589)) (lf 8389615723) (lf 79172890853392)) (node (node (lf 1044936279962452104) (lf 13153894412) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12618104422856248672326) (lf 9002857885863061717048) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3178761) (lf 92367030485032))) (node (node (node (lf 756683911430455428) (lf 131949449314388) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 9076653869361651925142) (lf 801722104780570644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040911047) (lf 3162467)) (node (node (lf 10134659209) (lf 9126903816) (lf 10134659209) (lf 10134659209)) (node (lf 1630403) (lf 8560118002699601379364) (lf 1630403) (lf 1630403)) (lf 132507124957392) (lf 102265520603188)) (node (node (lf 417827) (lf 8560181037701221892104) (lf 417827) (lf 417827)) (node (lf 100949364644900102929465414) (lf 120958896275516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 114852675792889672658288700) (lf 9297933718055750565916)) (node (node (lf 59926403964965) (lf 1044938474622779404) (lf 59926403964965) (lf 59926403964965)) (node (lf 1126020317460381850) (lf 1098979471933669432) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3490077) (lf 1135001672419278892)))) (node (node (node (node (lf 872488965) (lf 95663149350958) (lf 872488965) (lf 872488965)) (node (lf 1360147563759845390) (lf 1098992666072973324) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 2105565) (lf 8560226106682844512324) (lf 2105565) (lf 2105565)) (lf 3309875)) (node (node (lf 5301985295) (lf 134153237331980) (lf 5301985295) (lf 5301985295)) (node (lf 138001394393267) (lf 909808495837659156) (lf 138001394393267) (lf 138001394393267)) (lf 131957033566376) (lf 3342709)) (node (node (lf 12550627475) (lf 90169080578056) (lf 12550627475) (lf 12550627475)) (node (lf 40136939708425) (lf 6936741474914936373286) (lf 40136939708425) (lf 40136939708425)) (lf 68727597867061) (lf 6346436645261274316816)) (node (node (lf 6715398561535624495238) (lf 801722100888010764) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62127843434513) (lf 134153975529546) (lf 62127843434513) (lf 62127843434513)) (lf 2105591) (lf 7600833269868454576168))) (node (node (node (lf 882795696851320965) (lf 138546787188788) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 8929061901273685835922) (lf 8117306064141126238228) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929278100447367282850) (lf 8560226109981379395658) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260743)) (node (node (lf 114358941237384) (lf 12819300408) (lf 114358941237384) (lf 114358941237384)) (node (lf 4094074925) (lf 747687705345048612) (lf 4094074925) (lf 4094074925)) (lf 8389501029) (lf 756694357259911184)) (node (node (lf 103914386186389) (lf 107761266884616) (lf 103914386186389) (lf 103914386186389)) (node (lf 981897982089117834) (lf 11409391658) (lf 981897982089117834) (lf 981897982089117834)) (lf 113038991888536552793096246) (lf 783705504831881232)) (node (node (lf 101716168335525) (lf 990882084149297164) (lf 101716168335525) (lf 101716168335525)) (node (lf 119860928987282) (lf 882803390747803698) (lf 119860928987282) (lf 119860928987282)) (lf 1056881) (lf 837761897721184296))) (node (node (node (lf 40134926016521) (lf 113257751363656) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987297813) (lf 111060607123476) (lf 64324987297813) (lf 64324987297813)) (lf 16443547813) (lf 3162451)) (node (node (lf 1220629) (lf 945864786217418822) (lf 1220629) (lf 1220629)) (node (lf 1564855) (lf 11006738468) (lf 1564855) (lf 1564855)) (lf 8855513644349823500462) (lf 92369916461096)) (node (node (lf 1269903) (lf 7231970428395444469768) (lf 1269903) (lf 1269903)) (node (lf 7315628113) (lf 107764488110136) (lf 7315628113) (lf 7315628113)) (lf 16980599027) (lf 756690504137375772)) (node (node (lf 102816082665643) (lf 14764703756) (lf 102816082665643) (lf 102816082665643)) (node (lf 51133398278219) (lf 7748515317645549535288) (lf 51133398278219) (lf 51133398278219)) (lf 3375377) (lf 981877085797302312))) (node (node (node (lf 13624270987) (lf 105012487356424) (lf 13624270987) (lf 13624270987)) (node (lf 3825655861) (lf 7748461254658811691028) (lf 3825655861) (lf 3825655861)) (lf 15503777959) (lf 3342691)) (node (node (lf 12416360585) (lf 990866690986311688) (lf 12416360585) (lf 12416360585)) (node (lf 5704851525) (lf 7453376408669798318116) (lf 5704851525) (lf 5704851525)) (lf 7852679251) (lf 13087211572)) (node (node (lf 1466531) (lf 9002920909869565952008) (lf 1466531) (lf 1466531)) (node (lf 114912858300615) (lf 111063828348996) (lf 114912858300615) (lf 114912858300615)) (lf 139105067245757) (lf 85766739230748)) (node (node (lf 33538124849165) (lf 990899676335603724) (lf 33538124849165) (lf 33538124849165)) (node (lf 8389369947) (lf 8560172059089269456956) (lf 8389369947) (lf 8389369947)) (lf 3195173) (lf 94563637723180))))))
set_option maxRecDepth 524288 in
private def p17486 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19d432d46498cea19c22f2c6750bc9189633a8648800b189400246058c4a18122eec6250bb9174633985d08ccb19cc33246918d261a4232cc6930cb1185634986148cd31a9433446478d4a191a344c6b10d5d19be358866e8c9f1ac432746138d62184a33dc6b70cf5174e35b85d28cdb1adc33646538d6e194a311c6b70c4514fe344853e8cff1a2434d46778d5619da2e3c6ab0b8d197e355865e8b371ae42cd467d8d76166a33dc6b50b3514fe350853e884f19ec21346798cf2109a33bc677084d17ee33f84268bf319f4213415b8bf6056a2e9c5f902b500162e980048ba3174400245cb8b9600122e3c5c7000910660b8844b191d0f8e20b83e287af10641eb43d988320f621edc41907b50de620d837886ef106c1bb437d88360df21dcc2f30771339e16e8ce686130bd41844c9f85f2327a63fc44f18fd192e0bc864a860f0bd41834c6f85c231ba632c45918d914d62088c64877f00ec182422585c20892115c2e10455064e0bc8192831b05e40c6418f82f2063a0f3c17d03cd07ae0be81ea83d305f40f4430385ea0c0a1a2c2f906890cfe17c833e867b0be419e43bd82fe14d213cc2df04f109ee16f827a85f70bec1de42b185ba0ac2155c2dd05550aa616e82a8834b05ec0d241a182f606820d3c17b034d07b60be81ec846f05fc11b423b82fe08ea18cc2fb077d067e0bd819e85ef0bdc18c427585be09d213bc2df04ed08fe0bf823e847305fc11c423d82fe08f20f7c17d03dd0c5e17b831686270bdc189431585ee0c521a0c2f906810d0e17c834287870bec1e14c5f85f2317a661c17d198532e60bc8cb88cc700ec3314cff89a613ea67ec0c3009e068a67dc4350a5933e60ed88328cd719d433546218d4a188267bc4d309e933d60ef82a899e7067c0d080070852064a678c527060218dc34e4cef818e2642676c5ef0d3926ee09289ba815702ac054801a86030bb41804b7794ca2ddc09689de8b13158c208858887830bec1e04ceb85c202946374ce988520642673c56505550c2601b830899cb133c266843e99c70b7c07a82748d471a94351498d88c22632670c59f0b4a16124c8c2ed005e039c4c883008783145c1e04cdf8b82161a66ecb8b14d60f2c5d643c181b60f02156c2dd0559336e0ae81068c1f18943074cd988fa11e42d8423182ee08c266bc2051365034e17d80d30781325e2e08c9699ab0bec1e04cd38d0a176e33985da99a303d413c4ccf85ee11cc18b4375972a2e7c1ba8ba8999b05ec23a81a09997026c10f4cc9884e066c2ea867e855f0b741574cc785ba15941574cc582360532661c4af010a07b2114c2e1045106560bc845f0329272e4e589d503f6278a508c4470921135e26d84d7087d07760ba807903b927ee4258849195e21321a6c9fb069a27fc1a78a26869b27ec508834d140533061958447060128461a989fb942a28441b289fa997f2c9c0da8b86997b0d541a88c2699770b74284850d055518de33986369973118401e8192996f0324016825f079a31e465acc7501cd17be33985ee9967160c29749918c7217c631285f0931b00f40c8498993120f4c1e3898c931326241e689908adf10cc21a856e826f038409b4cb1898e026c10e4caf8b6e156425c83ff0af213a4656c6af0d621a32655c0a5018132a616382e88977131c25d84e8994f16e41734ca58c1617f20f1c1e103c60d0a30ec6ab0c39328e0bc8039032502fe05380be9943116c0c84c9f823a046419f46178d6e185a2f9c6b10be532662b0855f087d310605280c298432b6459581ad128506460bc8190834705ec0d14a0f941e308464c8c16941f283c1a8834f1439283e6208369141d32761f083e306ae326e0ab80b499330d5c1a789fc9893131c2754609815a182260ecc1d18420d9c50e4c1d86ca0dac4fe4a19943231241b48c1c992f13342d84c9585ba15b42d8430780760c1a649c44903091ab62ff85d98d5a1762648c4d309f1323e12d8201030d32360228064991704ac20a4c8982e217f431a8681030a0c042908490990f15942d84c858b821612641c1bb18b510be2178429062d32062b983d30a5131fe0b880290406061a63ec25b030715d4294402b805605d40fa8455030503de07b816898f70f3406480e898f3114c12f818698ef0bcc27f80c9077131d630085ed8d1217b2639c4d109f131be26982289377158c1f9464b88b6063a27ec2f90c9513de27b85a109f9192e25780850681033606780cd02d1182626e838e844f0b84113458f89ba0e4a2c6c58d0b3a163a2eac5d50c1118ee355864a8b93172431d466385ea31ba305c6ab0c15173e2e786628d07119c18845cd8b9a1a0a31ec5cd0c79007e63980250046007c00e89bb060b0bd41824c73804a007c00e89d718e30bd423083088c0f1ab43034c6f88ba0c22111c2e10445319e63389bb08b22702636c2f5060d31ae0bc819498d3034c0774c6788b6118450045e38d26178a632c563023a0fca631c09b016d14d6068823a8a5f14d4216852e8f7b0a2413f82870f7931864e58203167d2b064d98adf03fa2b0262fc119023a0d0a5edcc5f17da0da45ed4c5f86ae0d445f24c5d82be053262dc17103053166569824f16a5315e027805302d1009e0138c57003e008c4cc4c57804e241c01488f0804f0084013802d11e5315610281fb1395314e0fd82011581) (ReplayFast.packedGroup 6 0x31b41a08a0e99eb0294656c1df044d3276425884d097216dc3c1840b0c660acc68a8c9b0c52165c67a4c9b9a2a318c27446b3897216dc205810f0ab20cd42bc86b307c9308609383f48c8f0e8c41e463393f6341442545f5995a02d21bbc04b03450cc664d813885330a643db82b30b8a0ddc68683310c66191c3a48d170f06108c1fc85f48c8f1edc6108633875e0ea43a4883d1082017c0b7809d193a02da198cd0d053217143db82b3109a34242dc8845107a0bfc68f874900be05bc174862b0c5e191c2f283310c66120467f881a9a3f213468482990b8a34341bb8c21907a1edc610894300de2114620c30505fe2e02610c18100b606ec6208c2101862e940518d1d88ea068a684cd0d05321edc15983af07521d2441e884100be02742dc816f1a11346627282e89a2f104c2114d0d853234162e28397872a20f41cb8c731081312608e83f48b6711fc17b4299853216cc42587b70566170c42684b918921d240b783a505d218b434884e7091220f2624c7b710960a642e1884d1892341420f8845080a2e8a682c2b31a0931264fd884a8d67192435949fb874220f2346c4c5108112ee2ad84bb098e076c34586170c46345c10e44ed824e15b41fa429990961edc159883d0742122434682990f060b4c3fa84bd09ce104c34b84230c623414687816f0e910a663db884b107a12241d082b30b7e3454313862d0c461a442738c4909d612f440d8597098613143fa8841059e02b4419810d0532076411344e789da1654273468d907a1edc42583a10912213425c85b709da1a3434486970c6234643c182b3197a15e42cb8d0d13f5346642582b31a2b05b4687c5bf05d134362078bb09a130ba405b84e58bca18ba1bbc2b309ca0ddc3db82d30fea104c21183951a12212c1d783a9107a1d24420805f02de024404e80b9193b177c2f186530c5a0ba42ca8c9c9a1312f42df8d050e9205bc04882e9041218543164d058b7e0e541d5883d1082344c26286950d2e196c31882e902aa32761be830d108d2e5601a819295ab02946874a1988ae126a322c35b13ad0dde3c1894b09ca1edc15983770e9205ac2fa8423107a0e5402f88451a1217842f9864f011e0bfc09c836f0212043c19988490ac60fd2321c4c5061a0df22fac16b081a2124047810f027217d42f1883d00be0e8c05c43778f6e0acc41e8a1908460e541d783ab108a211c425884105fe1224262830d065e190c32286470ca617cc347837d06ee139c0aa815706ae04e250cc4e5108a20f417f858314322e5456a8cb917122e041b189d6972b28641d7884b107a0acc0b685bf172a0ba4631c6310d2d28662728845107a0bfc206805b1a0a32e44eb8b89018a02f41ab83ab01420cfc5bf494b880e21122bbc03519a113962728cbd10991396631883d09ca15dc3fa82d705ba046c3db874900be345464e457785661edc2728749109a16e40b782e90c521a2431786490bca20f402f8c63059a20cc2ad85790aee252c50c8adb020232e44228a6507aa2e1250cc40f109204541f283a306ae02e24a5c2b3109a16e43db84e50e9205bc17486290d12318c16688330ab615dc28c883d0c5a1a4402f8945028a252c42244e58f6e213441e8c631a320acc686806f031a2b6c2078a1909c9343663187b7109a20f468c82d7023634340c680c50072346e20e81489a330acc16688330ab613962728423018a0304207806f0142029c422830510920cfc42082ff066a2dfa68bc1570531011e02380769a2b011c03b8091006a26ca64ecc9d197224fc17f884498c71e0c41e884d05b60b642dc816d18c534261ca8d0898c70acc174862d0d2218bc2f28c63172a1d241d18633016e206c04a809d03be089c26e8840972b1edc68984231966211c4228ad519720314060810100d6029c4208315061a29745ca83d516f92b5648f8ae1020201bc51983d5060a2b52689c395075e0eac4258841091213142754c638f6e016c6314d118ca6177a687c4d3044d342e26e822692971edc6868cb91296318e02f8d0b18c5343656d8d05123d342e1ca805b00be1d2405e83af014a212c40d84891891342604780b8929724fc4a583d51219341e08280c49a0b1edc02d805f0e92107456c80c30646029c051831515ad340e22c8302995b178c2fa44e5872a0ebc1d5884b108216dc24484b9098a139465685789a0306d456e4cf58d1215e22fcc6370bf133c630785fa99af00e4668c45b032533065b58b5f06d2274a024c11d1091011e023804902d132f62028844996f17442fc4c9d812223ca33ec15b0cf9325e05a84e90bce1a5a649c45119e1323e26884fa991300d40c64c818792296a63ec907079a24ba49ac8f7129207f449a4c7993c22ed40fe8b3c98c703143a44c1d89a6089250cc55910911aee003801101dd112e2bb844b0af11ae620b8c9c8d6f114464446b585be334225dc5b709751ac62258c808d5f114c63e46ab983a2862352c2dd19e91a861ab8cbc8d37009466045618ac2325a349c20119ad1a0e0b88cb683c70be40f1467585de1a0a339c02d18f119c60b88c9286770bc419d463382de318a0cdc173033506160b88184830f05c40c3423382ee08ca188c2ef06210f9620b83e486f7106c1bd43e1882e0f82318c6330c61186e319861a8bcf18cc2f3415b8cea056a2fbc6750bed194633a86508cb7)) (q (ReplayFast.packedGroup 6 0x22c3fa83e10a7e044a14cc84b0fea007c209884d097a09961638b788227007c4ea82b7058e20cc426809588263312045c0950752210441e83e10e92007c045814f029a07ec1df8c9f0699022e00f816f0dfe1bec37e86f907f2103c2098849108a21342dc81131036192441982bb011507ee0a7814d077e327c2bc41138b72132c04e841b0dfa1be41fc840f109221142ac8643066a0bfc32a865d0cb2193c33785e70c3618c42cd836d0d72332c175826508da140c25a84bf076a044a0f1c65306f502561f08749003e212c0b781fb03c60254426841313be053c1df89d706ca278a04ac5bf02de007c25c8095061e20cc15d8b78812b0254056868d192d078e3a4816f03f6212c00f83e10dfe1bec324883300922134209814f18ba05341df811d0af2327c0f18d0a809316fc00f84b90ab60aec14c83f907fe0122324c11b0d4a077c187814701a2083401c80aa8c8f076c59d4643866a188e265837a855b15a415685118a2216c22c5c4cb0439139e01c8c6a88d717342ff430f82360c3a0fdc7491036026c42585bf09ce1fd429f80b508d6347c2ef81fb0c2e32c229fc0910e91139e1f0881b003e139c42685c30826053466281190a7d15e62bc836706aa2dfa2bccb8506a22e6229fc2130b1612b40f744e79096007c2df84c70e9212e427484e70d150abe2b582ae809301240a644e78c2e32c40ecc1d9042513262b1840d0b15061e2e385fd030d11ae04d84c7192d0f863c1874907c2212c1d488410e92027400f8783011e05ac05a85df0bc2178c32985f30c5a11ac41982b908960ba42ca837b06a62de2235c16b003e027404780b50bc618b41f1884d0bbe194c31985950986132c684881b058a1fd40ef8cad02be331a225c10d057204e21f1c2c90b720ba21f0c08f07c6023c1f0881b003e05ac16282b905921fd4419884d03be331c0af8cad09861374420809d0c66344405a43e38b7e05ac68481571a450f8600f85bf02d6131c68f83b7058a0ae416485df0bc617943fa8833109a185c31686950aca170c6588ccb05d613ac2c381d9036632ec10787b7031614c21dbc09b01690de601c8106861f077c65685a7055d01c62e28422803f007c6108070803f007c1d78070822714fc21340718e92191c03841118b720a62038c749003e01c415985c502de04442118d1707f2103c0a28cb3109a212442285b90ab2044c3fa84c105330ba42bc86890c51044e2ac85b902de01c415982cd1066045453082e917520f34317864907c504460b7801f00e20ea4420809d0222044c2ca85b9109a0b4c3fa8091016a177c329837b052f0ccc19a88490ac63122089c01f0752210404e8071056608bc3fa811305a62132089c0710566007c1d48841013a08bc3fa82cd106620f42ad816f02260ba2117c16f01223422089c6290d1218bc32d809d02de34244228847080a0c342bc835706f1044600f83a9108220f40b7807105661bf437c83f90826103c4268849108a16e4045c2e905fe0cd42ac809d0c5e18a4324865b0ca21a241f283e106f60de41b7844b022604441db84c908d60c3c0458cb6812f03b4075801a803f212c4fd801f0e9201c442582b30b7e025c16985c30fea345c25e83ab1082131427486950d2e196c3188d0f02aa026604c8846812f212c2df801f0e920acc42684b9012e13a434a86970cb618c46878155108e308404cc3ab107a190c42040979096213425c801f0e92131442083ab174d007e4258071053206a415986fd0df2326c16882d310661fd42df816f097a02446878c171a1218bc31386290c5a206c04a81570132025c04e85e50c46184c34888410172081c10484e909ce137400f81d90ce2165c11585fd052e06742e3822f1061326e42582b3109a16dc25c816f1a1e18a431686890d2213a42cb8cbd0af1308614c8a1d80ea0312319c565184101c631985c300e227ec1cb884a80e318cc69285c3053201c467f884a80e301c43fa8783012612f450e8d2500e21fd425e878305660eac42084c50b7e326a692c7490c8e349442586330f0601c43fa8749011a05ac15989dd0752210404e80b50bbe178c329862d05aa0ba42b2859518430dec1998335109210346104d258f0601c43fa8749011a05ac15985bf1a4a34c60ab8d089a43181431c4c178136076c05a8cb11297185c2ef40718c660a644a585c11a421d241d7842309ee13e4038883d081a125426684d118da0e5c4228849067a210417f8335182d34b603a8d0d1a4f058c0834d218c66252c2e083971a4115762ae833507c934864a586330b82349c3c182cf106604340b682b3011e02d42f085f31a41349e04e809b1082206c1d48c909297212c41e83a11a4e20f414c894b108a0bfc0388305170101c603880c492971e0c4a58d270f0618cc42582cf1a5934be13e81069a5b0eac42084c50b7e20cc086816d05320acc68a8c9b0c5e196c2fb813906ae0dec04a8d0c9a57027c1be4d29814a3432693c84b0f0618cc1678833021a0acc3a48d258f06348e68a862f0bee05b40478d21929604e2686c0750179341607a82768c6718cc16d4c9d885a08ea319cc9d0b8a1e0c426863305320acc16c85b902da34143a4808f1a1a347e04d8d089a1b206c0ef84d3044a33dc0e182109a130ba427280b49a0b171467fc3af09f213dc26684d1092a031406080710142) (ReplayFast.packedGroup 6 0x17fc2e686b885db00c418e84670a0205dc17680450376310431c85c90cee0c0418883cf07920dcc19b88e911ce238c1f3883483cf2234453850105ba0b7c170851b035206ec0cf81a10caa079c0078433094607bc441414b80562234176847f029622ac46a88e102e200c406d86b711be06a427f83c9030a17f430186010c6e19fc34d8529096208fe25a867682970c7445e80db0d6e06a411f88b111ce00c41e4814b030908fe35b81a901b60c7423382ed05ba0b7c170851b115a13fc1e484a5034e10cc21a823f002a03440f788a1114a00bc0ba84a30bf20c02252c31d05da0b7416f82e10082003c008804b047e220421c869b03de18d4452817509491ade16e82df05c2067c0d080111089146e0188171063a119c17681850d6e180c2ff86370b9a0c0435c848f0a3612cc33b489b917a08de16e82df05c208e411b84350022069a015c02b112f236c446c8ed06d2226a015c02b118a0b7c17085a9111623bc02581a7111310a421a85308b530da444841e7869e00c417684b102ee0b7433c85fb0c7a18142d481a90ce2316c12081f103ee079c66188b7038a220a2d4c47f05be0b840cf81a10caa01040078433110e22241a0831d06e619d2258c47f05be0b842318467034e012c44341e78b520b742d782df05c207c444684330962069c00781e6911b0b7417081f103ee07a445a402b805606ec446402b8056224e23f88c6805700ac446c8a911620da4446488f808a27ea015c467064a011423f85af02ce008c01588dd111e2ab42fe86030bfe22e42e485db0b9a308433a8063091e0e4c05884e1073e0ec446c488f98b6080c449463980460c9402286388057008c44b802b06d222ec62d81f7111d22ee19286ad808a1ab2015c023064a011445d86ad00562272620c023064a01142eb8064912f225c61088e306a22272610c2dd05c2305e257808503dd225e1b4834f182e021444b4c1785ba0b840f784af119118e631c85dd00c92ab602281f70d5a316a4fdc5db00c92136011824f0ce1129623382ef0949212e459830305c20b7c21481a7000e0c12252c5c90cee19d425284a306e621261a088e2908f10cc1a04845886a08fa31fc5cf0c7d1ab635680648df7031c12686fa90831744301447f85be0b8423f8057034d20f601682530df520d616f82e1067a0cfc219800f034d20ce1bf84fc9063013417b481b88ba0c0a28bc00903dd036e16e82df01b6145c11f47f5807631923dbc3ad01850a1601e8c70846314040638231050a039c67685268f070594697477d82ca041a3a5c50d04711d2615c88348dff115c29846fd8efa0aec3c246fb81ce31d433846f9805a1a3235cc31d08ce2842352c47305ed1a5e22e83088d1b32d40c2461f8cfe1802118c2310c3e1a2e2f780e68cdf1164184465d806a196622f81928cab0b7c170804b033d193e1618ca68c9316fc319c16f1a1114560be817b0449144628a85108273023c0b581388a9314e42a446238b8e17a4073461b813e188a30ac59f0b5613d2308c0a10146006a08bc119022e179e037806b0035139627282ea8217022408581388b37150c13d458b97220c7c5c34589836e2b722bac93b16d206ec568455b93c2080c56e455993a6080c568453f890a1f9206cc5390a95035606c80d502d114f626e80ad0721140e56989d503ea2cea135c0f304d5081e0ed82b7040e184430a86170c5a08742ca82e889b709fc3a5449f8a1a14c21fec16f196216fc30b862705d504de08783fd026d127624e8429093d0cc60b585e50bee0cc2236c04303350c3e26e830e883712b40f643978762108a1b6c0d1046d0c3e056822884d714f413542ad8a4603845564299815a342a045c5d10c19007e045884b0b8a0e5c00f429785ba0ab2132c0370609022e4fd801e80930284060401f81160994024801f018203140af814700660a62132c29704c90a664228049188220f214bc7830116012406289dd025a040453042658092007c5ba41fb85d204e40efc5f70c5d076604e80b482973484180408b811601240a581558b86345a0a5c049003e2dd4426852f175215d45d341138b823242045c74900921e0c04789dc8093022c1d780488133085422d849a8093212c2df808b0756210441e804902aa05b43c180990ca61a2c68987b70226343204cc155109602640454113803e3174052836d1035012642585bf01160eac42084c5003e01243fa84bd09d21a5c3188d0f058a0adc3c1883305323312024c08b0226206c05283ab1082212c00f814b0f060c3c4198049109a104c0fd814d052e327c4ed414b8226206c42585bf01160eac420883d003e052c3db84891a261a5c3188d0f07c60ae4426883319ea077c26d8cc7093a049c0918849067e0cd45cd414b8226140c40d4113909616fc04583ab1082007c04f811303b211b43c1836d198a106c419814b00922132089c09f109616fc262801f0fea12f413284e9109a1a54345865b0c2e044a236c08b0756210404f884b098a34541f182b9109a20cc319865d0c3611b20ecc09f0c4e185c0ec858a8a0734a404544bf822e046400d446d803e076410e414b8b86007c42283fb1092047429a85890296142c069441b803e33140a688330212047442486430aba0f86337865486db131c20784131092213432184b90ca61a2c27441138996162c3198cf88117))) (q (q (ReplayFast.packedGroup 6 0xdfc1b98ae50623119c1928045062108fe1dc83dd06860d5c573402b8d3a2b7c27f82f30a52149c01585e90cbe1764241848b0e1e08fa236c4410852124423681a9037a06d42808af90b962afa280c4ff019210b421584410852060c64e823d036a06f428085d4830709740c1812d0d3a17bc63d45d58bf6183433283b907ba0bdc1a185d48bf718e413785748a030c9402283570a020d0c1a083dd06e60ee431f86748a032bd41378aba88db10a4220849109fe0324216842b05e6140412e8257047608f423686410cce1a1c1dc83dd05ee0d0c2ea8467064a0114188848f0e1e0cd42fd84b3161d17563038b0688db0a44130860f0baa11b431c826f15f22bcc0ee829b158918e61488abf03ba2ae414d8ab483bb128c0fe81dc8bd70bdc346450181921404214844109220324215851b0bb313fc06483b907ba0bdc1a180e70bd6176431c8241160d18e635883630c720c94346cb01083a2c0a31ccc8d0c0f0d5c57f4491819205ce12f860681cb13fc06482f301ca05cc248860783761a32248c2f309fe05cc24845cb84de0692248c2f7137a0c9441c446d88d211b20b9c25f04ba095c11d823d138626e44db826104de0a6c4d789b102e611a40da804309463322072c0e504a2097c4da40e581ca06ec4d940e58192039c2f585ed0bb2180433882f7048226f2002c42d088200740058005138a24140dd80e50df627a20cdc467064a1242072c0c9138a06ec41e89f5145e1a340dd8259047608f44fc826104de0a6c4e489d108d2010c0fb819b0c72316a002c0c9085a110400e800b05e6001458d899702e206ec41e8bf701ca2f4434d8259047608f4607826104de0a6c59c8b4f08d2010c03c819b0c0e172a34dc68d163503960dd801d0df50016216842b088200740058009000a24bc04380e48d170d5c4bf40e5819224bc63f86030bde03a41ab8363011e25fc4c3874707560d02043c203049a09644a98965010e08f44998291053606bc41a8938810f094c11d826f12b900161b180c9085a10ac2208429003a0024179808716260d5c58883410d0a0dcc5848467064a0114188870f0c8217c4002808901c9021e064801d0016001c0b882030376316c41e85fd0c06176c65a824d04b2021c021804505ee2fac5e18b350c4709bc11d40878b920074005800705e6171c03c807b0c4608f4043832505ee2d2c14d8c02810f021c03146238012001c5e3834106e60bdc5e18339864a19d20a5c4b910c1022e2168441003a002c17986b70192022c6288b19145a2654101833902e20074005824d04b2094c3458bcf181a2fd4137823d166e0a6c0d68043169a052c62d43398192007434d408b819210ac214801d00160024003808b162e264c515825f0a3613fc064801d0012001c1dc83dd05ee0d0c61d8c45008a01ec311408b89fe0324216842b0852022c63389011082188c42283b907ba0d0c19c8a12908b097c28d4841808a0bdc504462384be05c406482f30c45022e06482f30d7224ac420825104ba095c5768afb15ee08ec11e826f05220a6c55e8acb02e6010c25181fd00f2022c0ee48418d7213fc0648357161a0d0c1ee83b90a37146c33346b984061a0a35bcaaf1562290448b89a90d72080c127825b04aa1adc53a8a85150208f413782910536292452781ad106b128c62d8ca503b91ae627f8c7f0c0219fc294857306c62aa420e8aa28d6f093c11d8a748d3732d463f468b849a08ec5e74685885610a41bf831705a3003c1a0409585a2025230ec61d030918e630385fe8c6f16f417385f90a95187630e85fc8c6b05b40fd40cb819614141dc40e38c0617bc07145f98c621aa22eec5bd05d5146e2f880e68a031a2c34e41e78856079a258c473106112961958990891b0b7416f874a83070f3427f818286db0b7416f836c88ff10e411c439f865a119c022848f00c60e7c1884241864a32320e3c46709c60c84247418b99a6123a020c467091d00c62858cd480570324073402591660b7c170884b005633340e181c9031623140208031004a2202020c2df05c233340e188a70082090444d404188aa0b7c1708475034e010466681a9039211fc0e3444d84aa06120e3c1850c06176c4428065063e231a0c5c2df05c233340e388be8057212c459802b031614040df88be831705ec16f82e119e61234462818b10fe0da4445418b88fe231c462844d091a225c0d484a5031622440228467004a11fc258851b1422123c2a380650bae1724188837307320da41b383510bba239420e88ea8bbb0b7c1708531086a10e40d3800f1091146e012888f0d0914060bd82df05c233ca252c897118a11fc24684b1094a140428d81a9004a3234463450185be0b840cf80070a01146e24688848a030b7c1708ce9034112c618e832b110d12962ee8687094a11fc16f82e10852117c0d081a9037e22fc280836911de12c44704501912a227c258c5470d71129624684a5037e31ac0b28378894b0b7c170819f000e0642226c4a511b6113447644a58886111c46e448d83821952015c84b0056123422484471151123646d8455115d00ae425802b11650c06140885485db0f5467742378a8e007a0f3c4390a59052e03c8840805700ac0a588a7046e093c45e414b829623120e2c46b0919052e015814b112622340f388b100620bb44458655038a06a446b81850a8e) (ReplayFast.packedGroup 6 0x17a4346437d82b20df2031c04500c60102312cbdb13e627ac1a789ec869b264c4bd835712010a76312869482e710741a686a1188a30641b28c4282a3035c14e413d830205cc48d824d12a504ee09d81510279014e02981a48d330944518468d961228e41288ae48d0f049c1584679898221b233bc173125d109e28f84268ceb25e44ca831d12e119ce02a82f6853b0a7411e46678b6a147c2a54665851209fc3fd44b98972201a330c41d0b0918fe3cf863f0f39190e15081ec8c7f0c343d1463d85ce0ce619c862a8c73029405e461f82c602f2031ccd300c5187629d854e8c1f0134667460d814a088a303c7a50f4e12143ce45fb82be02f22adc0390319129622384a48463095c11844bb8ab62ed215ec2bd097510260b78d1e855b102415645b381ae16ca236c44908d9128e01684a284670b74119418382e2060a2aec09f0c85045608a855c876f05bc1db4419804610621f1c16d07c5073601a81cc8beb057c06045f187ce0d0a066c0cd01dd11be23784710b6101c62078070839b0734650432d8be20cb419089748be330d4191898a8bab05740a4405180a205a22c4c1bd0b11174605181688b9f17c42e785d5064a17422e7c5f10b9e25ac190896c8be317d42ea85f10ba117d62e789668be317541968c108ba3174460f45d5865217522f5c5eb049a097c5e545eb954e093c53845e98bd2093c1268a9c8bd329bc12f8bc28bb317645e7825f14e91766127824d15611756195831f1865174619683231825173e2e78983063a25ca2e7c327063625da2bbc1cd0aed16de01281ad110916ce0b085798a2208f2293c0a702d114162828365069e3012282cbfd06a62fea280c4d5087d0fb604183ed068512de2d085a70b0912d61d780c0889705b422544b382da023404e85f50895128e12981848943117c298449181a203ba11bc257046d120e1e6852688db06ec0c244418c3e0612213c52110f110662248c8287bf034411e41cb83962e521cfc00b06310ce6351854e832b00e40ca433784be0612179c04d062907ee20583a5011e05ac2db82c91a6207ea137c579069908fe0bd817903a1015e02b85b28467170464341c781aa33520c1c2030ce505de0fa893682e705cc1278251120d05ce487825f1241032e0158302810f158c1f8403b895e0d0a015c037007a00ec00e800b0012001c17e83b308521104215842d08ba1164002802b079a2edc0458997131231f4482808718fe17fc2e6841d130e0d244bf834105ee25e429e81c7035206bc0d189328117001c004800b003a00ac1e383cd176e10ac2208429011628bc4e28a290376032c62d85fd0c0617fc2e485db0b9a05cc17b8a0c82e70e7c20e8a1e819703240f881f7040227444fc81ed05220a6c0b989e88117001c004800b003a00ac1e68ae1000e0024005801d0056022c06541738a0a093430e823281970f345dc408b800e0024005801d00560f345db81bb0882080c62d85fd0b920f341e3842b01160d041b9831106c62ea4342841d1871022e1ab8b9e8057299c015890c80cb03f40b4402b885a10ac2208429133a0194015842b088228cc52f83410376080c62d85fd0b920dcc1888a5d06c60dfc530402b9566290c54f802b068217f41b985c90622022a032c35700ca2aca045c2f7153501961e28aab06961074552402b837605dc4268a768007000c032400588561104214801d0016002400382f30116001401580cb135626644d6817109fe05cc2fe85c9047e269c250867708ce060a11fc34106e60c440c1c2f7134905ce0dd842d088210644268c5b1342267c0fb81731335032e215844108520bcc0658ab3148613fc0b881bb05ee2a6c19280450306175c2fe80630122316a0c1c4670b9219dc188833706e60d0454f417798b607fc0fa8a8714a205ce14d823c819710ac220842906c6032c5228a3d02e628e43428357147505ce27f82f308ce0c94387835706d628ec51f834306820dcc188863d0cf212d4206886481970d8c0dd820318b617f42e480cb154e0d5c550834106fe0dcc1888a9c819706ec1018c5b0bfe17342fe817105e613fc0b9835701960bdc549417389fe06ec1018c5b0bfa197c2e4836306860d041ee83730772000c17b8339152a10741b58a968197119c19286770966123a044ca71083a29ca015c42d08560bcc48c8907123623c427f802b18fe17f4300860b0cbe19fc35789130112243c06583dd06860d5c48a4089847a0a4414d81dd121500ae0b8842d0882093c12d8255121e244c488823b047a09bc148829b1212242c23484a319e20772002c42d08561104214801d0016002400380c9000a13fc0158089125a23cc0c1892302e6199c32f860f0d3205dc1288921047a0a4414d81dd123905de49684ff0d6224a420e8363124d05ce1dc83dd068603961ab8924811313fc06482f302e2097c044890301ca0ee41ee82f7068623ec47e846709420f7c21388ff0cfe17b42948c7b0ae2322a072c25f02e2199c2e7865f0c0a1a6433886730a52149c24184b7084d022612f81710112199c2f8860518f6024c33940898d7213fc06483b907ba0d0c4be83df131e0d2c20e898480570324216844108520394236817309fe0324215844108520bcc56f8363047e05dc128802b0bde31ec09785eb008a02242e8423f86c610ac574823f0cc218f41ab8ae70682)) (q (ReplayFast.packedGroup 6 0x246e21a842d09350916122801e8c6b0eb427e45bb812618d22a7c2c1003d0fde2dd862b0c5a1a8c34883f70a9d24662dc810f080618d2454c25115c1082604984c1041106860d08ccd09f506b60d581ad127522864548b2287d30fa417d43c991420f2248bc917145e28141ad8a1e86c30d841af8a02922f245c1ae83691899245e61683631845245648a835d06d2312a48acc2906c6307a489c5471419244621b8431092d0a9e1ad82a6893310dc2188498921f10cc2158496921b0b842e284d30b61242e25f81469213339427a45c7868e1074137435988d2123a153c2fd0d560d741ac8a26819b00cc066814101ed05d607a82df0b6209ec15385b282670a040cc8b22826304cc4ce813113a901e60ba80790b8d11062298441065111ae22481bb083211ac0cd48ff88e60c4a092c12511fd152e141854a920f31b41a34901885a0c0a0a5c14b10c923fe090801a91f7020c1a148f5890213ea226c1b90899128e0dc84a28c8319042e486050d02106425e8040807b00f42308c6a86ef2e54214837691e3305c1c7403b810a00ea41ccc57034d1abe04886ae88370a8c20d40a989a631bc05482248a3f10cc215849a8473144411c43e187c2148c41c851f10c5148e28e85228273043c09c48ef97622e641ab89de8a1f144c28785b0815302a40f6450988ea0692283c5090a0e16c2476c30308b233da2fcc16f0b7a17e417548d58aca0ac234cc5c5075e3242272c16f09ca02da2ccc3a909a213ae2e284fa87ef166427543bb933209444da40698d322b0a033c3bb07ed0006034800100cd22ee45d88d5037206cc55b45a78b4e1f0a381c3130e0611ee23d85b08453145400d80ab009608a2472c4850f6922060b782e88d2b16ec440468f898a16ec24284eb0d1e1a5433488e491d7139405a48e781ea041a46dc8db1545038e01680e30309239632d826a900f23943f682c3100d239615f82c7107d02e668c80b8879f0f3c5c28bb307aa29921e8c3d1170522ee5b488bb15a1238e02680768b4f1f5c24287d486730ce4175459d8b4e167427a48e18b4e167446e84f491bf03d413d48dd8926125464c445588aa0f2c06486f8826704bc0998a5891b72a2c18e8a9486432b7456c832115ad23665d78b8f063a2e12265c4cb1a5511b6011846c8823158c20848d796d22d7c18e8b6091ab2cb40d58adc917322e4428c28b0502214245dc1af164522361b1834913d90d1e507888d068d22ce45988bb06b60d8c4f548bb93de0da45ee48b397de2f941ae89f289af137417c84d706f9229656088b318c207d44f1420598a6081244ac4a706790d1e1a3834b06ba306a1a3ca03068e285226bc01709ad081610289b903ee2732102c203040921be02588a48f7722544378cdc879f1eec53583cf14b51eee1e983d117150cb61968c4718620c944c0447985061eea05fc3ab017d068623c81a091731f2414187b889d313a443f48b792762da40da8b228d6f02f405286b691672b040fb8c60840b07f41028ac69137226c0fe8203123922c63ce82c50ebd22be2748d0e915b0cac18f8c3c9157122c244887689d3318c27443c994fa2a0c1e48a7e915306dc49848a588f2068a450c8a107aa0f2c5f848a197ce0f345ef45299142251c294891e914322846808ab6914306ec0d68b2c913f251c0dc891e912b33741e683d5170514a60dd81af12610ca627f852886470ca45c08323127d0ca6194832306362502194c89512850c8e191832916f9162e2c5894712820c7449f458b8b160c941958b7c913723d40fb88f282ef240c0bb892c912f00bc1ea8c92808b01140218b28912b0c7c5c6489396be2d8418f893a83e707cc281488f95ba2cf40fb8bb4911b0d241ad8b7e864f22341938b8706362e42446cb81171a0c745d241f398a62cfc0f98ade91172cec0fe8b7883f307e462a8b3e910f27cc1a58bec910716bc06ac0d50631220624284ea90ff16fc17544e98b7e13a243cc2c505c521be6408a62864f0c841938b7c87af14e41eb486d820a074a327c18900e6075a03ec5af095207bc3d2807d02d108360be8179041916d628f85b502de0a2432785f98bf20362426c1d703a201b40d34743881a161226dc4db05120a0c3a144db89b6007a425c53b050618f2424c16d058218f2422c23505b1210605383ab01811e9604087a4907b12142ec4835948609445774801849e29da31ec5bd0c791e9625481ee8e0711dc18944df8852137a30ec5bd05ce18ac351861d0a9e14e43814787856a0b041618786859b084410a82cd03dd1e8e0be8179042117ae144885089bf10ac26f437d894e0d02057c007001202ba135c539061a0df41ed422d845a09aa09bc2c1026d17a62f5813d064617a23cfc16d05820b9a306c60d03ad1d1e27780c48a9705b41648ca70bf2152a387c163018118362738d2c8a031364280454b8b6a14742a54593890a122c3d2455182fa05ec306454d8aa2164c2a646fb89ee19862d085a70cc11ae608e81488abb01f40f543e190de2194290883e822b04541f0855c8a47148c00f46b783d601f405e46b186ee33f2208c41118911abe047876c8d1b005400880ae8cef157440045d98bb21a343578b188bd717ac5898a3d04a22ba209ec13d0ced1abe128825f15d91a8617f840713fd1a760ae827a8d370fd41f8812119a91a362ec8a408bd3) (ReplayFast.packedGroup 6 0x5fc0bc817b087d128e143827f0dad11ee0bf817916da2b441278b50889b0ea4639443f96422adc1278b3080ab29ac52a824f1465005e24c80f2801b10ec00b83410862003463685c680a301540284417811e0cc2208c08d0c650fa61538148810b021425781ea845f02740b78091045e0cd40f1c0b50b2a078c2ef43bb898a12f445743b995fa0944571437781920ee217ac2d3029d0aee23b847a856f0bd4484412585ea0492155c2f5121508a617a822885530bd447042a785ea12fa14ac2f511b90a4e17a8500822f0bd408b426985ea184204bc2f5012d099e17a8c9880370bd400d424b85ea10fa10ec3bb1389086e4548ace8433041445d420f886210dc24d420d8566092a103c2c9123108161ca82a683b7112422641c18a260fa20d6c5b7114d05ce22484a282e305bc43f412183820dda033c12100cd02ae17a8217072e02aa09bc173068d045614488488213142c0e340f1835a2adc56881b1123d00661cb817d022a05c432380f1003204240ad817902fa083c08480190876005c1a08411022a1ba4377833516e503c60788019026e04540848431002e10ec006815507560d04636850516f104de0848413003103c60bc817d041e045433e813702e20e5c0bf817b02fa1b04378809b098e05bc2df8d0f16762c94461862705260a542e982690cf603c429b86e482e305fc0be810919ce08343738137822a140a002cbbf000a279a08ac115026d056e1d48154826f05fc0be810919ce083437382bf0ded04560bc817d056e0ad410786e281e705e40bd88bb020a14a200cc0f302fe1b3c0be810919ce1b4410d8019022a0e5c0ed820d0d9904560bf817902fa2d040b88ac68033006400680ee81e70834079817f02fa042467381150d82145428141158862005c21d800d043221043748341022a0ebc483411582fe05f40848ce70dce0e5c378826307321bbc200811481e7086c0bf817d0212339c106821d041a081c10d8205021e105c0b5817f02fa0424673815b02fe05ec07880f30dca09d413e82e30c5e17dc37581370dc503ce07986ec840f086c106810904ce081413186ee840b05ac1cb809b02f205f40468205040d099e084817f02fa339c10ec5030dcd056e1cb809b0ba6056c3138619110216542de821d0e16076c37942638b86132210dc17f02fa0424673820d09c908660bf817d0212339c272850282e3093452641098212140c15d410982120b1c15d4109857605fc0be8109056e0b1438681710da5042615d8397087a05fc0bc843102fa1c04084870d03b62d04563824f0a5a2d1a084c17d1676042413e839702fe05f4154811b0da605b417186270af61c4c20b85a10e120aac2a9817b0e2a16f429d867b04362c92084c2bb072e05fc0be826303b61c342bd82a90b42046c38981090e121b4c20b816d0e0209fc10c862f05c5098e0bf817b02fa2c7c5a08b4504c6338c3844219872e05fc0bd817d04fe2eec5998b4504ce08640ad42bb82fe05f410686f50d3a0aec16482a902361b3234ec20d087a10c4371852d16f605fc0bc8c588cfb05fc5a945a182fe05ec0be82ab0552169434e4269852a099c134867c8aa3235416a45378a6e09ea28ac6c505721af215dc2bb0dcd139627286cd05721b9a272c2b7058a1b4226bc09d09c90e5e006843118da1b8428a843d09ae0d1c370855102f60c3c0be8c1d0a2a168420e83968dc31e8c37085e782f205f4452450382f205f42814591887a10c4298457d893222ea2bdc127125113962de84e480930bd406280490bcd08c62be85910af500be017845104611ede05387b69257057c0a4413182622dda494c17f02fa15b4158492793b62dfc1b48b9c863b0c744af832517fd0c7618f831d12c524861928bd8923b178c31682e29143256418e895a91370c7c1958be8835b06b44504177913605da2fcc521051217e248ac565059e337a480c41d142d16ee0878401058a16ea3c3c08f13f9199e5188a4b049e294a2ecc2890ccd09762e283af09f1061e18684ca82e3046c154407b82e200a403d818684b7097412d4247923a091a17cc0ff0bb10bd617a82f90b8d163e056858e8e930efc0a446fd8f4e0a243cd425d85921bf212dc6fd0f0e1d22125c24b04b6091a125c25d148a092c51a425d84920974578445584a61152275c3af09d5211e1d68846854712b415181ee908f029c0604225861e0df411246af867e0d1a112c4fd04490d6e48a8a2b122a286c48a835b14011a4e05380a10681032e06583048c8311d432046858b8233da320c0f500a507e615981f9139507fe3498adf03fe278a0d2cb5d049a29aa045c6af0e6d022621a842d092d0016002836916a9013e0d28ccd009e089a002c36b000a0d8c1df808880571a141bf8c6d000e00244238316800b00140058304800b2404490805b050a037c1b1835706d2022c6818cd50606206c1828005179200ac5e2408b9202335449080df06c60d5c681808b060611740158bcb079a2f22015c42b050a1a14182800900560d045e68bc106e60c94320408b80b60a145e283031036022c182464188862bac5e081bb0c820c42492c5c9062124861ab836b1241248e1f383c292430c0c1328305085625444a68009005617c44a7491d849e096c12f8a6c848f091c12682591779091e544824714f102e60b782c5011a02e237ec7870df9)))) (q (q (q (ReplayFast.packedGroup 6 0xb2441f4001875e287408f808100021bf208fc3af143a0ebc04080010b8a047c0c88c730c7e23fc5b041ab852a16c20d2c0bb02d106461d78d06824710bc3fb40c381be0692040c3af01021edc08f80c30146333c0d4851f1236000425186930dfe0c8c40287fd0fda0dd43ff411f875e13da040c06f00d606a408f81230392147c2848ad5014a020424c4123823e06a40d584ea823f0004082811f05be0a0445f411f81f6064403588470352147c10781cd0cde33ac03780010246118c140831b023e02ec0b482b70c49048e07d81a90322083c48d806f00d609e413a84bf017605a409180d704790646037806b0352000408284f7117602ec0bc898d032213ec30a842b0d6a0a0431282b70435118e3fc81330fd1111e041833e887f315c0d143758a420dd218dc66f0c1e2d7c18d8b60850f141c37f401d850e0072217c2c90ed50eb616182c10eed0b962de82e486f3154416d428185160a043fd412385ba048a176c02519b10a9e15d85528247048c10d4033803205340a78033054d0b1e15f82c70f090ade09288fa81e703cc36d42a1838a19c2148c42f0ae906ae269886e823f2b6459581ab16c901163de80448003000408f84f68453156c08341ff8692284a0fcc18f031a10a417641ed885233ea0f4c4ad03d107764468886823f07c400080c5039a22942bd8cab0a3e157406040a99122234410188a680c3063c0c6842b00120d02022c43f003b0a2c00f400183f22b540f686150af6047c05483ad09c207c44c68c79088e24d430f80b103fe063c0c68429085a001c005801d062e068c2c5804504f6118c11e829100c200042eb81b50c16271c58e81dd165d07fe30f81f1031a0a3c1bc41f9815215ec0f8811f031e10ac35b41ed823e15ec2b441eb83f2222c4e5411f815215ec0f885590bf6187c0c588a502fa047c219842b0872147c15b86150b8202f42e882d7014a068c14d827b0a520a3c21f84b8823f229405481f10d6d02a62bd81f1191202a2040c08103da07ac08f84d3045102a605d818b114a02a416e82a1043502a6452818b017615ec0f880a90c2a13ec16b86850b1102a628f857d03d20b84054864102d1016602c82a6831707fc56989d504062de2000c18b0001111e22384431711118e231846908ce0c5c594459193c60d3c4eb458983d2158416b457d8102190a2b4c1f10c9514562be81ce85630ac42b485148a5b115c283852c89cf116c273457d88ea20e22bdc075075e03122b6c56d0d0d15ae2878cd48ab3059c05e455380a20bda0cfcc57033d152e226826e8a7714ec2a545458d360bea071c44901c5150e02883148a83045c10d453789fa171a087c401021d14562b5824a8a2310cc28845138a86150412544ab895616c2288c4390a8914162a285b08a0716c415885110a8914064aa8bd3063e2f5227dc5a30b5e13d2274c09301221c6a195c0f902d10c7618e832b17f1018e192806286573004195896089cb10a40d344d599b2069a10dc0fb02d1034615381688037034400d41a5834a086a227c44f1386110c4e0444f8892113c51544c984a6095c57044378cca10dc3f544c582ce030225fc59f0b5613e225ec211054208520d2c25f03490cde229802d066d12e62ac8b6a8027004c517423b8a2208ea1f7c6b508e2126a1a2c3ef068912be25784b9141607d45a444b983ee080c4e7434589560d120bac499093611c40ba44af937a2c1c0fe8ac88247048c08f801a894713dc33780c489330b7c07a8168877302940b44247848e0ee451b447b82be327c62f84d507210f061e08ce288a3114425c880288a312f433c444d86820cfc25583f2887f1ef43d684378506007a217c589113d0ff602883168393012c0e48d1c87cb17fc2e6804084a31144128437b8856064a176c0070345094612882ec8387116c0e18ca286df1214244876686030a2c1804335860a0c0c003842e821f043c19a836f0c9a194c336837b0b2e0f9211fc1b9036e0d320ccc40d084504f608288d6802f20d412f8800802726ac12f89c2801b1e8c00685e70dc50036006801709a2004c0cc820f02790666009859102fe05ec2cf88df094504f61d484fa802716440cc847b027a004c388421786d62e2209ec13d0d8e004e00680170b2205fc0098179086e0ea4081810505ee17a209ec23f042e16440bf817907fa040c082813c87fb0064159817902f6016c0e9848104c10be62e2844c84c305bc425423f82fe05ec1468ce2842f06642c886c30e0e05e40bd82f910da120400c82b302de18720ccc17f02f609f4671828904fe1c1a07fc1fd1635005e2c880170d921b2c0cc80ff0d7e126413040ff8332005c36486cb0b2205fc0bc817b1222074c07f883d0d8d066600b8431086e066424b823e833305e40bd857d0d7d005e0bf817b0332085c3838ce3051a005c36f42f9851211ea10bc01905660e5c0bf817b042e338c13e828d093203cc36e816f05c6131c31686d90d220e9c34a426182fe05e40bd848705f214a210bc591042e128a0ccc59104c20e5c21f819907f9128e14787bd08f50ff62c8843f042e1b641fe83a70db9085e21b8431092e0e5c10b817902f6074c082884c87fb0e5c04d8019056612bc0cc870502de128c26387a307fa13a432481fd0dc912be1cb809b00320acc36e816f0946131c3d183fd09d219240fe86d4887f) (ReplayFast.packedGroup 6 0xeba164c96f12d20d5c47c419d833a0c3a163c2c5058d0ae63dd87f0813f026c04f8738856b23dc0da89c685632e9456c81b916c90a4e03f82928007176c00142af8b7232a2110c4a904410a9e0418344803705fc00d413d827a162a056c46901590886110855c853f0a34473429b871e0e3426c82f682a305440a44297975629941e68bb2852b2ebc4a28adb08d62e3a127c24f051d07860058623086a172a03ec07d072502ae0f080aa850f218424388628447149c2a140ab8156088a141c009032509fe3b3808f0e61099e1e383d084b3092412c8ace84c30ad43ae425b83a60a3426a424f8a2605a211ccad9174a06ec4a141c184d202f20b4c8df051d03c60e080f1054e0fac06a4141828205a2119c83b074a1d12105c0110b95080629f87e283d7101c2028768803b007437e41cf8f5e0ae43ad41898cea22b460a83251855053616488c481330c54264405980b233040ea8098826704cc144827f10a903e6180832281e3057c0b382a68133185435a804480b30d7427884ef01320ea420e80cf01d603e402c813f0b8e0c6c077c1690ad601fc22640598002003404c835d083a033c07c80ed075223fc02c40cf99b6052202cc0590299026607881eb06ba02640e78189075231a420e80ef002a033c2a540f191ce03c20f2c75705121d12078c09906ba03c43be81cf092612540f584ef09e2000400681e505b20a54143841d19090796105877d19b6000400682b1053e140a099c01f050620ba078c8e702660004006835d09e213bc0f58099092a124c66d80f10efa0a1c133823903ca096c275834e83cb096c5dd8a7b0a022f4c1288bd682670264249813281e30a5c0f282ae813307ac48d8099040203c416783df19c6093a078c20119ae02641ae81eb05b20984078823306a2338a130c2dd08e612f4195838507f90806100845b07de093e0228cc084030d746938c6f0efa026428f81eb09de13c410082cf042207bc60b80150af2338c02286248477104450c420181e208044738233808a093a100c473026719cc083409983d6026466b821481330d7428f81eb09de349c6378133013211c4119821519a2145c109413383d604cc10083ee82671df41ae84ef09e214b46938c6f1236147c0f580450476098422d8cd10936084c004800b08e207bc64a83c30792224c0994261808a03c4127c89309b908ee0f584730131080622d821483d70d74240800103d608ec27380f1039e147c48d86ff0402338c35a83c107be169408d83a9083a0fcc19e85c684030ef40228b5116d62b445b6824f003e1e6c3d687230402098211dc1eb06ba041c20e85d483d733040f584e701e2073c0228ce305361bf20f5ccc1086e07ac16d82d51982239c1ae84ef1a4e31bc3be8cdb09e2000402284db092a073c635800b0476235404282f083d733040f5843791ce10da0f5cd2718de07ac04285c689d724f45b7831f16e1099e133858689d30e8c17f878689bb1f243dc87cb0ebe14ec3e1434f869e007c141882c855f0a5c15742d186260c5421982d08993132444d88a0811713a4045405998ba01621b0c41d042d02061b0808089932f8c4908956897f01fc1a144ab895612fc1b3836917e512fe4f9836513e112d62b282d489572f945f0836b13d5092e28782fa83cb079412544a7800e0bda251c01d0f620a243e444898912204a21fc7cb0d661f120c8c191087d11e623985528537062c14d82d488df2b644a181b716c908ae04980910e2d02b626e80ad04550abe157824a809f11d402740ff938a03fc56644258a56109429240698cce01a4126825f16850d8616182c10f250aee15d82f6840b1aac1028361184e0d8c4ff424789e6323c1be4125824a111a106c20d048d0aee2b782ba88d300ec3044463828605a2208c57f08dd01a60348acc87cf1e74402848710050f561d6833c877717c421c8922854b054411e82a504250e661cc8ad114ae097c5b643b9803e0ee43d8848710750ee624588e4875f0eb41a1425984b20eba10bc3b913ae085c5c243b987720d941b389e287732ec41b489de8537229414d818a875f09345a943ad894e12aa1cec42b17290e662648a330723095453540c394c2097c5d44055818601521a5c39101090d261cc83490696278a1a4c3630692276a1ccc9dd172e0d5c5d3434b86962e72017c399170e2edc533802f16b10e660d98b21164e291c0178b30872314f427e413382661f0a1b7c36f0f2e122c3b2429385260e42178c0910b22249a176c2c5082108be1cd822e85970e641dd42ab80320aaa15bc2bf075900be1ea802e84130b2c104427b873a1a3a0d8c1b1117d097617083b88333170c0cc40678ace019a0e4c3e708560d0c00a842d078506460cb82ec80f70bc403d4133903e04cc4274001875e13dc12e87470cde1a640e4857708c60ebc25f870f04f601d400082110322011415b44638aee09742668699000212d4050842f84220d440f7435d86ba278c32289dc86bb0d745c08369174d0d761b1835d17110dd600781a286a3084414d8214869f09fc2f5432388f21f5a0d8c0250362221218dc8c506360d941b3889c863723a41b48898859316a446842b7916618d43124281903609ba13cc01904d1083e5af835d13a5077e44a83468277077c09d41cd839a23f41a78902839b0da41a8897c823f1a4c13740818efe)) (q (ReplayFast.packedGroup 6 0x53c0a4809505ea057c0b08119023a02ec17e8285103612dc67085850b660ebc20d839306160a6402a88a5003e1fb43f980450fcd034e18183050852129a062c0bd08260b4c06240cd854e0522062c57d029103060aa80bf80320ec205ec3bf0177104c10b40298052008c47b40a7888e052202fc7350fda017c3cd40a5885a10a41058622814709b40cb830e81430c8c0b840998eea1dbc00c87190ee217e43b5409780021cac27b83950c2a167400087310b8a0ea448684f50e4a1c9c3908097061a132c39486570cd20f5c1d983b50e5a10744dd837d010d025e000873309ee0264000873109a21c9c261809681331cc429c86a70bb21c8a04bc3950cd6196c1358724801f003c0048077803201da03ac02918b501be024879280d726cc47b81bb13c1012620583ff0f19011626384850d2a0a7419740338ee6101c4054019803204040224019803200cc0b08149006610742624033800200cc24e80750066006405e861f0142028c03587f501da03ac02480970876047a035c01900ea17ec68d80c480670114132835d008a01ac00c80bb00de03dc066813f006501be0228265008a006405d809900ea01bc644854102fa2294092406f808a01ac00c806f055600641698045017601d407d821b08c6045c218843d0a660f3c0794099820a01160628019008a03b40758361060e10c40e04049828a09e40a04045803217ec68d403d82be1e9447840398b360c5a00dc1cd0591006601e84c5007a32ac00c803d0072006c02280bf01f609942fa80c110821e8c11180a10092029c052818d0131029e000849d014d01160008019007a00e400d80c501f609942fa87a304460124069804501330304050806f00020262069c0c1014203144208265031902fe01e80c4814f0ac40908b65174a06cc59540a5800212741938851041d0266134823502fe07ba022c49d064e137201ec01b007a0b7c022806b00de02ec132821b075610743d18108808b00f401c88e7077e0d8201ec039003200f41328045083a22e42554045883a0eac01c801b007a099405d806f00d60064000803f0f460bfc4628109043500f60008019093a00e402281b1007a22e445b86390bf6067a022c0190072107401e875f0f8622e42038b66807b0eac01c80010032127430f8107077e00f201fc49d024603e45b4403d8d76011404c4039803600e440d8019020a18e43d18841007a14dc108403d8cb2128422f8889000e10e428681a3049d00e608280c5083a0e1408280bf017a03142108001083a02842ac80fd0072097400c849d0206006c10a821105660a8c27e81910b0a0fd429482f709fa000424e803d068a07ac1b3403d824600f410082ad077100f61b7875f0f22121c3c7403982be0c6a00ccd0d02c601d400c8107077e00fc01c8c69143a029c050815f007900fe03a80c50002006403a81d71a1a057c05080a702c6041c04480d3077e00f620e854a803301d406281031a1a029c05280a30142059c0b1815f0036108420e8385051a01d4000803d007e006410a821106560a8c27e80dd07ea096c04482fa807b340c18184e503a5006e00d810500ea000424e803d061200745b4412582f604da01ec01b00ea00f4080810500de05e46448001093a12ec0528125014e0284000818d0a5e0e641dc418d83321aba0bcc03d0181048e09185a6826f05e445d86d4824b31b4452842b0ab9048e4558286807b006c03a8c89003601d4000849d0036041403a800110820bcc01e8309024605ec32a800100ea0c24132884101f601bc03581a5024a04da091c8bb0c7e2e4201ec01b0176099442082f3083a041408080fb00ea01bc03580010152069401e88bb02f60426092826e807b00f41b388d9079e042413382ff14b503be28a81d6807b22c43af87c105961f1a00dc0bd014e028c30f80010036127418a803d020e08a41df82910b161d7c3e087c711620b2c3ce403d818a107421080010036127408180bd014e029430f85fb0ab20004091803d031a063c00584df01de09ba091c001017a156405180a5014e085c18a830510360c0c00584290856137c2b581a30aba14a44528300803702f40528559018a000400d855d044210cc2158439095a125c306828d0842141200dc0bd014e028c050861f0bf603140008421083a069c08383bf071a139c01c819500360b1c1bc8123056e0d921c6c3bf0bf600040eb808901a6152a0d3c0bd018a107414681a7070b0a1410b41a7818a107400081a71a06243c34985c6834f028c05281d3034e10a42198303023d0d9e3e887d70faa09ec3e6436582460f842288c0e863b146c63b42c78b0a12d42c642bd8ffe207c42b8861057a219215fc5630d350ade0ea80570639048e15b812284ef0afc160876c83df09dc1098215073a07ba13bc49d031a0c9c13b818b07cd048e163812284ef2e1c4f0827586d22ed2134c27504ee11f4358417f82fe211413443098c0e0f9c2c98488803317ec0e0817d02fe0064108837883ef07dc5008a2b06ca28920fbc1f718520d9c62741f786d60da461241f588c20c220bbc88f02ee0c94257401383ea07dc0094351889211142218b1a868b2894627835718850cae1a8847f085d0c06303863f06010c8e24283f68637041405e4301987a30d454c868316090bde3e087c7087e1d7a165c16d05950bc608c8c5f0a22) (ReplayFast.packedGroup 6 0xb3200ac0d5024a0e1c1d884d30099003609f80ad001a099400a835b002214bc0828013027e00fc036847b01ae22cc48b84bf07c2151c291823708720bfc43e887b05f60ed4546406d801a09942e3403f801a099400a835b020a00fc009813f002214bc4598917046e0f8409e83a111b50056006826501f600fc487849d00da12fc2e3400d818204fc01f8015093a0a7c4878d030112004c00c800d0b8e11ec19e8077097e14f422d806501dd030609f80ac802b04fc00a80ad881e1ae2028c39f0609005600a881b06b90056028831905f6002c00a8439060a0d0c1a34051807e004c09f801100a201c62e780cb065901461f08bad1772032c3dd814a807f00fc27b404d91061a3418c403f8b8a01c468184f918e6077a01ec547038a076a009c011023a107400980db08520c0c207841f00a200f41c58346807b004c06d84290606047420f801103da047c02b80f1027e019406b849900b21eec0ea803e8027047420e8057081e004420f8051015a03c409f815d02be046c0a1803d0246001c0268305020e05041f681310712042421581e7051a09c40ba84f30326085400980c08283047420f8011081e046c0918007060a171a028c0510626034408d856e823b04fc0a481450842004408d811d0246001c1828140828b081419a8749060a0c0c0af8119023a001c21583430535050601a826e827f0efc05d40ff82de23aa055c809101a32bc405407d8b1e01f2039c5c509e901b600c800d00e601b4055405180a20c5203dc0ff103e20a44128539028220ac09f80190e82207c01687a900221dec0b5839710320a2408a82c10c6e120428c86fb00f5050600c8741105220942da8818805b05bc016413f9046209c13d882481ff03fc41383a90b8a20640a0813f05860b0441580110ef5050626888f4827f00643a0816f10522064144863d0a72209207fc0190e82207c1d3882901420a2440c40c7818e158c07f413d9086109c43b4031852e00c453183c514d504de23680230d5900c614b83c707a62eb200bc017006103be00b80ee8263005c17840f1802e03c2092c017049503b600b80ec8247005c15d4121802e15aa08fc01708f1045e00b81c68213005c1d640ff802e0f5206dc0170aa5035e00b821a80a3005c0284065802e019206ac01701a9034600b8702818f005c2d840c1841a0ae2009c88f00260ee205ec73f011a1de205dc36106b902a600480a88157005c06840a9802a02aa03dc615002e17040d584f4808f062c09880c0806b0dfc168402f80f6086403d81f500f606a4644807b020202a405d807b006a06a40178193085a035c00b8019008d01f660b807c817706a432e807a805f06a403d8019005e2db45af8a5716a20944471813c8153041403dc0a913c202a403d81a90a5232e413a8cbe815301ec0d48529197232fc0da8b2f06d20ad2052c50b094101ee47b85290352252465c8369127d01e60df80a50325010e13b87ed058a1dfa016c48b017500960b986010cfe094c2a383d30ae61092001c25f0005005e0a68285005a234c0a686970086005c05e88bf005a234c2468025032e16b403c4017890202f4016854d0d5218c400b82b305c9005e054889101fe05840a38215002d010e07f88a3114e00b4469848d117a093400f402d805a232c06d8025008602f445f81970b5a041403cc1d302d100b601288a70086233c0d780ff1146097c01686710c0617bc2fe865f09fe0f34220837718f615c41ee8403025610544664043914e03fc451825f08a6042402188bd01b6232c0648078808703fc45180c7008501e61e686f88087009405e88bf020a221402188a701fe228c08483370bfa053422c825f08a600b416e82e118da2244054800700f61a9446488c7182e0bbc03c88b48213053433781ac81ff0efc0a640bd817a233c07f827d029a0594337810681ff1fd40a640bd85ba0b7c07f88bd0e9603fc45e836d1146036c465814d11a611142a38257017a1a7c3028173050a229a07fc14d01fe198c4698547048903fe451878301fe08dc46940ff8d2e053200bc099002e228a04bc547037a066a034c0970e5d012e064831c802f04b4460401380d2004c07f821d03fa005a01bc037009503e60e48c6d0012002c1dd40f781960c141818a2301e7002c2168cd4818b031420e80f2800700b419b86f90006180a079cb9b06ae0d4c51240c5818a0d8c0ff40c5818a286a06ec5c301b903b62c0823a81af035c15240eb8566096206ec5630e85033e1678262819b08ac04c808f0e3d01de1a182930679012e0258076818b0d5c61f40c1829e026205ec4ff090502ee2de828b067102560db845480bf114c0118255036e061202ac4490376106419283e4808b0c9402040318106086a00ec4571112126a008c09502aa01140ad8001017a0e542e1841300be00442c68ce10b0a0b4c2af81e9017600c4060816903f20154452801c8183011420980110b861614000800d055100c620980450022170c2c2859d0062104c05e80450022170c2c2815b019a19bc2e34031882602f40674011808a056c05e8413000200440188535014e0a0202fc04509a6170c170805f0a0e1bfc27a4011801a002c00883e8817705440a7405f8826163402282e119c2158406280bd09a624ac113401d803a1fbc00f873500be135a022c0bd02aa0e542e184130182))) (q (q (ReplayFast.packedGroup 6 0x21840068795010e00643ac816f005a005417680b91102055c0ac805d0c5618bc33486a30bee038c1ed8135064a16ec2a48115003d00b62e18423072a00643ac8087081201ec430887710e614e40168051001a1e540b7808905ce18dc315862f0a3218842fb85e50b1a01e416780b310b2210c02d810d045a04d442980df053d022608c887680f300643ac8159013a01e443888530266028a043c5bd10ed01e604d809d00f60674438406d89da312416a40678a8e0c94482404789ee17140068285000201cc2ce8cf7099a040c20e881b0cc2011c1818305085a002400580af022e0d0403283f1025212f416d40358a7200d2028c051001a1d92028c7db003a14e43ea80190e5e05ac3da852105820a2431b403380f2001c0f04015802a006439d83a31005005600a800d0131005600a881500321cec0958033012210744ee4033825600cc00c873b0122202c40988030a3a1a8440d8a28802b04ac00c873b012200cc2e180671016203c40883b500da200c480801500a213a2036c0190846005451040678256006439d80911016103440180e70d4100d62908636800b003400281eb0ec2102c3ec400580320fe40028407080200d439487c30faa007405082890f6500d63e987290f860e8c00e80350fa216f429c87cd013a0bb43d080cf0f6602ac06e82890a32035a01ac3a9018500163af801d0ec20fec3b183f905fe039c3ad8521006a0414080826301ba12ac05380890486001201ac0e70b86108c2b18035010e0afc03380970242246c0368188806b039c2e18423006a098c06e80ed0b15039e40d80dc81c719ac2f283d902b2054c05a40e192262822064c10314c901be1ca806e80db11dc03640c38b82108a049c83100ae0162046c0910e7a024c38e404b81ee07da00fc3cd0095007600f801d0fc216fc06480110ece05b407082e90c5e02341fc80c2811b038406480110ece02343e487d7080e0bfc5fe881b0b19038606480110a9e1d9a046c01d0fae0234159801f003a1f8400887671a2a18bc20380c3882e030a064c01d011b0034064401f803a1f843e483a70185007600e800d0ecd007600e801f0fc9007604687a702560004398827f01c200743e7809d01c610343eb87df021e0bfc3e440e3811a1e9c00e87cf00021cc4070812b04fe17143e480e319ee1eac1db85df0ca6061c3ee40e38f9202343d3801d0f9e0004095827f0fae101c3ee88ff061a281a00ec0010e620384095827f0b8a0ea42cc81130f560edc2f085f308460fe422587bf003a2452070c0010e620e6c17c87ce811b1f5c203800101c21f9439887c9074602343e783a90041023604682c5045e03cc25987df06661efc20684ec81c30004398816f055e18a434486130c5e19442fb808d040e0b1426080f10816082408882310662042c19b85570aaa097c1cd83a30bfa225c31d833b06e1007e3eb800d0ece15c43e4800105fe09fc00f852f0a46038c07083bf14d5038e2b8852f0a462812064c7e50ece00643f081fb0e61030e00c873081430e9c05040a5803e0b043c840978a16151202fc4d3099e13441ba837c807f302c604836b13ed0086010803f024a03e41a44023864a04da010cba1025a250c0108ba909fe01dc56c802308a6017c53080c301920f3404b85fd0c06180432f85ef0cfe0ddc074832907ba04ac2018571082a2e8a04bc05f14c201dc56c8021175204b4097833680bf040c0108077012a2e945d48ad908a604b44a18b650246017c5c085ff0b9a025c05240958fea0d7203bc28506b900865d0802100ee025408f8a60812b198c1ae407781ce04b44a18ad9004601dc2378b6501be02546818ba502e6180c2ed8241014b034c5c6407780422e84096810314c20f2c06483c717022e8c22e8d031966127c5d28b75014a01dc0758ad90472038a097c0c10471029603b80a480430084073ca610cc60492010c021024a11741428ad9049a127c5ab40219742032409689430042039c2f6860101822e94252846d17020a1456c412d84ca04965c0812385fa0d72052c0a5050a0812052c0a51742117c24f8cb30a5e2d5c5ba801104921e0408fc3cb050a2e0203bc9dd01be01dc0968ba319662dd208ec0c103ad024604780910131046e008880682330a2442140f382de02740f1863280ef01dc4ee4047842a011a038c36301ed01be1328d0301a60c1403880f306050126024840100dd0126024886881f700643aa4037835200dc01740a981520892078c40b02760f8a077cbb90a8e2ed206dc0c109ed02565b2894314c22e0404a8ba081af05bc31b40d58b7a03fa060c0c11a06085a060c41d1a060d72056c253072102ae0e782c104c1029e5478a9106d6268a044c07d0b06085a03ec50d08ba14c203bc12f14c101b61c18312809b2d6c56f824d14d100fe5d38ba306d62772018cb6706d6274a00bcd030b8d004e03f8016801b0064008813f002600341ca841d0842030400a803f07520134132828510360c141818d030e9217540a780090856057c08d82b30686163c1c9807d098601b401882bd02ee02aa036c03f0026003420e804d0e92057c08d813f0baa03041828009060610ac1a1807d050a0842026c361001900fe00c800d076200fc09f841d0842030447680a704dd00fe006841d018204fc05380110292053c08d811905ae09bc14283030856) (ReplayFast.packedGroup 6 0xc440828944800b099400381810522075c008800913c2003420e8005175d0046000800703020a440eb80510022008420e8013001200542a38030802b000400381810522075c02880110042004c20e813f002a274c4ef802513390056000800703020a440eb80510022008420e820306d6034c14a4013800e06040eb8291083a00145d9401189c60022003c2850002004c01080110012138c01f8015000e0c84020805080270a1420e89b315b60dac0044011850a2b72007c9e506d62eca006c3630041002e20e80208013002c5c483bf0011002e17e80ba801302ec142800b00122b7c6818949176a008c0698b9280172b7c534825f009a01f45dc4009817619bc003810516d61a5c07780630039001e33780368003001c00b800100120be40234009800e171a000c0070102001c2e380091a06001c03b8285001600240038001037a0014006841d00590036000800b037a001440d828506a2004c1df802701a6002427080ad0ce217fc2e6800d008a107461b400d9a06034c40d8013050a0efc013800b037a0d4400080ad001a001c270820306ae01546178547003900360098001001a119c070801c801b19c42ff85cd09c200d403c848f00ce2832005c0070026006c681800b047e0a14042892c8017001c009801b0002340c1a6881b003a151c482868b1771002600080090b8a004c03d803c80130084003801303ba0164037805a800f0be400080070026002c00680091a06016423a8053012a041a006c007002601ea005c007002613f400080091a0613bc02c807b009d002600586150b8a04241a080090609002e0038013000200ec02c4007801a030427b8395000213f4003821104fa0064270807309a6017c01780690f3201d400e806d01a9001e000804300ba13f400380330ada017c03082130016003402782d904e61704063400b800200ec003c00100c202a4003807f00ae0dec1a0400780860004007805d1972020c1be8341085610e40c980070016019407e828f024e08f401c80c10021020e021808300c9003e0e5842b001e0d02021c4fd00020a14009805900be01cc0e188e7009d00462e2858b09e60e54008403b80be01ca00cc043003213dc4528089003207c427e834b198600ec1c58086811300640f888a50696034c23980928033006402188a48033006427e81f1198600ec1c08001010e12e44c68cc0810f049c0324019810e000400681f10031021e4198087002623dc4ec805b063e0c944eb8d0313c1021e0f8803b09fa330c093838100ca274a042c0e511e502065b589d306ae2d8a000c0c10b3202040608599000217142ce801301a2162a040c285008e020203bc41d00ed0206009811c807f075c148803e80f703d409f810680ef031407b834506aa311201ac1b9006900f664881a0806b111401e40238376008a00cc019006901d600c80cc80d30064034406d8032027a02bc019015d0126271807080870e1420e8076808312c402b81d0807f13dc0284035811a0a2c1154011801a010413e801900221c6c3ab874502da0b043a780350ea1004601083a90082003413e816f007e16f400880a51239010600080210946004c473841d077e12aa01fc16f0002128c175862f0bca003401f885b00821e2201fc16f0002128c175862f0bca00440b78043008200fc42e40438f1617e43bf403f8bf220da008c7910082217a000c001018213dc1428360800300042e280868003003400880db072a030400082110b3213f42e3804307f2012401f82d8809303042ce881b1909010e00880db072a000410880c10b3213f420e88ee807f0fe4276804880030b6c16a85650002022c02d82b3007e18bc32d80c10b32020403d87570e7e1c6c3a685bd0b76186c3a98333081a01b2008c215002100fe17282e302de1d5a008c0430236000400881f30e6e05bc02d88050bba189c30b87e9013603040d484e1007e2b4c22489d500ea17fc2e6848f06b2119410f40118022010e02189d50002022a008c011100e02144ea8b7906ae2dca03dc16f00f603fc05a85bd0bc61e44316887881031cdc402807b01a9005607d886b002a020441d403f981627dc0448c0b018a00fc07c80cb180d02261b48bfe80270224009866f09ed004e04485c50b8e004c060824681130ea413285c50b8e004c1be80c109e900ce0df8032810317e44334041811e010202dc34f0182000413e800d0b8a166402d80870102079406081f102de026c006800109ee185403983950d6a130c0458197016a252c10f408181021cfa043c0c119ed02064108779103a02f404385bd058a0274319405b8102016c06085c519ee20841448816810300040f2405b84fa0d3c25180c10b3200040b7805b0ffa201404385bd001a05bc04580410812177c15980810ca6098c33b405b8136003407a80c101b6193c1ca861500e61ad468284c3032e087c30c85e5016e016c2488106810f021c00c81e4810f021c1d280b110d60a241194087872a036a03dc09b013a207203cc4490541018e142826503ad017619e833f08560a0a020c39b03b100b65858b1506ae26fa00fc04100c61a041cd8924802b022443b801f0c5e17dc31586a30b7a21cc006879500321d6406c8843027a0b0400a83f9081a04e443a401f8b7a00343ca879f1085005600c8759001a1e54047887710e614e42e18423072a)) (q (ReplayFast.packedGroup 2 0x9944d9806b0042276447b8029009201bc00f400586c6002a001cd03000201c400540019a06206c00089df06be00841a989db00562764142844f009626cc0078005020a23dc0358325027e26741e9800280030a141b58adb175e206c007800501920dac1b18021030617f400085c911de00ac5c780bf06e6) (ReplayFast.packedGroup 0 0x5d8009000200140008d030006110c142841d01a6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17486 : (runProg 6 (evenMask 217) (s17486,get4 s17486 0) p17486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h70 h76 h88 h90 h96 h100 h102 h108 h112 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u76 Z2275 76) 108) 112)
  have u106 := (R u112 (R u108 (R u76 Z2281 76) 108) 112)
  have u124 := (R u112 (R u108 (R u76 Z2287 76) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s17486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5377 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1094,(R Z6998 u70 70),Z1094,Z1094⟩,⟨(R u38 Z2357 38),Z7702,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3493⟩,⟨⟨(R u65 Z237 65),Z5962,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1399 32),Z7115,(R u32 Z1399 32),(R u32 Z1399 32)⟩,Z2647,Z3793⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z6728 u70 70),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1736,Z7258,Z1736,Z1736⟩,(R u49 Z2921 49),(R Z4418 u90 90)⟩,⟨⟨Z864,Z6863,Z864,Z864⟩,⟨Z2007,(R (R Z7524 u24 24) u88 88),Z2007,Z2007⟩,Z3216,(R (R Z5108 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5471 u100 100) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1171,(R Z7023 u70 70),Z1171,Z1171⟩,⟨(R u112 (R u108 Z2497 108) 112),(R Z7752 u118 118),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,Z3575⟩,⟨⟨(R u79 Z328 79),Z6102,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1481,Z7151,Z1481,Z1481⟩,(R u49 Z2706 49),Z3855⟩,⟨⟨(R u79 Z657 79),Z6751,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1824,(R (R Z7307 u24 24) u88 88),Z1824,Z1824⟩,Z2981,Z4769⟩,⟨⟨Z965,(R Z6890 u70 70),Z965,Z965⟩,⟨(R u38 Z2042 38),(R (R Z7546 u24 24) u88 88),(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R u127 Z3250 127),(R Z5201 u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z5564 u90 90) u124 124),Z88,Z88⟩,⟨Z1290,Z7050,Z1290,Z1290⟩,⟨Z2541,(R Z7801 u118 118),Z2541,Z2541⟩,Z3651⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (R Z6358 u24 24) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u32 Z1512 32),(R (R Z7188 u24 24) u88 88),(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R u38 Z2773 38),Z3986⟩,⟨⟨Z704,(R (R Z6797 u24 24) u88 88),Z704,Z704⟩,⟨(R Z1920 u102 102),Z7412,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3057 127),(R Z4806 u106 106)⟩,⟨⟨Z999,(R Z6914 u70 70),Z999,Z999⟩,⟨(R (R Z2133 u106 106) u107 107),Z7599,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,(R u127 Z3292 127),(R Z5269 u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5771 u100 100) u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1341,(R (R Z7088 u24 24) u88 88),Z1341,Z1341⟩,(R u113 Z2577 113),Z3699⟩,⟨⟨Z478,(R Z6594 u118 118),Z478,Z478⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7214 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2859,Z4254⟩,⟨⟨(R u79 Z749 79),Z6830,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1939 38),(R (R Z7503 u24 24) u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u127 Z3152 127),(R Z5066 u106 106)⟩,⟨⟨Z1052,(R (R (R Z6956 u24 24) u70 70) u88 88),Z1052,Z1052⟩,⟨Z2316,Z7648,Z2316,Z2316⟩,Z3393,(R Z5310 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5398 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1102 u24 24),(R Z7006 u70 70),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2367,Z7727,Z2367,Z2367⟩,Z3506⟩,⟨⟨(R u38 Z256 38),Z5998,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u32 Z1407 32),Z7127,(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2666,Z3823⟩,⟨⟨Z618,Z6732,Z618,Z618⟩,⟨(R (R Z1762 u100 100) u106 106),Z7264,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u113 Z2943 113),Z4466⟩,⟨⟨Z902,Z6870,Z902,Z902⟩,⟨Z2015,(R (R (R Z7529 u24 24) u88 88) u118 118),Z2015,Z2015⟩,Z3226,(R (R Z5150 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5492 u106 106) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1180 u88 88),(R Z7033 u70 70),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2525 113),(R Z7766 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3615⟩,⟨⟨(R u79 Z340 79),Z6194,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1494,Z7167,Z1494,Z1494⟩,(R u113 Z2739 113),Z3864⟩,⟨⟨Z669,Z6760,Z669,Z669⟩,⟨Z1831,(R (R Z7311 u24 24) u88 88),Z1831,Z1831⟩,Z2990,(R Z4777 u106 106)⟩,⟨⟨Z970,(R Z6898 u70 70),Z970,Z970⟩,⟨(R u112 Z2064 112),(R (R Z7551 u24 24) u88 88),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u127 Z3256 127),(R Z5215 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5579 u90 90) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1294,Z7065,Z1294,Z1294⟩,⟨(R u49 Z2545 49),(R Z7828 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3658⟩,⟨⟨(R u1 Z415 1),(R (R Z6370 u24 24) u88 88),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1516 32),Z7193,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u63 Z2820 63),Z4038⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R (R (R Z6804 u24 24) u88 88) u118 118),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u38 Z1927 38),(R Z7459 u118 118),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R Z3092 u44 44),(R (R Z4824 u90 90) u124 124)⟩,⟨⟨Z1006,(R Z6931 u70 70),Z1006,Z1006⟩,⟨Z2144,Z7612,Z2144,Z2144⟩,Z3318,(R (R Z5275 u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z5782 u100 100),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1356,(R (R (R Z7093 u24 24) u88 88) u118 118),Z1356,Z1356⟩,(R u49 Z2598 49),Z3719⟩,⟨⟨Z484,(R Z6694 u118 118),Z484,Z484⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z7220,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,(R Z2883 u24 24),Z4282⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z6840,(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u38 Z1943 38),(R (R Z7509 u24 24) u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u127 Z3163 127),Z5072⟩,⟨⟨Z1071,(R Z6970 u70 70),Z1071,Z1071⟩,⟨Z2327,Z7657,Z2327,Z2327⟩,Z3412,(R Z5317 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5409,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),(R Z7012 u70 70),(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2384,Z7734,Z2384,Z2384⟩,Z3527⟩,⟨⟨(R u38 Z263 38),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1447,(R Z7135 u118 118),Z1447,Z1447⟩,Z2671,Z3829⟩,⟨⟨(R u15 Z631 15),Z6736,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1788,Z7271,Z1788,Z1788⟩,(R u113 Z2953 113),(R (R Z4582 u100 100) u124 124)⟩,⟨⟨Z913,Z6880,Z913,Z913⟩,⟨(R Z2028 u111 111),(R (R Z7536 u24 24) u88 88),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u63 Z3232 63),(R (R Z5155 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5519 u90 90) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1259,Z7038,Z1259,Z1259⟩,⟨(R u113 Z2529 113),Z7776,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3619⟩,⟨⟨Z353,(R Z6226 u118 118),Z353,Z353⟩,⟨Z1499,Z7171,Z1499,Z1499⟩,(R Z2750 u118 118),Z3875⟩,⟨⟨Z690,(R (R Z6765 u24 24) u88 88),Z690,Z690⟩,⟨(R Z1844 u44 44),(R (R Z7319 u24 24) u88 88),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z4782 u124 124)⟩,⟨⟨Z978,(R Z6902 u70 70),Z978,Z978⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R (R Z7562 u24 24) u88 88) u118 118),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u127 (R Z3263 u111 111) 127),(R (R Z5225 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5615 u100 100) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1298,(R Z7080 u118 118),Z1298,Z1298⟩,⟨(R u49 Z2549 49),(R Z7852 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3677⟩,⟨⟨(R u65 Z440 65),(R (R (R Z6394 u24 24) u88 88) u118 118),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1536,(R (R Z7203 u24 24) u88 88),Z1536,Z1536⟩,(R u127 Z2840 127),Z4142⟩,⟨⟨(R u15 Z726 15),Z6814,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1931 38),(R (R Z7489 u24 24) u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R Z3097 u44 44),(R (R Z4862 u100 100) u107 107)⟩,⟨⟨(R Z1018 u88 88),(R Z6945 u70 70),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2154,(R Z7632 u118 118),Z2154,Z2154⟩,Z3325,(R (R Z5292 u106 106) u107 107)⟩⟩,⟨⟨⟨Z179,(R Z5820 u106 106),Z179,Z179⟩,⟨Z1371,Z7100,Z1371,Z1371⟩,(R u113 Z2622 113),Z3739⟩,⟨⟨Z512,(R Z6713 u70 70),Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7226,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2902,Z4302⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6847,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1949 38),(R (R Z7513 u24 24) u88 88),(R u38 Z1949 38),(R u38 Z1949 38)⟩,Z3177,(R Z5082 u107 107)⟩,⟨⟨Z1076,(R Z6978 u70 70),Z1076,Z1076⟩,⟨(R Z2342 u111 111),Z7677,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3420,(R (R Z5333 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5424 u90 90) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1141,(R Z7018 u70 70),Z1141,Z1141⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7745,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3542⟩,⟨⟨(R u15 Z305 15),(R Z6086 u70 70),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1471 u31 31),Z7142,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R Z2695 u124 124),Z3842⟩,⟨⟨(R u79 Z646 79),(R Z6746 u118 118),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1815 u100 100) u107 107),Z7291,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2965,Z4752⟩,⟨⟨Z922,(R Z6884 u70 70),Z922,Z922⟩,⟨(R u38 Z2033 38),(R (R Z7542 u24 24) u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u63 Z3241 63),Z5193⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5544 u90 90) u100 100) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1283 u90 90),Z7044,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2534 113),Z7793,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3641⟩,⟨⟨(R Z379 u24 24),Z6310,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u32 Z1503 32),Z7177,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u38 Z2767 38),Z3884⟩,⟨⟨Z695,Z6792,Z695,Z695⟩,⟨(R u38 Z1880 38),(R Z7397 u118 118),(R u38 Z1880 38),(R u38 Z1880 38)⟩,(R u63 Z3024 63),Z4791⟩,⟨⟨Z985,(R Z6906 u70 70),Z985,Z985⟩,⟨Z2108,(R (R (R Z7566 u24 24) u88 88) u118 118),Z2108,Z2108⟩,(R u63 (R u32 Z3268 32) 63),(R Z5237 u100 100)⟩⟩,⟨⟨⟨Z139,(R Z5690 u106 106),Z139,Z139⟩,⟨Z1305,(R (R Z7084 u24 24) u88 88),Z1305,Z1305⟩,(R u113 Z2570 113),Z3684⟩,⟨⟨(R u65 Z450 65),Z6542,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z7208 u24 24) u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u127 Z2849 127),(R Z4214 u100 100)⟩,⟨⟨(R u15 Z735 15),Z6820,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1935 38),(R (R Z7498 u24 24) u88 88),(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R u63 Z3127 63),(R Z4886 u106 106)⟩,⟨⟨Z1023,(R (R (R Z6950 u24 24) u70 70) u88 88),Z1023,Z1023⟩,⟨(R Z2212 u44 44),Z7643,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3352,(R Z5297 u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5851 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1392,Z7106,Z1392,Z1392⟩,(R u113 Z2633 113),Z3767⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z6721 u70 70),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7236 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2909 u88 88) u118 118),(R (R Z4413 u90 90) u124 124)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6855,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1999,(R (R (R Z7520 u24 24) u88 88) u118 118),Z1999,Z1999⟩,Z3201,(R Z5092 u100 100)⟩,⟨⟨Z1084,(R Z6991 u70 70),Z1084,Z1084⟩,⟨Z2348,Z7688,Z2348,Z2348⟩,Z3460,(R Z5342 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5379 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,(R (R Z6999 u70 70) u118 118),Z1095,Z1095⟩,⟨Z2358,Z7704,Z2358,Z2358⟩,Z3495⟩,⟨⟨(R u65 Z238 65),Z5970,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1401 32),Z7117,(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2656,Z3794⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z6729 u70 70) u118 118),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z7261,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,(R u49 Z2926 49),(R Z4446 u107 107)⟩,⟨⟨Z887,Z6866,Z887,Z887⟩,⟨Z2009,(R (R Z7525 u24 24) u88 88),Z2009,Z2009⟩,Z3222,(R (R Z5113 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5481 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1176 u88 88),(R Z7024 u70 70),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u112 (R (R Z2504 u80 80) u111 111) 112),Z7753,(R u112 (R (R Z2504 u80 80) u111 111) 112),(R u112 (R (R Z2504 u80 80) u111 111) 112)⟩,Z3589⟩,⟨⟨(R u79 Z331 79),(R (R Z6114 u24 24) u88 88),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1482,Z7155,Z1482,Z1482⟩,(R u49 Z2707 49),Z3860⟩,⟨⟨(R u79 Z658 79),Z6753,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1825,(R (R Z7308 u24 24) u88 88),Z1825,Z1825⟩,Z2984,(R Z4770 u90 90)⟩,⟨⟨Z966,(R Z6891 u70 70),Z966,Z966⟩,⟨(R u38 Z2043 38),(R (R Z7548 u24 24) u88 88),(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R u127 Z3252 127),(R Z5202 u107 107)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5569 u90 90) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1291,(R Z7051 u118 118),Z1291,Z1291⟩,⟨(R u49 Z2542 49),Z7812,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3652⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z6359 u24 24) u88 88),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u32 Z1513 32),Z7189,(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2806,Z3998⟩,⟨⟨Z707,(R (R Z6799 u24 24) u88 88),Z707,Z707⟩,⟨(R Z1922 u102 102),Z7422,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z3062 127),(R Z4813 u90 90)⟩,⟨⟨Z1000,(R (R Z6915 u70 70) u118 118),Z1000,Z1000⟩,⟨(R Z2134 u106 106),Z7604,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 (R u112 Z3293 112) 127),(R (R Z5270 u100 100) u106 106)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5772 u100 100) u106 106) u124 124),Z164,Z164⟩,⟨Z1343,(R (R Z7089 u24 24) u88 88),Z1343,Z1343⟩,Z2594,Z3703⟩,⟨⟨(R Z480 u12 12),(R Z6622 u118 118),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),Z7216,(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,Z2871,(R Z4258 u90 90)⟩,⟨⟨(R u79 Z751 79),Z6836,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1940 38),(R (R Z7504 u24 24) u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u127 Z3153 127),Z5068⟩,⟨⟨Z1053,(R (R (R (R Z6957 u24 24) u70 70) u88 88) u118 118),Z1053,Z1053⟩,⟨Z2318,Z7649,Z2318,Z2318⟩,Z3395,Z5311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5400 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1107,(R (R Z7007 u70 70) u118 118),Z1107,Z1107⟩,⟨(R u38 Z2368 38),(R Z7730 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3517⟩,⟨⟨(R u38 Z260 38),(R Z6022 u118 118),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u32 Z1412 32),Z7130,(R u32 Z1412 32),(R u32 Z1412 32)⟩,Z2667,Z3826⟩,⟨⟨(R u15 Z620 15),Z6733,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1765,Z7268,Z1765,Z1765⟩,(R u113 Z2946 113),(R Z4506 u124 124)⟩,⟨⟨Z903,Z6871,Z903,Z903⟩,⟨Z2016,(R (R Z7530 u24 24) u88 88),Z2016,Z2016⟩,(R Z3227 u118 118),(R (R Z5151 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5493 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1181,(R (R Z7034 u70 70) u118 118),Z1181,Z1181⟩,⟨(R u113 Z2526 113),Z7767,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3616⟩,⟨⟨(R u79 Z343 79),Z6198,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1495,(R Z7168 u118 118),Z1495,Z1495⟩,(R u113 Z2743 113),Z3866⟩,⟨⟨Z671,Z6761,Z671,Z671⟩,⟨Z1834,(R (R Z7313 u24 24) u88 88),Z1834,Z1834⟩,Z2991,(R Z4778 u107 107)⟩,⟨⟨Z972,(R (R Z6899 u70 70) u118 118),Z972,Z972⟩,⟨(R u112 Z2065 112),(R (R Z7553 u24 24) u88 88),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u127 Z3257 127),(R Z5220 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5584 u90 90) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1295,Z7069,Z1295,Z1295⟩,⟨(R u49 Z2546 49),(R Z7830 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3661⟩,⟨⟨(R u1 Z426 1),(R (R Z6378 u24 24) u88 88),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1520,Z7199,Z1520,Z1520⟩,(R u63 Z2826 63),(R Z4042 u124 124)⟩,⟨⟨(R Z720 u80 80),(R (R Z6805 u24 24) u88 88),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u38 Z1928 38),Z7460,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R Z3094 u44 44),(R Z4836 u124 124)⟩,⟨⟨Z1010,(R (R (R Z6932 u24 24) u70 70) u88 88),Z1010,Z1010⟩,⟨Z2145,Z7617,Z2145,Z2145⟩,Z3319,(R Z5276 u100 100)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5786 u100 100) u124 124),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1364 u31 31),(R (R Z7094 u24 24) u88 88),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u49 Z2606 49),Z3722⟩,⟨⟨(R u76 Z486 76),Z6698,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z7221,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,(R Z2884 u24 24),(R Z4286 u106 106)⟩,⟨⟨(R u15 Z760 15),Z6841,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1944 38),(R (R (R Z7510 u24 24) u88 88) u118 118),(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u127 Z3165 127),(R Z5074 u90 90)⟩,⟨⟨Z1072,(R Z6972 u70 70),Z1072,Z1072⟩,⟨Z2328,Z7659,Z2328,Z2328⟩,Z3413,(R Z5327 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5415 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R Z7013 u70 70),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨(R u112 Z2390 112),Z7738,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3528⟩,⟨⟨(R u38 Z267 38),(R Z6062 u70 70),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1464,Z7137,Z1464,Z1464⟩,Z2680,Z3830⟩,⟨⟨(R u15 Z633 15),Z6737,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1812 u100 100) u107 107),Z7277,(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,(R u113 Z2955 113),Z4706⟩,⟨⟨(R Z914 u90 90),(R Z6881 u118 118),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2029 u111 111),(R (R (R Z7537 u24 24) u88 88) u118 118),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u63 Z3233 63),(R Z5156 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5530 u90 90) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1260,(R (R Z7039 u24 24) u88 88),Z1260,Z1260⟩,⟨(R u113 Z2530 113),Z7779,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3620⟩,⟨⟨Z375,(R (R Z6238 u24 24) u88 88),Z375,Z375⟩,⟨Z1500,(R Z7172 u118 118),Z1500,Z1500⟩,(R u38 Z2756 38),Z3878⟩,⟨⟨Z691,Z6778,Z691,Z691⟩,⟨Z1871,Z7332,Z1871,Z1871⟩,(R (R Z3016 u90 90) u106 106),Z4783⟩,⟨⟨Z979,(R (R (R Z6903 u24 24) u70 70) u88 88),Z979,Z979⟩,⟨Z2083,(R (R Z7563 u24 24) u88 88),Z2083,Z2083⟩,Z3264,(R (R Z5228 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5635 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1302,Z7081,Z1302,Z1302⟩,(R u49 Z2550 49),Z3680⟩,⟨⟨(R u65 Z441 65),(R (R Z6398 u24 24) u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1546,(R (R Z7204 u24 24) u88 88),Z1546,Z1546⟩,(R u127 Z2841 127),Z4186⟩,⟨⟨(R u15 Z727 15),Z6817,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1932 38),(R (R Z7490 u24 24) u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,Z3124,(R Z4863 u100 100)⟩,⟨⟨(R Z1019 u88 88),(R (R (R Z6947 u24 24) u70 70) u88 88),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2155,Z7633,Z2155,Z2155⟩,Z3327,(R Z5293 u106 106)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5840 u106 106) u107 107),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1376,Z7103,Z1376,Z1376⟩,(R u113 Z2623 113),Z3756⟩,⟨⟨(R u15 Z531 15),(R Z6714 u70 70),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7227,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2906 u118 118),(R Z4306 u124 124)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6849,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,(R (R Z7514 u24 24) u88 88),Z1977,Z1977⟩,Z3194,Z5085⟩,⟨⟨Z1081,(R (R Z6980 u70 70) u118 118),Z1081,Z1081⟩,⟨(R Z2344 u111 111),(R Z7683 u118 118),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3452,(R Z5337 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5429 u90 90) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1142,(R Z7019 u70 70),Z1142,Z1142⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7746 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3543⟩,⟨⟨(R u15 Z308 15),(R Z6090 u70 70),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1478,(R Z7143 u118 118),Z1478,Z1478⟩,(R (R Z2697 u100 100) u124 124),Z3847⟩,⟨⟨(R u79 Z647 79),Z6747,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1819,(R Z7292 u118 118),Z1819,Z1819⟩,Z2968,(R Z4758 u100 100)⟩,⟨⟨Z941,(R Z6886 u70 70),Z941,Z941⟩,⟨(R u38 Z2034 38),(R (R Z7543 u24 24) u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u63 (R Z3247 u31 31) 63),(R Z5194 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5548 u90 90) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1285 u90 90),Z7045,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2536 113),(R Z7794 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3642⟩,⟨⟨Z386,(R Z6342 u118 118),Z386,Z386⟩,⟨(R u32 Z1504 32),Z7180,(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2768,Z3885⟩,⟨⟨Z696,(R (R Z6794 u24 24) u88 88),Z696,Z696⟩,⟨Z1897,(R (R Z7400 u24 24) u88 88),Z1897,Z1897⟩,(R u63 Z3025 63),Z4796⟩,⟨⟨Z986,(R Z6907 u70 70),Z986,Z986⟩,⟨Z2128,Z7567,Z2128,Z2128⟩,(R u63 Z3269 63),(R Z5240 u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5761 u100 100) u106 106),Z141,Z141⟩,⟨Z1306,(R (R Z7085 u24 24) u88 88),Z1306,Z1306⟩,(R u113 Z2571 113),Z3686⟩,⟨⟨(R u65 Z452 65),Z6558,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z7211 u24 24) u88 88),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R u127 Z2850 127),(R Z4226 u106 106)⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z6826,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u38 Z1936 38),(R (R (R Z7499 u24 24) u88 88) u118 118),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u63 Z3128 63),(R Z5059 u90 90)⟩,⟨⟨Z1025,(R (R (R Z6951 u24 24) u70 70) u88 88),Z1025,Z1025⟩,⟨(R Z2214 u44 44),Z7644,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3357,(R Z5300 u107 107)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5862 u107 107) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1393,Z7107,Z1393,Z1393⟩,(R u113 Z2634 113),Z3771⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z6722 u70 70),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7245,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2910 u88 88),(R (R Z4414 u90 90) u124 124)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6860,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2001,(R (R Z7521 u24 24) u88 88),Z2001,Z2001⟩,Z3202,(R Z5095 u106 106)⟩,⟨⟨Z1085,(R Z6993 u70 70),Z1085,Z1085⟩,⟨(R u38 Z2353 38),Z7689,(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3465,(R Z5350 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5380 u100 100) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1096,(R Z7000 u70 70),Z1096,Z1096⟩,⟨(R u38 Z2365 38),Z7708,(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3496⟩,⟨⟨(R u65 Z239 65),(R (R Z5974 u24 24) u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1403,Z7125,Z1403,Z1403⟩,Z2664,Z3799⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z6730 u70 70),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z7262,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,(R u49 Z2932 49),Z4458⟩,⟨⟨Z888,(R Z6867 u118 118),Z888,Z888⟩,⟨Z2010,(R (R Z7527 u24 24) u88 88),Z2010,Z2010⟩,(R Z3224 u118 118),(R Z5114 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5488 u106 106) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1177 u88 88),(R Z7031 u70 70),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2511 49),Z7763,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3613⟩,⟨⟨(R u79 Z334 79),Z6174,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1490,(R Z7156 u118 118),Z1490,Z1490⟩,(R u49 Z2719 49),Z3861⟩,⟨⟨(R u79 Z659 79),Z6756,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1828,(R (R Z7309 u24 24) u88 88),Z1828,Z1828⟩,Z2988,(R Z4774 u100 100)⟩,⟨⟨Z967,(R Z6892 u70 70),Z967,Z967⟩,⟨(R u38 Z2046 38),(R (R Z7549 u24 24) u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u127 Z3253 127),Z5205⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5570 u90 90) u106 106) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1292,Z7052,Z1292,Z1292⟩,⟨(R u49 Z2543 49),(R Z7815 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3653⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R (R Z6362 u24 24) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u32 Z1514 32),Z7190,(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u63 Z2814 63),Z4002⟩,⟨⟨Z716,(R (R Z6802 u24 24) u88 88),Z716,Z716⟩,⟨Z1923,Z7423,Z1923,Z1923⟩,(R (R Z3068 u107 107) u124 124),(R (R Z4816 u90 90) u100 100)⟩,⟨⟨Z1004,(R Z6916 u70 70),Z1004,Z1004⟩,⟨Z2142,Z7606,Z2142,Z2142⟩,(R u127 (R u112 Z3298 112) 127),(R Z5272 u100 100)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5773 u100 100) u106 106),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1350,(R (R Z7091 u24 24) u88 88),Z1350,Z1350⟩,(R u49 Z2595 49),Z3704⟩,⟨⟨(R Z481 u12 12),Z6650,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),Z7218,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,Z2880,Z4262⟩,⟨⟨(R u79 Z752 79),Z6838,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1941 38),(R (R Z7505 u24 24) u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u127 Z3154 127),Z5070⟩,⟨⟨Z1058,(R (R (R Z6958 u24 24) u70 70) u88 88),Z1058,Z1058⟩,⟨Z2319,(R Z7650 u118 118),Z2319,Z2319⟩,Z3397,(R Z5312 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5402 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1123 u70 70) u88 88),(R Z7008 u70 70),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨(R u112 Z2377 112),Z7731,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3524⟩,⟨⟨Z261,(R Z6034 u70 70),Z261,Z261⟩,⟨(R u76 Z1428 76),Z7131,(R u76 Z1428 76),(R u76 Z1428 76)⟩,Z2669,Z3827⟩,⟨⟨(R u15 Z621 15),(R (R Z6734 u24 24) u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1770,Z7269,Z1770,Z1770⟩,(R u113 Z2947 113),Z4510⟩,⟨⟨(R Z911 u90 90),Z6873,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z2025 u111 111),(R (R Z7532 u24 24) u88 88),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R Z3228 u118 118),(R Z5152 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5511 u90 90) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1236,(R Z7035 u70 70),Z1236,Z1236⟩,⟨(R u113 Z2527 113),(R Z7768 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3617⟩,⟨⟨(R u79 Z346 79),Z6210,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1496,Z7169,Z1496,Z1496⟩,(R u113 Z2744 113),Z3868⟩,⟨⟨Z688,(R Z6762 u118 118),Z688,Z688⟩,⟨Z1837,(R (R Z7317 u24 24) u88 88),Z1837,Z1837⟩,(R (R Z3013 u90 90) u124 124),Z4779⟩,⟨⟨Z973,(R Z6900 u70 70),Z973,Z973⟩,⟨Z2066,(R (R Z7556 u24 24) u88 88),Z2066,Z2066⟩,(R u127 Z3259 127),(R Z5222 u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5586 u90 90) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1296,Z7071,Z1296,Z1296⟩,⟨(R u49 Z2547 49),(R Z7832 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3671⟩,⟨⟨(R u65 Z434 65),(R (R Z6386 u24 24) u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1534,Z7201,Z1534,Z1534⟩,(R u127 Z2834 127),Z4126⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z6810,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u38 Z1929 38),Z7487,(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R Z3095 u44 44),(R Z4860 u100 100)⟩,⟨⟨Z1012,(R Z6935 u70 70),Z1012,Z1012⟩,⟨Z2146,Z7620,Z2146,Z2146⟩,Z3320,(R Z5285 u106 106)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z5787 u100 100),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1366 u31 31),Z7096,(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u49 Z2609 49),Z3733⟩,⟨⟨(R u76 Z496 76),(R Z6702 u118 118),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7224,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2885 u24 24),(R Z4290 u107 107)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z6845,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 Z1945 38),(R (R Z7511 u24 24) u88 88),(R u38 Z1945 38),(R u38 Z1945 38)⟩,(R u127 Z3166 127),(R Z5078 u100 100)⟩,⟨⟨Z1074,(R Z6974 u70 70),Z1074,Z1074⟩,⟨Z2330,(R Z7665 u118 118),Z2330,Z2330⟩,Z3417,(R (R Z5330 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5416,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R Z7014 u70 70) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨(R (R Z2399 u102 102) u106 106),Z7740,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3531⟩,⟨⟨Z300,(R Z6066 u70 70),Z300,Z300⟩,⟨Z1465,Z7138,Z1465,Z1465⟩,Z2686,Z3831⟩,⟨⟨(R u15 Z634 15),Z6740,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7288 u118 118),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u113 Z2956 113),(R Z4730 u124 124)⟩,⟨⟨(R Z915 u90 90),Z6882,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2030,(R (R Z7538 u24 24) u88 88),Z2030,Z2030⟩,(R u63 Z3234 63),(R Z5175 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5531 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1273,Z7040,Z1273,Z1273⟩,⟨(R u113 Z2531 113),Z7784,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3632⟩,⟨⟨(R Z377 u24 24),(R (R Z6294 u24 24) u88 88),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u32 Z1501 32),Z7173,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u38 Z2761 38),Z3880⟩,⟨⟨Z692,(R (R Z6779 u24 24) u88 88),Z692,Z692⟩,⟨(R u38 Z1873 38),Z7369,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R (R (R Z3017 u90 90) u106 106) u124 124),(R Z4785 u90 90)⟩,⟨⟨Z980,(R Z6904 u70 70),Z980,Z980⟩,⟨Z2084,(R (R (R Z7564 u24 24) u88 88) u118 118),Z2084,Z2084⟩,(R u63 Z3265 63),(R Z5232 u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5636 u106 106) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1303,(R (R Z7082 u24 24) u88 88),Z1303,Z1303⟩,(R u49 Z2551 49),Z3682⟩,⟨⟨(R u65 Z447 65),Z6414,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z7205 u24 24) u88 88),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u127 Z2846 127),Z4190⟩,⟨⟨(R u15 Z728 15),Z6818,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1933 38),(R (R Z7491 u24 24) u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u63 Z3125 63),(R Z4865 u100 100)⟩,⟨⟨(R Z1021 u88 88),(R (R (R Z6948 u24 24) u70 70) u88 88),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2156,Z7634,Z2156,Z2156⟩,Z3328,(R Z5295 u106 106)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5844 u106 106),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1388,Z7104,Z1388,Z1388⟩,(R u113 Z2624 113),Z3763⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z6716 u70 70),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7230,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2907 u88 88) u118 118),Z4310⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6850,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1978,(R (R Z7515 u24 24) u88 88),Z1978,Z1978⟩,Z3195,(R Z5086 u124 124)⟩,⟨⟨Z1082,(R Z6981 u70 70),Z1082,Z1082⟩,⟨(R Z2345 u111 111),Z7686,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3455,(R (R Z5338 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5465 u100 100),Z35,Z35⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z7020 u70 70) u118 118),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u112 (R u108 Z2491 108) 112),Z7750,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,Z3553⟩,⟨⟨(R u15 Z309 15),(R (R Z6094 u70 70) u118 118),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1479,Z7144,Z1479,Z1479⟩,(R (R Z2698 u100 100) u124 124),Z3848⟩,⟨⟨(R u79 Z648 79),Z6749,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1821,(R (R Z7293 u24 24) u88 88),Z1821,Z1821⟩,Z2977,(R Z4766 u124 124)⟩,⟨⟨Z948,(R (R (R Z6887 u24 24) u70 70) u88 88),Z948,Z948⟩,⟨Z2036,(R (R (R Z7544 u24 24) u88 88) u118 118),Z2036,Z2036⟩,(R u127 Z3248 127),(R Z5198 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5549 u90 90) u100 100) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1286 u90 90),Z7046,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2538 113),Z7795,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3644⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (R Z6350 u24 24) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1509,Z7185,Z1509,Z1509⟩,(R u38 Z2769 38),Z3978⟩,⟨⟨Z697,(R (R Z6795 u24 24) u88 88),Z697,Z697⟩,⟨(R Z1918 u102 102),(R (R Z7408 u24 24) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u63 Z3037 63),(R Z4797 u124 124)⟩,⟨⟨Z990,(R Z6908 u70 70),Z990,Z990⟩,⟨(R (R Z2130 u106 106) u107 107),Z7587,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,(R u63 (R u32 Z3271 32) 63),(R Z5245 u124 124)⟩⟩,⟨⟨⟨Z154,(R (R Z5762 u100 100) u107 107),Z154,Z154⟩,⟨Z1307,(R (R Z7086 u24 24) u88 88),Z1307,Z1307⟩,(R u113 Z2575 113),Z3688⟩,⟨⟨Z455,(R Z6562 u118 118),Z455,Z455⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7212 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2852 127),Z4242⟩,⟨⟨(R u79 Z747 79),Z6828,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1937 38),(R (R Z7500 u24 24) u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u63 Z3140 63),Z5061⟩,⟨⟨Z1048,(R (R (R Z6952 u24 24) u70 70) u88 88),Z1048,Z1048⟩,⟨Z2295,Z7645,Z2295,Z2295⟩,Z3359,(R (R Z5301 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5868 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1394,Z7108,Z1394,Z1394⟩,(R u113 Z2635 113),Z3773⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z6723 u70 70),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1712,Z7247,Z1712,Z1712⟩,(R (R Z2911 u88 88) u118 118),(R (R Z4415 u90 90) u124 124)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6861 u118 118),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2002,(R (R Z7522 u24 24) u88 88),Z2002,Z2002⟩,Z3203,(R Z5103 u90 90)⟩,⟨⟨Z1086,(R Z6994 u70 70),Z1086,Z1086⟩,⟨Z2355,Z7693,Z2355,Z2355⟩,Z3488,(R Z5374 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5381 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1100 u24 24),(R Z7005 u70 70),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u38 Z2366 38),Z7720,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3500⟩,⟨⟨(R u38 Z251 38),Z5994,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u32 Z1405 32),(R Z7126 u118 118),(R u32 Z1405 32),(R u32 Z1405 32)⟩,Z2665,Z3800⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z6731,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z7263 u118 118),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u113 Z2940 113),(R Z4462 u124 124)⟩,⟨⟨Z889,Z6868,Z889,Z889⟩,⟨Z2013,(R (R Z7528 u24 24) u88 88),Z2013,Z2013⟩,(R Z3225 u118 118),Z5137⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5491 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1179 u88 88),(R (R Z7032 u70 70) u118 118),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2524 49),(R Z7764 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3614⟩,⟨⟨(R u79 Z335 79),(R (R Z6178 u24 24) u88 88),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1492,Z7157,Z1492,Z1492⟩,(R u113 Z2738 113),Z3863⟩,⟨⟨(R u79 Z660 79),Z6757,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1830,(R (R Z7310 u24 24) u88 88),Z1830,Z1830⟩,Z2989,Z4776⟩,⟨⟨Z969,(R Z6893 u70 70),Z969,Z969⟩,⟨Z2049,(R (R (R Z7550 u24 24) u88 88) u118 118),Z2049,Z2049⟩,(R u127 Z3254 127),(R Z5206 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5575 u90 90) u107 107) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1293,(R (R Z7054 u24 24) u88 88),Z1293,Z1293⟩,⟨(R u49 Z2544 49),Z7820,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3654⟩,⟨⟨(R u1 Z414 1),(R (R Z6366 u24 24) u88 88),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1515 32),Z7191,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u63 Z2815 63),(R Z4010 u100 100)⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R (R Z6803 u24 24) u88 88),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u38 Z1925 38),Z7443,(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3086,(R (R Z4819 u90 90) u106 106)⟩,⟨⟨Z1005,(R (R (R Z6918 u24 24) u70 70) u88 88),Z1005,Z1005⟩,⟨Z2143,Z7611,Z2143,Z2143⟩,Z3317,(R Z5274 u100 100)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5776 u100 100) u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1355,(R (R Z7092 u24 24) u88 88),Z1355,Z1355⟩,(R u49 Z2597 49),Z3706⟩,⟨⟨(R Z483 u12 12),(R Z6666 u118 118),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z7219,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R Z2882 u24 24),Z4266⟩,⟨⟨(R u79 Z754 79),Z6839,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1942 38),(R (R Z7508 u24 24) u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u127 Z3162 127),(R Z5071 u124 124)⟩,⟨⟨Z1070,(R Z6961 u70 70),Z1070,Z1070⟩,⟨Z2326,Z7651,Z2326,Z2326⟩,Z3399,(R Z5313 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5405 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z7009 u70 70),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u112 Z2378 112),(R Z7732 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3525⟩,⟨⟨(R u38 Z262 38),(R Z6042 u70 70),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z7133,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,Z2670,Z3828⟩,⟨⟨(R u15 Z622 15),Z6735,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1772,(R Z7270 u118 118),Z1772,Z1772⟩,(R u113 Z2952 113),(R (R Z4561 u100 100) u106 106)⟩,⟨⟨(R Z912 u90 90),(R Z6879 u118 118),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R Z2027 u111 111),(R (R Z7535 u24 24) u88 88),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R Z3229 u118 118),(R Z5154 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5514 u90 90) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1247,(R (R Z7036 u70 70) u118 118),Z1247,Z1247⟩,⟨(R u113 Z2528 113),Z7775,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3618⟩,⟨⟨Z349,Z6222,Z349,Z349⟩,⟨Z1497,(R Z7170 u118 118),Z1497,Z1497⟩,(R u113 Z2745 113),Z3874⟩,⟨⟨Z689,Z6763,Z689,Z689⟩,⟨(R Z1839 u44 44),(R (R (R Z7318 u24 24) u88 88) u118 118),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R (R (R Z3014 u90 90) u106 106) u124 124),Z4781⟩,⟨⟨Z974,(R Z6901 u70 70),Z974,Z974⟩,⟨(R u112 Z2076 112),(R (R Z7561 u24 24) u88 88),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u127 Z3261 127),(R Z5223 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5610 u100 100) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1297,Z7079,Z1297,Z1297⟩,⟨(R u49 Z2548 49),(R Z7849 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3672⟩,⟨⟨(R u65 Z437 65),(R (R Z6390 u24 24) u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1535,(R (R Z7202 u24 24) u88 88),Z1535,Z1535⟩,(R u127 Z2837 127),(R Z4134 u90 90)⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z6812,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨(R u38 Z1930 38),(R Z7488 u118 118),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R Z3096 u44 44),(R (R Z4861 u100 100) u106 106)⟩,⟨⟨(R Z1017 u88 88),(R Z6937 u70 70),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2153,Z7631,Z2153,Z2153⟩,Z3324,(R Z5290 u124 124)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5788 u100 100) u124 124),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1369,Z7098,Z1369,Z1369⟩,(R u113 Z2621 113),Z3735⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z6710 u118 118),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7225 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2891,Z4294⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z6846 u118 118),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u38 Z1946 38),(R (R Z7512 u24 24) u88 88),(R u38 Z1946 38),(R u38 Z1946 38)⟩,Z3175,(R Z5081 u106 106)⟩,⟨⟨Z1075,(R Z6975 u70 70),Z1075,Z1075⟩,⟨Z2341,(R Z7671 u118 118),Z2341,Z2341⟩,Z3418,(R Z5332 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5421 u90 90) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,(R Z7016 u70 70),Z1129,Z1129⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7741,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3536⟩,⟨⟨(R u15 Z302 15),(R Z6070 u70 70),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1470 u31 31),Z7141,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R (R Z2694 u100 100) u124 124),Z3832⟩,⟨⟨(R u79 Z645 79),Z6745,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1814 u100 100),(R Z7290 u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u113 Z2958 113),Z4751⟩,⟨⟨Z917,(R Z6883 u118 118),Z917,Z917⟩,⟨(R u38 Z2031 38),(R (R Z7539 u24 24) u88 88),(R u38 Z2031 38),(R u38 Z2031 38)⟩,(R u63 Z3238 63),(R Z5190 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5543 u90 90) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1282 u90 90),Z7042,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2533 113),(R Z7792 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3639⟩,⟨⟨(R Z378 u24 24),Z6302,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u32 Z1502 32),(R (R Z7174 u24 24) u88 88),(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2762,Z3881⟩,⟨⟨Z694,(R Z6791 u118 118),Z694,Z694⟩,⟨(R u38 Z1874 38),Z7396,(R u38 Z1874 38),(R u38 Z1874 38)⟩,Z3018,(R Z4789 u100 100)⟩,⟨⟨Z984,(R Z6905 u70 70),Z984,Z984⟩,⟨Z2089,(R (R Z7565 u24 24) u88 88),Z2089,Z2089⟩,(R u63 Z3266 63),(R (R Z5233 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5665 u100 100) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1304,(R (R Z7083 u24 24) u88 88),Z1304,Z1304⟩,(R u113 Z2569 113),Z3683⟩,⟨⟨(R u65 Z449 65),(R Z6486 u118 118),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z7206 u24 24) u88 88),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u127 Z2847 127),Z4202⟩,⟨⟨(R u15 Z732 15),Z6819,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1934 38),(R (R Z7494 u24 24) u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u63 Z3126 63),(R (R Z4866 u100 100) u124 124)⟩,⟨⟨(R Z1022 u88 88),(R (R (R Z6949 u24 24) u70 70) u88 88),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2210 u44 44),Z7642,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3351,(R (R Z5296 u106 106) u124 124)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5850 u106 106) u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1390,(R Z7105 u118 118),Z1390,Z1390⟩,(R u113 Z2632 113),Z3765⟩,⟨⟨(R u76 Z593 76),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7235,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2908 u88 88) u118 118),(R Z4374 u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6853,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1998,(R (R Z7518 u24 24) u88 88),Z1998,Z1998⟩,Z3200,Z5087⟩,⟨⟨Z1083,(R Z6989 u70 70),Z1083,Z1083⟩,⟨(R Z2347 u111 111),(R Z7687 u118 118),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3456,(R Z5339 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5466 u100 100) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z7021 u70 70),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u112 (R u108 Z2492 108) 112),Z7751,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,Z3560⟩,⟨⟨(R u15 Z320 15),(R Z6098 u70 70),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1480,(R Z7150 u118 118),Z1480,Z1480⟩,(R (R Z2699 u100 100) u124 124),Z3849⟩,⟨⟨(R u79 Z656 79),(R (R Z6750 u24 24) u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1822,Z7296,Z1822,Z1822⟩,Z2978,Z4768⟩,⟨⟨Z964,(R Z6888 u70 70),Z964,Z964⟩,⟨Z2040,(R (R Z7545 u24 24) u88 88),Z2040,Z2040⟩,(R u127 Z3249 127),Z5200⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z5550 u90 90) u100 100),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1287,Z7049,Z1287,Z1287⟩,⟨(R u113 Z2540 113),Z7800,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3647⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z6354 u24 24) u88 88),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u32 Z1511 32),(R Z7186 u118 118),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u38 Z2770 38),Z3982⟩,⟨⟨Z703,(R (R Z6796 u24 24) u88 88),Z703,Z703⟩,⟨(R Z1919 u102 102),(R (R (R Z7409 u24 24) u88 88) u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3042,(R Z4803 u100 100)⟩,⟨⟨Z998,(R Z6913 u70 70),Z998,Z998⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7595 u118 118),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,(R u63 (R u32 Z3273 32) 63),(R Z5256 u124 124)⟩⟩,⟨⟨⟨Z160,(R (R Z5766 u100 100) u124 124),Z160,Z160⟩,⟨Z1308,(R (R Z7087 u24 24) u88 88),Z1308,Z1308⟩,(R u113 Z2576 113),Z3697⟩,⟨⟨Z459,Z6578,Z459,Z459⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z7213 u24 24) u88 88) u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2855,(R Z4246 u124 124)⟩,⟨⟨(R u79 Z748 79),Z6829,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1938 38),(R (R Z7502 u24 24) u88 88),(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R u127 Z3151 127),(R Z5063 u100 100)⟩,⟨⟨Z1051,(R (R (R Z6955 u24 24) u70 70) u88 88),Z1051,Z1051⟩,⟨Z2300,Z7646,Z2300,Z2300⟩,Z3392,(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5954 u70 70),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1395 32),Z7112,(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u113 Z2636 113),Z3774⟩,⟨⟨(R u76 Z605 76),(R Z6727 u70 70),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u38 Z1723 38),Z7257,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u49 Z2920 49),(R (R Z4416 u90 90) u124 124)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6862,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2004,(R (R Z7523 u24 24) u88 88),Z2004,Z2004⟩,Z3210,(R (R Z5105 u90 90) u100 100)⟩,⟨⟨Z1093,(R Z6997 u70 70),Z1093,Z1093⟩,⟨(R u38 Z2356 38),Z7694,(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3489,(R (R Z5375 u100 100) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17486 ok17486)
