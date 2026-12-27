import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s39455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 990900775847247908) (lf 57349)) (node (lf 1319055) (lf 1080949679992504348) (lf 1319055) (lf 1319055)) (node (lf 981897982089117834) (lf 666609717040283660) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1925291) (lf 9002641686692668473352) (lf 1925291) (lf 1925291))) (node (node (lf 79791760605869320014209028) (lf 3318163) (lf 7231952437086679138354) (lf 79791760605869320014209028)) (node (lf 10994736874783047434250) (lf 8265096200508301541416) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14295916741) (lf 1098983322371915796) (lf 14295916741) (lf 14295916741)) (node (lf 112434676543674628493180980) (lf 8560172030501967134728) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10035244966473436856328) (lf 14631329882) (lf 8560199085085080240196) (lf 10035244966473436856328)) (node (lf 93091568007182266614972436) (lf 136351656640566) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6510321755) (lf 120952655151152) (lf 6510321755) (lf 6510321755)) (node (lf 16980598971) (lf 7748479264659274694668) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345598984) (lf 85765396856856) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980091037) (lf 1135026961187029064) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 1004413780731969604) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 7231970434992514236436) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597579) (lf 3547567) (lf 7453367404769078444074) (lf 1597579)) (node (lf 6509830173) (lf 1008892084880998428) (lf 6509830173) (lf 6509830173)) (node (lf 13893197967) (lf 882782499154460684) (lf 13893197967) (lf 13893197967)) (node (lf 7584210991) (lf 801715503818375176) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 3408241) (lf 8117459203021131530290) (lf 10403029131)) (node (lf 11745452175) (lf 11677532206) (lf 11745452175) (lf 11745452175)) (node (lf 134705007206549) (lf 108864469516324) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147495) (lf 666609713886167052) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 6715317483540607893520) (lf 8560280153176907939914) (lf 12013723795)) (node (lf 1515577) (lf 1008908577555415098) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 1004418177570586674) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599029) (lf 8560199054298754662412) (lf 16980599029) (lf 16980599029))) (node (node (lf 14698111115) (lf 426008) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 9298167936022699835476) (lf 1613893) (lf 1613893)) (node (lf 1908965) (lf 945864786217418822) (lf 1908965) (lf 1908965)) (node (lf 3326217) (lf 7748542319452104507412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 909828284765110320) (lf 13221568645)) (node (lf 12282355881) (lf 11274715176) (lf 12282355881) (lf 12282355881)) (node (lf 102158438020456222141603906) (lf 1098983321835044876) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1657386792662138928) (lf 846751500763267080) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 86321394720907) (lf 3506553) (lf 8117450199120411656248) (lf 86321394720907)) (node (lf 92487031319406406334308386) (lf 14227767348) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16711950551) (lf 134155384815652) (lf 16711950551) (lf 16711950551)) (node (lf 70926621122665) (lf 945832893064970252) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 83418980840616371656237074) (lf 954842291477315600) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 136351858475176) (lf 136353267253326) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135028616763703452) (lf 909828286174543928) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056863) (lf 990873288056274964) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663780156267462668) (lf 15033171992) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 56630687883271) (lf 74773166325768) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781959) (lf 1044957722653294666) (lf 16577781959) (lf 16577781959)) (node (lf 3473689) (lf 120952453464100) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355835527) (lf 3375445) (lf 1098986069003108400) (lf 13355835527)) (node (lf 26940786647049) (lf 117659019165736) (lf 26940786647049) (lf 26940786647049)) (node (lf 8929206032956583854226) (lf 882810540257738772) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662515) (lf 6936804508817045258248) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745239183) (lf 1597464) (lf 9002893916859104002108) (lf 11745239183)) (node (lf 33538661834789) (lf 1135020364117164084) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510733439179) (lf 122607492284464) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283577) (lf 1098955282677366796) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838675991) (lf 131951059927056) (lf 5838675991) (lf 5838675991)) (node (lf 138001260044443) (lf 131956428636256) (lf 138001260044443) (lf 138001260044443)) (node (lf 1585337444088922144) (lf 1004411581171810364) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023647) (lf 1098959680723877908) (lf 2023647) (lf 2023647))) (node (node (lf 6936696433977169445004) (lf 756690502795198492) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259986953) (lf 909801897895477256) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205353373736) (lf 1099005865245966440) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3195173) (lf 945857082320945188) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 90119) (lf 3424567) (lf 990902974870536228) (lf 90119)) (node (lf 1269903) (lf 102265050841116) (lf 1269903) (lf 1269903)) (node (lf 6241738821) (lf 122604942032908) (lf 6241738821) (lf 6241738821)) (node (lf 16846250155) (lf 6567707497755597504520) (lf 16846250155) (lf 16846250155))) (node (node (lf 756683911430455428) (lf 3473761) (lf 9002839868166017318962) (lf 756683911430455428)) (node (lf 15772016811) (lf 8265105207707556298792) (lf 15772016811) (lf 15772016811)) (node (lf 134705007206611) (lf 6375735332) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576213) (lf 9002902895471056437256) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10805715085) (lf 16107724912) (lf 9002956971651933814852) (lf 10805715085)) (node (lf 11437260579666835947542) (lf 1135007169977581622) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 51133398294557) (lf 134148203995184) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250171) (lf 7305793435686459179020) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378251) (lf 1008892084880637976) (lf 1946378251) (lf 1946378251)) (node (lf 516143) (lf 8043735292514105196622) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 990899682979577924) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 8117414150532183326740) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3293509) (lf 8560181056392919564330) (lf 872488965)) (node (lf 10805813393) (lf 8043735265026314502172) (lf 10805813393) (lf 10805813393)) (node (lf 16175079631) (lf 1004411577950584844) (lf 16175079631) (lf 16175079631)) (node (lf 16175194343) (lf 891787497707962376) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 3506545) (lf 9002920932959310135346) (lf 13624270987)) (node (lf 26941189333009) (lf 123156980039726) (lf 26941189333009) (lf 26941189333009)) (node (lf 12618104422856248672278) (lf 111057050353700) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130803) (lf 7453151215494289850380) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 9297861653864642740240) (lf 9003002015344788996178) (lf 14161436819)) (node (lf 31339772715033) (lf 8265069188806141919290) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709890977949) (lf 1044940128856637490) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050869) (lf 9002956940865608237068) (lf 17249050869) (lf 17249050869))) (node (node (lf 15944730714125) (lf 131948911951896) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115941660810297348) (lf 8855446081551400173658) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876165) (lf 990900776048754758) (lf 1876165) (lf 1876165)) (node (lf 3408145) (lf 9002956945263654748180) (lf 3408145) (lf 3408145)))) (node (node (node (lf 882786900221427845) (lf 3457357) (lf 882808885621522480) (lf 882786900221427845)) (node (lf 15503646889) (lf 963862685005807656) (lf 15503646889) (lf 15503646889)) (node (lf 102158438020456222074355730) (lf 81370236092436) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194345) (lf 945830694041813000) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731940485) (lf 3391869) (lf 8560181064089500958776) (lf 9731940485)) (node (lf 133603213631667) (lf 16107044916) (lf 133603213631667) (lf 133603213631667)) (node (lf 136354475983060) (lf 891817740988891178) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872528070710259515448) (lf 7231889365801174908940) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 117108525670547) (lf 100065222246416) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064487979) (lf 123159530176596) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 990896933730746424) (lf 778331) (lf 778331)) (node (lf 974959) (lf 7231889370199221420052) (lf 974959) (lf 974959))) (node (node (lf 121506572230805) (lf 116553870278680) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821732469624815622) (lf 122604673695752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755017) (lf 1004423677276291154) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375389) (lf 846774590507466788) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3359063) (lf 1098987168514752560) (lf 1122313)) (node (lf 57727112224777) (lf 136350717116456) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672045651) (lf 891794096455729172) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 8117396129536604045320) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222791) (lf 13087604776) (lf 8117477222917199183932) (lf 11745222791)) (node (lf 64324987412517) (lf 1135023662652096564) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139035) (lf 103360468844592) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249018089) (lf 7748434228663000907788) (lf 17249018089) (lf 17249018089))) (node (node (lf 12282159239) (lf 954842291477479440) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 138554572243056) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843361) (lf 990895278490615868) (lf 1843361) (lf 1843361)) (node (lf 9445859000902036996286) (lf 7305712375291212873748) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414155484147122316) (lf 7822176177757792567324) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1477237857281671176) (lf 1004418174752014344) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 136904835899561) (lf 630578717038575624) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326245) (lf 882808885621522468) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1044950569250865188) (lf 1106053)) (node (lf 1564823) (lf 116558702215196) (lf 1564823) (lf 1564823)) (node (lf 182525104832580) (lf 76972189679628) (lf 182525104832580) (lf 182525104832580)) (node (lf 2072811) (lf 7305577260705321746440) (lf 2072811) (lf 2072811))) (node (node (lf 1138699) (lf 3162467) (lf 9002857882564526833714) (lf 1138699)) (node (lf 12684976269) (lf 9298167911833444024360) (lf 12684976269) (lf 12684976269)) (node (lf 14832804037) (lf 101161445556260) (lf 14832804037) (lf 14832804037)) (node (lf 139104664461525) (lf 9002920909869565952008) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1812111379) (lf 79168327057424) (lf 8117477228414757322822) (lf 1812111379)) (node (lf 101717107957911) (lf 113262180548666) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321749) (lf 1004406082942500914) (lf 6510321749) (lf 6510321749)) (node (lf 70926889558077) (lf 8560172032700990390284) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 85232590957988797898440714) (lf 11274616856) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 565315) (lf 8265105228598277226574) (lf 565315) (lf 565315)) (node (lf 1089999768121016514) (lf 1044942872669577284) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3260675) (lf 7453367392674450538516) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 846774590507466800) (lf 1409392645)) (node (lf 303139) (lf 9298140883638609985564) (lf 303139) (lf 303139)) (node (lf 16107962574) (lf 945832893937762316) (lf 16107962574) (lf 16107962574)) (node (lf 16040943791) (lf 1044909887320260616) (lf 16040943791) (lf 16040943791))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 7305757431078695960632) (lf 7453250302387237781643)) (node (lf 1369121227842846736) (lf 12214255668) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14430134423) (lf 120959097602084) (lf 14430134423) (lf 14430134423)) (node (lf 16577880279) (lf 9002677717688710758412) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004465171) (lf 7822176171160722800656) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279119913) (lf 14630469704) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103322218709) (lf 860290895269298232) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549853) (lf 81367081975828) (lf 16980549853) (lf 16980549853))) (node (node (lf 33537050976269) (lf 1080963973643681816) (lf 33537050976269) (lf 33537050976269)) (node (lf 1026937276495052932) (lf 860264503768612872) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986815079) (lf 1044957722384859206) (lf 7986815079) (lf 7986815079)) (node (lf 3178773) (lf 93461709930532) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 990895278289027120) (lf 4764803079)) (node (lf 15503646855) (lf 100066832859176) (lf 15503646855) (lf 15503646855)) (node (lf 133605361361107) (lf 105013292957716) (lf 133605361361107) (lf 133605361361107)) (node (lf 2105585) (lf 6789203534629336137736) (lf 2105585) (lf 2105585))) (node (node (lf 1171471) (lf 3506557) (lf 9002956965054864048184) (lf 1171471)) (node (lf 133053390700723) (lf 116553870278708) (lf 133053390700723) (lf 133053390700723)) (node (lf 1794139) (lf 909820589593149482) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 828739301008605196) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 116558702747794) (lf 102264245534736) (lf 116558702747794) (lf 116558702747794)) (node (lf 103916399648939) (lf 123159664394326) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 1044936275599810616) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 828743699055116308) (lf 2105583) (lf 2105583))) (node (node (lf 103914654638229) (lf 954876376337989656) (lf 103914654638229) (lf 103914654638229)) (node (lf 127007486173319) (lf 1004403881100640264) (lf 127007486173319) (lf 127007486173319)) (node (lf 66528037642281) (lf 1098993765584724050) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490077) (lf 945853783786012708) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852209157) (lf 3539287) (lf 1098989367538040880) (lf 40133852209157)) (node (lf 57728185999369) (lf 981877083783888936) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135158293) (lf 1004413777510744084) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 7305757404690416893960) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187857) (lf 13087719478) (lf 8560280145480326545468) (lf 1187857)) (node (lf 64325524332597) (lf 1135026961187029044) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003407790235) (lf 108864469516336) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360888) (lf 7231952416195958210572) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13745439023113) (lf 8265105194513416765456) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570860085) (lf 963886874261880904) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 1098983325056270396) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 6936804515414115024916) (lf 8658067553) (lf 8658067553))) (node (node (lf 270351) (lf 95667980976156) (lf 270351) (lf 270351)) (node (lf 5302214667) (lf 1004423672310235144) (lf 5302214667) (lf 5302214667)) (node (lf 1080992019110461608) (lf 6789032397843495747592) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359023) (lf 1098981670956531748) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 1099005860212703268) (lf 1138823)) (node (lf 8191210140627507527822) (lf 136349911810076) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12322920488879339945998) (lf 860288693293219852) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2072805) (lf 8559955857719852957704) (lf 2072805) (lf 2072805))) (node (node (lf 5033287691) (lf 3309929) (lf 8117450195821876772914) (lf 5033287691)) (node (lf 12617859212) (lf 954858784151732270) (lf 12617859212) (lf 12617859212)) (node (lf 14295802005) (lf 122608163455012) (lf 14295802005) (lf 14295802005)) (node (lf 1117027414004498644) (lf 8560280116893024223240) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10134659219) (lf 954842291477086224) (lf 9003056051943247773766) (lf 10134659219)) (node (lf 12282388631) (lf 131953878499386) (lf 12282388631) (lf 12282388631)) (node (lf 6510321693) (lf 891817741525762098) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672658288700) (lf 8560181039900245147660) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 1008898681950502936) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 9298140911126400680014) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1099000917779185732) (lf 7047258149) (lf 7047258149)) (node (lf 3482023) (lf 9002893894868871446548) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 1098976173398310960) (lf 4630683653)) (node (lf 10773348927599102173218) (lf 8264925063722461151272) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 131956429406352) (lf 1004423672578670604) (lf 131956429406352) (lf 131956429406352)) (node (lf 8855513644349823500462) (lf 8560054936911655288840) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140957189) (lf 3408249) (lf 9002857885863061717048) (lf 1140957189)) (node (lf 11216124826914795094032) (lf 12482723892) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804116164759) (lf 127550328922148) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577650871) (lf 846753699786424332) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801155093) (lf 837748699420852240) (lf 46732801155093) (lf 46732801155093)) (node (lf 136901614297257) (lf 16912449608) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135030266232520916) (lf 1004410481391730744) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445872513900345000124) (lf 882786895388770324) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85835946946058649289785356) (lf 589848) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 56630687899719) (lf 860268901815189512) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257863) (lf 945866978798223434) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 107756703318052) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134560903) (lf 3227987) (lf 909834881834975280) (lf 10134560903)) (node (lf 126456052383878) (lf 7600896320263237877800) (lf 126456052383878) (lf 126456052383878)) (node (lf 133605092909203) (lf 1004400583371014164) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 7748434226463977652232) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723143) (lf 3408255) (lf 7305793462074738245692) (lf 5301723143)) (node (lf 33538930286643) (lf 131948912115764) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398212635) (lf 1044940128319766570) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775456441) (lf 909804095509233676) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237015) (lf 116557896908816) (lf 1237015) (lf 1237015)) (node (lf 138001394393243) (lf 123159932829786) (lf 138001394393243) (lf 138001394393243)) (node (lf 1585337444088922204) (lf 882808887433527356) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056431) (lf 909808493555744788) (lf 2056431) (lf 2056431))) (node (node (lf 103914386137229) (lf 1135026961187029016) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035945575395639430) (lf 891817738707189768) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487820840) (lf 1044957723861254236) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440927) (lf 846777889042399268) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40134926082057) (lf 3490139) (lf 1044956066809086000) (lf 40134926082057)) (node (lf 128105521160329) (lf 8043708250025619996712) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327135043605) (lf 1004423673115541524) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582389332) (lf 9002857859474782650376) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10035172900632860393480) (lf 1597512) (lf 7748524331441874059332) (lf 10035172900632860393480)) (node (lf 33538661720085) (lf 116560447045686) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029609626) (lf 122609103093808) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 8117396131735627300876) (lf 8255135803) (lf 8255135803))) (node (node (lf 84626873552489231146975240) (lf 9298167898639304491024) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1423205656064065564) (lf 1117009263874179144) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 942187) (lf 891820484734795844) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 7748461254658811691028) (lf 17249050873) (lf 17249050873))) (node (node (lf 188431) (lf 927827290380206108) (lf 188431) (lf 188431)) (node (lf 99740291233317385788735498) (lf 1098983321566609416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 7453115184498247565320) (lf 7181262891) (lf 7181262891)) (node (lf 3309873) (lf 990899676335603748) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 90117) (lf 3326259) (lf 1044943972181000228) (lf 90117)) (node (lf 1564833) (lf 1134992876326256668) (lf 1564833) (lf 1564833)) (node (lf 1053955576127045770) (lf 1004384090159480844) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 666607514057605128) (lf 16040943819) (lf 16040943819))) (node (node (lf 92918464454791) (lf 3375457) (lf 7748461271151486107698) (lf 92918464454791)) (node (lf 10994736881380117200906) (lf 8855392010868080934952) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16443416787) (lf 1099000914557960212) (lf 16443416787) (lf 16443416787)) (node (lf 112434676557187076642734132) (lf 9002893888271801679880) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9731956877) (lf 15033983072) (lf 9002920942854914785348) (lf 9731956877)) (node (lf 93091568025198314593222676) (lf 138550679928886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 68725987057755) (lf 122610311200816) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 8117414146134136815628) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345582600) (lf 10469212184) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138551150198940) (lf 1117015860944044104) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876163) (lf 945863686705791044) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 7305757411287486660628) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597587) (lf 3178821) (lf 8117450191423830261802) (lf 1597587)) (node (lf 2214797329) (lf 1116978477548503068) (lf 2214797329) (lf 2214797329)) (node (lf 16040714439) (lf 1004410478438940684) (lf 16040714439) (lf 16040714439)) (node (lf 7449927727) (lf 828737101985251336) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 3441009) (lf 8560181060790966075442) (lf 11476770955)) (node (lf 16040452267) (lf 116559910174766) (lf 16040452267) (lf 16040452267)) (node (lf 134704470204565) (lf 108858027065380) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147479) (lf 6789068428839538032652) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 85771570872336) (lf 9003002010946742485066) (lf 14161207443)) (node (lf 31339772813353) (lf 1116994970222919738) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369885) (lf 990896933328093234) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245789) (lf 9002920912068589207564) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698373275) (lf 4832264216) (lf 14698373275) (lf 14698373275)) (node (lf 5704851525) (lf 9150666041026793046100) (lf 5704851525) (lf 5704851525)) (node (lf 16443580645) (lf 945864779774967878) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 8560199058696801173524) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 990893079265738800) (lf 10000375941)) (node (lf 11745435783) (lf 92363808997416) (lf 11745435783) (lf 11745435783)) (node (lf 102157552558725185994768402) (lf 1098955282677751820) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657395039200722992) (lf 882780298319101960) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 9731940491) (lf 3187075) (lf 8560172056890246201400) (lf 9731940491)) (node (lf 92487031301390908245950482) (lf 14362001460) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16711950549) (lf 93464864096298) (lf 16711950549) (lf 16711950549)) (node (lf 66528306077753) (lf 990868890009763852) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 83418980840614172431630340) (lf 963849490866274320) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136351858475176) (lf 138552290541646) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232471708) (lf 1004413779926663224) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1007735) (lf 1044916484390027284) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736230924) (lf 16107044888) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217821735768226848834) (lf 122604673597448) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2023655) (lf 1098989367538212938) (lf 2023655) (lf 2023655)) (node (lf 3490073) (lf 127550328537124) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1237127) (lf 3391829) (lf 945864778902454320) (lf 1237127)) (node (lf 57727649128485) (lf 119858042454056) (lf 57727649128485) (lf 57727649128485)) (node (lf 8929206034056095482002) (lf 882786897200971796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 7231952413996934955016) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892722831) (lf 13087506460) (lf 8117459208518689669180) (lf 13892722831)) (node (lf 33538661834773) (lf 981901273039798324) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003542139091) (lf 105015708942384) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712114409) (lf 6789203536828359393292) (lf 16712114409) (lf 16712114409))) (node (node (lf 5838921751) (lf 136349106503696) (lf 5838921751) (lf 5838921751)) (node (lf 7010609527555859234970) (lf 136354475212896) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843421) (lf 909830485197799484) (lf 1843421) (lf 1843421)) (node (lf 2023615) (lf 6789203541226405904404) (lf 2023615) (lf 2023615))) (node (node (lf 8117288054694580748428) (lf 92369446043676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259970569) (lf 1004413776705437704) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 1099005860212703327) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227941) (lf 990893079265738788) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3506487) (lf 1044946171204288548) (lf 155655)) (node (lf 1564827) (lf 837755297430192156) (lf 1564827) (lf 1564827)) (node (lf 5033730061) (lf 860280996711710732) (lf 5033730061) (lf 5033730061)) (node (lf 15772246187) (lf 6789068426640514777096) (lf 15772246187) (lf 15772246187))) (node (node (lf 92368171745412) (lf 3490145) (lf 7231970451485188653106) (lf 92368171745412)) (node (lf 12550758539) (lf 8265123222106065813544) (lf 12550758539) (lf 12550758539)) (node (lf 121510330785941) (lf 105015306240036) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028069) (lf 7748542312855034740744) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10805715081) (lf 16644595832) (lf 8560280149878373056580) (lf 10805715081)) (node (lf 93696104730989123407855638) (lf 8265123229802647207990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369947) (lf 134155384815664) (lf 8389369947) (lf 8389369947)) (node (lf 16846119099) (lf 7453367388276404027404) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 1134992876326060056) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 8265096221399022469198) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 990899676537126980) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 8560136008302017871892) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 9002920928561263624234) (lf 1409359877)) (node (lf 15100813469) (lf 8265096193911231774748) (lf 15100813469) (lf 15100813469)) (node (lf 15101190289) (lf 909832137485139980) (lf 15101190289) (lf 15101190289)) (node (lf 16175194319) (lf 909801896485879816) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476885643) (lf 3539313) (lf 9003001997752602951730) (lf 11476885643)) (node (lf 62125695688745) (lf 131953073193006) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104422856248573974) (lf 122609103093796) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 7748299120674179547148) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 756683905725431824) (lf 9003056058540317540434) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 13825065032) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766869) (lf 1044957721042681906) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719069) (lf 8560280119092047478796) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537051025429) (lf 138546787024920) (lf 33537051025429) (lf 33537051025429)) (node (lf 125358554259650) (lf 9150593986731289870426) (lf 125358554259650) (lf 125358554259650)) (node (lf 16443547845) (lf 1004423676470984774) (lf 16443547845) (lf 16443547845)) (node (lf 3440913) (lf 8560280123490093989908) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1105927) (lf 3359055) (lf 891816085010481200) (lf 1105927)) (node (lf 15503532167) (lf 1008898681950601256) (lf 15503532167) (lf 15503532167)) (node (lf 120410953392339) (lf 122605478903828) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974511) (lf 990866690986606600) (lf 1974511) (lf 1974511))) (node (node (lf 10537279629) (lf 3416479) (lf 9002902921859335503928) (lf 10537279629)) (node (lf 133602945163411) (lf 16643981364) (lf 133602945163411) (lf 133602945163411)) (node (lf 16644751572) (lf 891806191083634730) (lf 16644751572) (lf 16644751572)) (node (lf 13872496543863466164280) (lf 7748398199865981878284) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 117108525670533) (lf 8264961079325340647440) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558541550665754) (lf 131955623329876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 990893079467360312) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 7453250299084138692628) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572230797) (lf 119852807815192) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768159698950) (lf 860285394489851912) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500754985) (lf 1044950569250971730) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391773) (lf 882803388063301668) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271623) (lf 3408215) (lf 945866977925742640) (lf 13745036271623)) (node (lf 31339370061833) (lf 138549740404776) (lf 31339370061833) (lf 31339370061833)) (node (lf 51132995624981) (lf 1004411578487455764) (lf 51132995624981) (lf 51132995624981)) (node (lf 16309182643) (lf 8560117987306438590472) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706439) (lf 13087653934) (lf 9002920938456868274236) (lf 13892706439)) (node (lf 64324987412501) (lf 1008923970718318644) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855819) (lf 107764957872176) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956185273) (lf 8117369110137863028748) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429642887) (lf 1008885487811231760) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 138555109113976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 1004423675799896124) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 8117369114535909539860) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615890572) (lf 8043537106642709839900) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663051) (lf 990866690986729480) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 6272523563778688778248) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162411) (lf 909830483788398628) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1098993765584617508) (lf 1138821)) (node (lf 1826967) (lf 117658213859356) (lf 1826967) (lf 1826967)) (node (lf 182525104832524) (lf 122604942131212) (lf 182525104832524) (lf 182525104832524)) (node (lf 16980517093) (lf 7453151213295266594824) (lf 16980517093) (lf 16980517093))) (node (node (lf 2885787659) (lf 3342691) (lf 7305793456577180106802) (lf 2885787659)) (node (lf 1548459) (lf 9298239969427482083368) (lf 1548459) (lf 1548459)) (node (lf 16443482325) (lf 122607894986788) (lf 16443482325) (lf 16443482325)) (node (lf 9298276040563618513108) (lf 8117513223126915891208) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3422724115) (lf 819734300642705424) (lf 8117513257211776352326) (lf 3422724115)) (node (lf 135802102669491) (lf 116560715481146) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057749) (lf 882810542271004722) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329235005) (lf 9002893890470824935436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361555) (lf 92363808899096) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 9298122896727891165262) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1044957722250641476) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 7748515297854340235284) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 882803388063301680) (lf 2483134469)) (node (lf 352291) (lf 8855446047466539712540) (lf 352291) (lf 352291)) (node (lf 15034073232) (lf 1004418175020449804) (lf 15034073232) (lf 15034073232)) (node (lf 16040911055) (lf 1098953083654012936) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 3342709) (lf 7748479288848530505784) (lf 1155085)) (node (lf 1369155862660497448) (lf 100060390408244) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 16577650887) (lf 120952655151140) (lf 16577650887) (lf 16577650887)) (node (lf 16577880247) (lf 76969035464716) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004497941) (lf 783705503489703952) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119897) (lf 15033172040) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709890928797) (lf 1004406083345154104) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980549821) (lf 801722100888141844) (lf 16980549821) (lf 16980549821))) (node (node (lf 51129237020685) (lf 12482723864) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026937276495052932) (lf 630578720997998600) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274567) (lf 1098987173548294214) (lf 7047274567) (lf 7047274567)) (node (lf 3195157) (lf 97859890708516) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764852231) (lf 3490127) (lf 1044938474622779440) (lf 4764852231)) (node (lf 100067236446342) (lf 8264961092519480180776) (lf 100067236446342) (lf 100067236446342)) (node (lf 120410819158163) (lf 81370236190740) (lf 120410819158163) (lf 120410819158163)) (node (lf 1990771) (lf 6936777487219280986120) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 3539325) (lf 8560280143281303289912) (lf 3154255887)) (node (lf 133053122240658) (lf 117653516124212) (lf 133053122240658) (lf 133053122240658)) (node (lf 51133398278219) (lf 945849386612178986) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130805) (lf 846753699786522636) (lf 16712130805) (lf 16712130805))) (node (node (lf 116558232961156) (lf 8264979093723850162192) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648923) (lf 131955757547606) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 1098983324787834936) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 846758097833033748) (lf 2105567) (lf 2105567))) (node (node (lf 121506840682645) (lf 981901273039798296) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035945575865442498) (lf 882810539452432392) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129453998121) (lf 1099000918718709842) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522845) (lf 990889780730806308) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541666230281) (lf 3359067) (lf 990907372917112880) (lf 22541666230281)) (node (lf 12416524425) (lf 1008898681950765096) (lf 12416524425) (lf 12416524425)) (node (lf 64327672045637) (lf 945837291984273428) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867061) (lf 7453331357280361742344) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 26939175854093) (lf 13087752250) (lf 9003002003250161090620) (lf 26939175854093)) (node (lf 31339638464533) (lf 1135030259721961524) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675210) (lf 108858027065392) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 7305739392490930634764) (lf 2056315) (lf 2056315))) (node (node (lf 18143619751945) (lf 8265123208911926280208) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723570860061) (lf 981901273039798344) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 1098981670956818492) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 7231952420594004721684) (lf 8658034801) (lf 8658034801))) (node (node (lf 778273) (lf 819740897712701468) (lf 778273) (lf 778273)) (node (lf 7181393995) (lf 1044940126038065160) (lf 7181393995) (lf 7181393995)) (node (lf 1117020816129425576) (lf 6936606350433440595976) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3506479) (lf 891820483057057828) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 7231925411090868355114) (lf 1204359)) (node (lf 1318945) (lf 138548935098396) (lf 1318945) (lf 1318945)) (node (lf 12322920488879339913230) (lf 828739303625916428) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 138554573144292) (lf 9002677715489687502856) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 5033385995) (lf 3342697) (lf 8560172053591711318066) (lf 5033385995)) (node (lf 1433647) (lf 1135002771930906670) (lf 1433647) (lf 1433647)) (node (lf 16443416725) (lf 107764957872164) (lf 16443416725) (lf 16443416725)) (node (lf 1135041812513980628) (lf 9003001974662858768392) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10403094675) (lf 1116971880478343184) (lf 8117513259410799607882) (lf 10403094675)) (node (lf 16577388723) (lf 136351925076026) (lf 16577388723) (lf 16577388723)) (node (lf 68725987057693) (lf 1004411580500721714) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227422780) (lf 9002902897670079692812) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550627475) (lf 1134999473395925016) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 8265105231896812109908) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 909835989198389318) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 8117459186528457113620) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3457353) (lf 846777889042399280) (lf 4630814725)) (node (lf 10773348921001831055364) (lf 9297942731852075089960) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16107962512) (lf 1044940126306500620) (lf 16107962512) (lf 16107962512)) (node (lf 1974385) (lf 9002776794681489833992) (lf 1974385) (lf 1974385))) (node (node (lf 1946296333) (lf 3424633) (lf 7305793459875714990136) (lf 1946296333)) (node (lf 1369155862660448272) (lf 102259413696564) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 9076798001593970114710) (lf 127558314950692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 882782497342259212) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46732801187861) (lf 9664102416) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416630952) (lf 119860592590926) (lf 12416630952) (lf 12416630952)) (node (lf 1008927827197329564) (lf 891817741928415288) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1056891) (lf 891794094777729044) (lf 1056891) (lf 1056891))) (node (node (lf 85837127537679366701088780) (lf 13825064984) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 47833655336967) (lf 666607518017028104) (lf 47833655336967) (lf 47833655336967)) (node (lf 1908967) (lf 990902975072010314) (lf 1908967) (lf 1908967)) (node (lf 3375385) (lf 108856349163556) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122439) (lf 3277139) (lf 945863679390810160) (lf 1122439)) (node (lf 126456052433030) (lf 11274879016) (lf 126456052433030) (lf 126456052433030)) (node (lf 8929206034056162730178) (lf 860288693830090772) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577896691) (lf 8117369107938839773192) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 3441023) (lf 7453367414664683094076) (lf 5301985295)) (node (lf 31339638579237) (lf 138546787188788) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626072694859) (lf 1098971775352168490) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130745) (lf 945832893065068556) (lf 16712130745) (lf 16712130745))) (node (node (lf 1677910035) (lf 117657408552976) (lf 1677910035) (lf 1677910035)) (node (lf 102816351084699) (lf 131956025983066) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457348640) (lf 1004410481660166204) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056415) (lf 945837291111579668) (lf 2056415) (lf 2056415))) (node (node (lf 121506572181645) (lf 1117015860944044056) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 891787499385962504) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807456308923179341512744) (lf 1098999268176199772) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490079) (lf 882806686598234148) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79790579942186610048679940) (lf 3539291) (lf 1098999263142838320) (lf 79790579942186610048679940)) (node (lf 127555698237576) (lf 8265069178910537269288) (lf 127555698237576) (lf 127555698237576)) (node (lf 12544308438262509879316) (lf 1044940126843371540) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 112434676557187077582389300) (lf 7453367386077380771848) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10035244958226898321416) (lf 13826023502) (lf 8117459212916736180292) (lf 10035244958226898321416)) (node (lf 64325524299813) (lf 117659958689846) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956382669815962) (lf 115455096930352) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 8560117989505461846028) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330320810210796666888) (lf 9150666003643397701648) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12685107357) (lf 1135023662652096584) (lf 12685107357) (lf 12685107357)) (node (lf 106994141370981130044981282) (lf 1004411581708681284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 8117396136133673811988) (lf 17249050865) (lf 17249050865))) (node (node (lf 86441664369572614215221262) (lf 954848888547082268) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 1098953083654496264) (lf 129207314800843) (lf 129207314800843)) (node (lf 1958123) (lf 7748263089678137262088) (lf 1958123) (lf 1958123)) (node (lf 3162419) (lf 1044942872669356068) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 1098987168514752548) (lf 155653)) (node (lf 1826977) (lf 100066027552796) (lf 1826977) (lf 1826977)) (node (lf 1053962173196812426) (lf 105012755988492) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943787) (lf 6272559592575707807752) (lf 16040943787) (lf 16040943787))) (node (node (lf 92918464454789) (lf 3408225) (lf 8117396152626348228658) (lf 92918464454789)) (node (lf 12550791339) (lf 9150539916047970631720) (lf 12550791339) (lf 12550791339)) (node (lf 14295916693) (lf 93464864047140) (lf 14295916693) (lf 14295916693)) (node (lf 139104933028083) (lf 7453376393276635529224) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956873) (lf 16107044899) (lf 8117513256112264724548) (lf 9731956873)) (node (lf 1499191) (lf 954863182198407222) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 127556167467056) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 8560136003903971360780) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 85766739034136) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 1135030259721961544) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 945863680263340100) (lf 1925351) (lf 1925351)) (node (lf 1157563659344281824) (lf 7453331363877431509012) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 873778601320824964) (lf 3195205) (lf 8560172049193664806954) (lf 873778601320824964)) (node (lf 6509830169) (lf 1134992876326420508) (lf 6509830169) (lf 6509830169)) (node (lf 13893165199) (lf 891817738975625228) (lf 13893165199) (lf 13893165199)) (node (lf 7449731119) (lf 846751500763168776) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 3457393) (lf 9002902918560800620594) (lf 13624254603)) (node (lf 16040452239) (lf 117659421818926) (lf 16040452239) (lf 16040452239)) (node (lf 9003002017000365523092) (lf 122608834625572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 6936642381429482881036) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 8264843985735028801552) (lf 9003056054142271029322) (lf 12013756563)) (node (lf 31339772813337) (lf 1135009369000837178) (lf 31339772813337) (lf 31339772813337)) (node (lf 105181121531399715726983196) (lf 990889780932476978) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16980599005) (lf 8117513225325939146764) (lf 16980599005) (lf 16980599005))) (node (node (lf 8043618171440365453450) (lf 116553870114840) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6778593349) (lf 8265123247394833252438) (lf 6778593349) (lf 6778593349)) (node (lf 15638241477) (lf 1004418178912763974) (lf 15638241477) (lf 15638241477)) (node (lf 3293453) (lf 9002920916466635718676) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3342667) (lf 1044936275599491120) (lf 13221601413)) (node (lf 15503581353) (lf 927833887449972776) (lf 15503581353) (lf 15503581353)) (node (lf 102158438002440724053245970) (lf 1099000914021089292) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323209264) (lf 891787497708060680) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10537246859) (lf 3219847) (lf 9002893914660080746552) (lf 10537246859)) (node (lf 92487031319405306755432466) (lf 14630469684) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 136354475983060) (lf 882810541734133802) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872528070710259515496) (lf 1044912086343516172) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 83418980840616371454885892) (lf 1008885487811067920) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16644513960) (lf 117661971955796) (lf 16644513960) (lf 16644513960)) (node (lf 1826911) (lf 945860937456959544) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 1098959680723779604) (lf 1007727) (lf 1007727))) (node (node (lf 86322065875085) (lf 16643981336) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 105012487651336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892551) (lf 990907372917112895) (lf 1892551) (lf 1892551)) (node (lf 3522841) (lf 134148203610148) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355901063) (lf 3424597) (lf 990900775847247920) (lf 13355901063)) (node (lf 31338833158153) (lf 123156577386536) (lf 31338833158153) (lf 31338833158153)) (node (lf 1744981) (lf 1004410478975811604) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 7305739390291907379208) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 11274616867) (lf 8560181066288524214332) (lf 11745222795)) (node (lf 64325524299827) (lf 1008922871206674484) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139083) (lf 101161445556272) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905641238713) (lf 6936777489418304241676) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159251) (lf 138548129792016) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 138553498501216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821469) (lf 945859282216828988) (lf 17248821469) (lf 17248821469)) (node (lf 1958111) (lf 6936777493816350752788) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615939732) (lf 756690504137375772) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1477220814650114056) (lf 945860934235734024) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 136904835915945) (lf 1099005867393450088) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260709) (lf 1044936275599491108) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155659) (lf 3522871) (lf 1098989367538040868) (lf 155659)) (node (lf 1826971) (lf 10469572636) (lf 1826971) (lf 1826971)) (node (lf 6241738765) (lf 765688908842614796) (lf 6241738765) (lf 6241738765)) (node (lf 16980517099) (lf 6936642379230459625480) (lf 16980517099) (lf 16980517099))) (node (node (lf 92368641532038) (lf 3514795) (lf 7453331380370105925682) (lf 92368641532038)) (node (lf 15772115115) (lf 8855419032465845207080) (lf 15772115115) (lf 15772115115)) (node (lf 134704470319301) (lf 122607492284452) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028053) (lf 8117477194329896861704) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 720655664502898824) (lf 16913031292) (lf 9003002007648207601732) (lf 720655664502898824)) (node (lf 11437512784544570728470) (lf 9150666024534118629430) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 6241869853) (lf 860288695843356722) (lf 6241869853) (lf 6241869853)) (node (lf 9298289549712696230074) (lf 7748515293456293724172) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107144219) (lf 92362466721816) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 9150539936938691559502) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 1004423676336767044) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 9002857866071852417044) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 9003001993354556440618) (lf 2483101701)) (node (lf 15100813457) (lf 9298113862040845713436) (lf 15100813457) (lf 15100813457)) (node (lf 16174932113) (lf 909804096918732812) (lf 16174932113) (lf 16174932113)) (node (lf 16175194287) (lf 945830694041714696) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624369291) (lf 3178869) (lf 9003056040948131495986) (lf 13624369291)) (node (lf 62125695688721) (lf 136351119769646) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134471) (lf 115455096930340) (lf 14430134471) (lf 14430134471)) (node (lf 16712130775) (lf 8117234002149041668108) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 92368640737296) (lf 9003056064037875679324) (lf 1220629)) (node (lf 66524279136281) (lf 14227767368) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733455517) (lf 1098983324385181746) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249050845) (lf 9003001976861882023948) (lf 17249050845) (lf 17249050845))) (node (node (lf 18143888187405) (lf 12214255640) (lf 18143888187405) (lf 18143888187405)) (node (lf 116561454579844) (lf 122608834625599) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892455) (lf 1044943978019749958) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 9003001981259928535060) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 909830483788398640) (lf 1006706695)) (node (lf 12282355847) (lf 1080956277062271016) (lf 12282355847) (lf 12282355847)) (node (lf 133605092925651) (lf 860280997248581652) (lf 133605092925651) (lf 133605092925651)) (node (lf 17248952553) (lf 1044909887320358920) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537246853) (lf 3441021) (lf 8117477220718175928376) (lf 10537246853)) (node (lf 133603213598867) (lf 16912449588) (lf 133603213598867) (lf 133603213598867)) (node (lf 16644833494) (lf 1004411579963850794) (lf 16644833494) (lf 16644833494)) (node (lf 13872528070710259417144) (lf 8560054939110678544396) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85771907383428) (lf 9150404794865009737744) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550600218) (lf 136353669906516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 1004423675531460664) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 8117333085738890510356) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730843) (lf 123151745351704) (lf 121508719730843) (lf 121508719730843)) (node (lf 127008023109831) (lf 860288693024784392) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273269289) (lf 1044957723190165586) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440925) (lf 891810587452260388) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133852209159) (lf 3424599) (lf 990902974870536240) (lf 40133852209159)) (node (lf 57728186064937) (lf 954855485617012776) (lf 57728186064937) (lf 57728186064937)) (node (lf 64327135158341) (lf 909832138022010900) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 9002839845076273135624) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892968591) (lf 548916) (lf 8117513251714218213436) (lf 13892968591)) (node (lf 33538930286629) (lf 1135024762163740724) (lf 33538930286629) (lf 33538930286629)) (node (lf 120410684874907) (lf 107758515421232) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018041) (lf 9002812825677532119052) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429905047) (lf 7822347307946563190800) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 954876376337989704) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 1044940129527726140) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 8560090972305744085012) (lf 8658067577) (lf 8658067577))) (node (node (lf 270363) (lf 8264898035527627112476) (lf 270363) (lf 270363)) (node (lf 6107553867) (lf 990896930509520904) (lf 6107553867) (lf 6107553867)) (node (lf 1117024664621465828) (lf 630578717843881992) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244331) (lf 990895278289027108) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1044956066809085988) (lf 1204357)) (node (lf 1564815) (lf 123155772080156) (lf 1564815) (lf 1564815)) (node (lf 182525104783372) (lf 860285394758287372) (lf 182525104783372) (lf 182525104783372)) (node (lf 1974501) (lf 7748299118475156291592) (lf 1974501) (lf 1974501))) (node (node (lf 5033271307) (lf 3178857) (lf 7453367409167124955186) (lf 5033271307)) (node (lf 1400973) (lf 9298275998224501112872) (lf 1400973) (lf 1400973)) (node (lf 14832803989) (lf 105015977410596) (lf 14832803989) (lf 14832803989)) (node (lf 1135043461982863588) (lf 8560235080896750436360) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570207763) (lf 837748699420622864) (lf 8560280150977884684358) (lf 5570207763)) (node (lf 12416639127) (lf 119859250413626) (lf 12416639127) (lf 12416639127)) (node (lf 53332555767837) (lf 882803389875388466) (lf 53332555767837) (lf 53332555767837)) (node (lf 14020102025499227619420) (lf 7453376395475658784780) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537361547) (lf 954855485616750616) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 8265123242996786741326) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1098986074036666436) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 8117450179329202356244) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 990889780730806320) (lf 4630618117)) (node (lf 417827) (lf 9298167905236374257692) (lf 417827) (lf 417827)) (node (lf 16107815056) (lf 990868890009985036) (lf 16107815056) (lf 16107815056)) (node (lf 16040911023) (lf 7231889363602151653384) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957195) (lf 3252619) (lf 8117414170323392626744) (lf 1140957195)) (node (lf 11216124826914795094032) (lf 954863182198259764) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430036119) (lf 122610311200804) (lf 14430036119) (lf 14430036119)) (node (lf 16577781975) (lf 801717702841630732) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190542357) (lf 95667175669776) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279021593) (lf 16107044936) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103322218653) (lf 882810542673657912) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664395965) (lf 828743699055018004) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569877) (lf 102259413696536) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630279) (lf 1004379691844468744) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1098987168514957382) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 101158828245028) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764917767) (lf 3162451) (lf 1098981670956531760) (lf 4764917767)) (node (lf 126456052433064) (lf 102265856147496) (lf 126456052433064) (lf 126456052433064)) (node (lf 133605361377491) (lf 122605479002132) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679251) (lf 7231925392399170682888) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 3359103) (lf 9003002001051137835064) (lf 5301739535)) (node (lf 133053390676114) (lf 119852807815220) (lf 133053390676114) (lf 133053390676114)) (node (lf 51133398278171) (lf 990885382885965866) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775554745) (lf 882782497342357516) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 954848892909928580) (lf 9150422809263519252496) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001394393267) (lf 136353804124246) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 1099000916973879352) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 882786895388868628) (lf 2105535) (lf 2105535))) (node (node (lf 121506840682637) (lf 1008922871206674456) (lf 121506840682637) (lf 121506840682637)) (node (lf 963883583311200390) (lf 882780300131205128) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66527500509225) (lf 1044956072647655516) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359007) (lf 1044932977064558628) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133852274697) (lf 3391835) (lf 1044950569250865200) (lf 40133852274697)) (node (lf 15637881001) (lf 1134999473396187176) (lf 15637881001) (lf 15637881001)) (node (lf 51132995510293) (lf 1004418175557320724) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528305913909) (lf 8117414143935113560072) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 26939175854089) (lf 589859) (lf 9003056046445689634876) (lf 26939175854089)) (node (lf 64325255864357) (lf 102266795671606) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191345281055680184474) (lf 122608834625584) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 7453313345080875483148) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759285257) (lf 9298140877041540218896) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570810909) (lf 1008922871206674504) (lf 68723570810909) (lf 68723570810909)) (node (lf 843843) (lf 1099000917242314812) (lf 843843) (lf 843843)) (node (lf 8658034785) (lf 7305739396888977145876) (lf 8658034785) (lf 8658034785))) (node (node (lf 221207) (lf 10469408796) (lf 221207) (lf 221207)) (node (lf 6107521035) (lf 1044909887320743944) (lf 6107521035) (lf 6107521035)) (node (lf 1117024664621449384) (lf 7231754255613330292744) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3211569) (lf 909834881834975268) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597575) (lf 3326269) (lf 9002812842170206535722) (lf 1597575)) (node (lf 2214830105) (lf 954848888547246108) (lf 2214830105) (lf 2214830105)) (node (lf 13893198023) (lf 1004406080392364044) (lf 13893198023) (lf 13893198023)) (node (lf 1957999) (lf 765686706262540296) (lf 1957999) (lf 1957999))) (node (node (lf 5033517067) (lf 3285391) (lf 9002893911361545863218) (lf 5033517067)) (node (lf 11142328850567662002190) (lf 100067235512366) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 134705007206597) (lf 107758515421220) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135043461982748884) (lf 9003056017858387312648) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12013707411) (lf 1134986279256260624) (lf 8560235117180634153034) (lf 12013707411)) (node (lf 16577388695) (lf 138550948364346) (lf 16577388695) (lf 16577388695)) (node (lf 8389369941) (lf 909832140035276850) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675216444) (lf 7748542315054057996300) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14698111123) (lf 11677319192) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 8265123246295321624660) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 909835982755938374) (lf 7852564517) (lf 7852564517)) (node (lf 3227913) (lf 8560181044298291658772) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3490121) (lf 882806686598234160) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 819747494782468136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728595) (lf 1044912086343999500) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 801715503818473480) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1946263557) (lf 3449251) (lf 7453367412465659838520) (lf 1946263557)) (node (lf 1466419) (lf 589876) (lf 1466419) (lf 1466419)) (node (lf 15101255893) (lf 134153237332004) (lf 15101255893) (lf 15101255893)) (node (lf 2039929) (lf 891789696731217932) (lf 2039929) (lf 2039929))) (node (node (lf 83417800140907063963435012) (lf 79169669464080) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136351858475176) (lf 123159127523406) (lf 136351858475176) (lf 136351858475176)) (node (lf 9298167940976811344028) (lf 891813887665029176) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1056887) (lf 909808493555646484) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280084) (lf 14227767320) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 56630687948871) (lf 1004384089891045384) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 1004423676739420234) (lf 16040911047) (lf 16040911047)) (node (lf 3408153) (lf 111055640854564) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3293523) (lf 990899676335603760) (lf 13355786375)) (node (lf 1384489) (lf 113260972589096) (lf 1384489) (lf 1384489)) (node (lf 8043744303020015894674) (lf 1004403881905946644) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846332147) (lf 8560090965708674318344) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 3506559) (lf 8117450201319434911804) (lf 9731956875)) (node (lf 31339638579221) (lf 963883575726948404) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357961242) (lf 105015306240048) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283625) (lf 990868890009862156) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1677910023) (lf 119856431841296) (lf 1677910023) (lf 1677910023)) (node (lf 138001260109995) (lf 136354072559706) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 891817742196850748) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 990873288056373268) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730837) (lf 1135030259721961496) (lf 121508719730837) (lf 121508719730837)) (node (lf 57729259987013) (lf 1004411577682149384) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 1098999263142862940) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522847) (lf 891813885987192868) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605864921497911300) (lf 3293533) (lf 1099005860212703280) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 9298086847040151207976) (lf 1400875) (lf 1400875)) (node (lf 12544308438262509764628) (lf 1044916484390510612) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 112434676557187077582258228) (lf 7748515291257270468616) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10035244966473436872716) (lf 14228676692) (lf 9002902928456405270596) (lf 10035244966473436872716)) (node (lf 64325524299797) (lf 123157516910646) (lf 64325524299797) (lf 64325524299797)) (node (lf 1810525) (lf 122609640030256) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 9002839847275296391180) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428900450345598996) (lf 9298275985030361579536) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16980091067) (lf 1008923970718318664) (lf 16980091067) (lf 16980091067)) (node (lf 1892581) (lf 909834889686761540) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 8560117993903508357140) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319067) (lf 981870486713958428) (lf 1319067) (lf 1319067)) (node (lf 120410416439435) (lf 1099000913752653832) (lf 120410416439435) (lf 120410416439435)) (node (lf 2056427) (lf 8117197971152999383048) (lf 2056427) (lf 2056427)) (node (lf 3227955) (lf 1098986069003108388) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 945866977925742628) (lf 548869)) (node (lf 1269911) (lf 819740898920677404) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 76972189581324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 666607514862911496) (lf 16846250187) (lf 16846250187))) (node (node (lf 79174032212100) (lf 3440993) (lf 8560118010396182773810) (lf 79174032212100)) (node (lf 11745452171) (lf 9298113868637915480104) (lf 11745452171) (lf 11745452171)) (node (lf 121510330785989) (lf 12818186276) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641320661) (lf 8117459179931387346952) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9731940489) (lf 16107044931) (lf 8560235113882099269700) (lf 9731940489)) (node (lf 65424767508531) (lf 1008906378532159542) (lf 65424767508531) (lf 65424767508531)) (node (lf 6241869909) (lf 127550328922160) (lf 6241869909) (lf 6241869909)) (node (lf 16846250203) (lf 9002857861673805905932) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378259) (lf 981870486713761816) (lf 1946378259) (lf 1946378259)) (node (lf 516151) (lf 1135043453861691464) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 1004418178778546244) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 7748479269057321205780) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3260741) (lf 9002893906963499352106) (lf 1089541)) (node (lf 6509830161) (lf 7896134290838605381660) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092016033906830) (lf 891789698409218060) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 882780298319003656) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476787339) (lf 3482023) (lf 7748542335944778924082) (lf 11476787339)) (node (lf 1071961176664260750) (lf 119858445107246) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 111063492804644) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 7231790286609372577804) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 9150287701274697891856) (lf 8560280157574954451026) (lf 14161240211)) (node (lf 66524279136309) (lf 7896134307331279798330) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218715) (lf 1004423675128807474) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598973) (lf 8560235083095773691916) (lf 16980598973) (lf 16980598973))) (node (node (lf 1286173) (lf 123151745187864) (lf 1286173) (lf 1286173)) (node (lf 4899512325) (lf 9150593984532266614870) (lf 4899512325) (lf 4899512325)) (node (lf 2007269) (lf 990900782491205702) (lf 2007269) (lf 2007269)) (node (lf 3375377) (lf 8117513229723985657876) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 1098979471933243440) (lf 13221666949)) (node (lf 12282306695) (lf 954855485616848936) (lf 12282306695) (lf 12282306695)) (node (lf 102158438020455122562727954) (lf 105013292859412) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1657395039200673840) (lf 909801896485978120) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 86321394720901) (lf 3375485) (lf 8117459206319666413624) (lf 86321394720901)) (node (lf 102816619585683) (lf 15033172020) (lf 102816619585683) (lf 102816619585683)) (node (lf 15034138836) (lf 882798991828877354) (lf 15034138836) (lf 15034138836)) (node (lf 113643749955258445950943288) (lf 1098955282677268492) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 83418980840616371656237060) (lf 1134986279256490000) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1531963) (lf 119860995244116) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 1004418177973239864) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 6936741465019331723284) (lf 1007711) (lf 1007711))) (node (node (lf 103914386186389) (lf 16912449560) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217785703672605851654) (lf 74773166424072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 990907373118521426) (lf 1908841) (lf 1908841)) (node (lf 3244315) (lf 828760191729549348) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1630343) (lf 3490133) (lf 1044943972181000240) (lf 1630343)) (node (lf 57728185999397) (lf 131952670539816) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132995625029) (lf 891817739512496148) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 7748461248061741924360) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706443) (lf 11274838056) (lf 9002902924058358759484) (lf 13892706443)) (node (lf 29140480991253) (lf 1080980466318344244) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733373595) (lf 122607894986800) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712114361) (lf 7231925394598193938444) (lf 16712114361) (lf 16712114361))) (node (node (lf 14429642899) (lf 927820693310603280) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 136355548954736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2105569) (lf 1004418178241675324) (lf 2105569) (lf 2105569)) (node (lf 1958079) (lf 7231925398996240449556) (lf 1958079) (lf 1958079))) (node (node (lf 8117414157133615939724) (lf 7600815248872875294748) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1477237857281687560) (lf 945830694914506760) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 136905372803301) (lf 5460866824533992112136) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309861) (lf 1098979471933243428) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 990907372917112868) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 113260167282716) (lf 1237135) (lf 1237135)) (node (lf 6241689613) (lf 105012756086796) (lf 6241689613) (lf 6241689613)) (node (lf 1974507) (lf 7231790284410349322248) (lf 1974507) (lf 1974507))) (node (node (lf 92368641532036) (lf 3539297) (lf 8117414167024857743410) (lf 92368641532036)) (node (lf 1053944579064422538) (lf 9298140890235679752232) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134704470319253) (lf 105015708942372) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641205973) (lf 8560199052099731406856) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1204243) (lf 1080981571400237142) (lf 9003056050843736145988) (lf 1204243)) (node (lf 12416639155) (lf 12482838586) (lf 12416639155) (lf 12416639155)) (node (lf 68725718605853) (lf 860290894866645042) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 8117450174931155845132) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 837761893560287256) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 8043744299713359953998) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1044942878508122180) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 7305793440084505690132) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 828760191729549360) (lf 4630585349)) (node (lf 123156108116112) (lf 8855419025868775440412) (lf 123156108116112) (lf 123156108116112)) (node (lf 16175079569) (lf 1004413776973873164) (lf 16175079569) (lf 16175079569)) (node (lf 16040943823) (lf 990866690986508296) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 3277173) (lf 7231970454783723536440) (lf 13624500363)) (node (lf 62125695639569) (lf 138550143057966) (lf 62125695639569) (lf 62125695639569)) (node (lf 16577650899) (lf 122609640030244) (lf 16577650899) (lf 16577650899)) (node (lf 16712130743) (lf 8559955859918876213260) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944596496403) (lf 756683907067609104) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638497305) (lf 14362001480) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103053766813) (lf 1099000916571226162) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050813) (lf 9003056020057410568204) (lf 17249050813) (lf 17249050813))) (node (node (lf 33537319477269) (lf 1008906378532012056) (lf 33537319477269) (lf 33537319477269)) (node (lf 125357547602052) (lf 122610311200831) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449944167) (lf 1044943972181205062) (lf 7449944167) (lf 7449944167)) (node (lf 3522833) (lf 9003056024455457079316) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1543577607) (lf 3440975) (lf 945859281344233520) (lf 1543577607)) (node (lf 15503646895) (lf 1134999473396023336) (lf 15503646895) (lf 15503646895)) (node (lf 118211795902611) (lf 1004396185324437524) (lf 118211795902611) (lf 118211795902611)) (node (lf 1974505) (lf 1098953083654111240) (lf 1974505) (lf 1974505))) (node (node (lf 702640716170477700) (lf 3473789) (lf 8117513249515194957880) (lf 702640716170477700)) (node (lf 102266796662930) (lf 113254932742196) (lf 102266796662930) (lf 102266796662930)) (node (lf 16644833492) (lf 909832139498405930) (lf 16644833492) (lf 16644833492)) (node (lf 13872528070710125199416) (lf 801717702841729036) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 954848892909928580) (lf 9297978747454954586128) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124557991190806554) (lf 138552693194836) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843423) (lf 1044940129259290680) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 801722100888240148) (lf 2105591) (lf 2105591))) (node (node (lf 88521223348365) (lf 138546787188760) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393151111) (lf 828737104602660872) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642313) (lf 1098993770618060882) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473693) (lf 909824986230177828) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13745036271621) (lf 3473751) (lf 1044946171204288560) (lf 13745036271621)) (node (lf 57727649128457) (lf 963862685005971496) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734814781461) (lf 909808494965243924) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 7231970428395444469768) (lf 2007157) (lf 2007157))) (node (node (lf 7600842263877932630150) (lf 1597492) (lf 8560235109484052758588) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 1008926169741606964) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003407855771) (lf 122608700391472) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712016057) (lf 6936804511016068513804) (lf 16712016057) (lf 16712016057))) (node (node (lf 963870385950048390) (lf 8265069165716397735952) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064504349) (lf 1117005965339246664) (lf 33539064504349) (lf 33539064504349)) (node (lf 942181) (lf 1044938474623066172) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 9002812830075578630164) (lf 8658067569) (lf 8658067569))) (node (node (lf 270359) (lf 783712100559470620) (lf 270359) (lf 270359)) (node (lf 7181295691) (lf 990866691188293640) (lf 7181295691) (lf 7181295691)) (node (lf 9150666052579048063144) (lf 6567671468958578475016) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326251) (lf 1044938474622779428) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1098999263142838308) (lf 1597573)) (node (lf 1826959) (lf 131951865233436) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 1004400582834143244) (lf 1695823) (lf 1695823)) (node (lf 2072817) (lf 8117233999950018412552) (lf 2072817) (lf 2072817))) (node (node (lf 2885804043) (lf 3211625) (lf 7748515314347014651954) (lf 2885804043)) (node (lf 1548429) (lf 11677368366) (lf 1548429) (lf 1548429)) (node (lf 16443416773) (lf 103360468844580) (lf 16443416773) (lf 16443416773)) (node (lf 1135043461982863572) (lf 9002956938666584981512) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5570453523) (lf 9663873040) (lf 9003002008747719229510) (lf 5570453523)) (node (lf 16577405111) (lf 123157785346106) (lf 16577405111) (lf 16577405111)) (node (lf 8389402717) (lf 1004410480989077554) (lf 8389402717) (lf 8389402717)) (node (lf 14020102025499227619388) (lf 8117459182130410602508) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12550643867) (lf 981877083783626776) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 9150566958536455831630) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 1098986069003329604) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 8560172037099036901396) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 1044932977064558640) (lf 2483200005)) (node (lf 10773132748219717271556) (lf 95668786282536) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 131956429406352) (lf 990868890211549196) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040714415) (lf 7305676339897124077576) (lf 16040714415) (lf 16040714415))) (node (node (lf 1946263563) (lf 3375481) (lf 8560136028093227171896) (lf 1946263563)) (node (lf 1369155862660497424) (lf 1080963973643681844) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16577650839) (lf 127556167467044) (lf 16577650839) (lf 16577650839)) (node (lf 16577781943) (lf 828739301008506892) (lf 16577781943) (lf 16577781943))) (node (node (lf 29138736029701) (lf 819734300642934800) (lf 29138736029701) (lf 29138736029701)) (node (lf 11511308765289616048152) (lf 16643981384) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139103053717661) (lf 882806688410271800) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980353213) (lf 846758097832935444) (lf 16980353213) (lf 16980353213))) (node (node (lf 51131384569869) (lf 1008908577555300376) (lf 51131384569869) (lf 51131384569869)) (node (lf 47834058006599) (lf 666607515869544456) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 1099000917913403462) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 103358119936036) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597689991) (lf 3195219) (lf 891820483057057840) (lf 9597689991)) (node (lf 126455515512966) (lf 837761894499958824) (lf 126455515512966) (lf 126455515512966)) (node (lf 120410953375891) (lf 801722103908155412) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679219) (lf 7305712368694143107080) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723147) (lf 3383707) (lf 9003056044246666379320) (lf 5301723147)) (node (lf 1089973376620322962) (lf 123151745351732) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 67626206978123) (lf 1004423674591936554) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130793) (lf 891789696731316236) (lf 16712130793) (lf 16712130793))) (node (node (lf 116558702747780) (lf 9664266256) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001394393259) (lf 138552827412566) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 882810542942093372) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 891794094777827348) (lf 2056439) (lf 2056439))) (node (node (lf 121508719763613) (lf 1008926169741606936) (lf 121508719763613) (lf 121508719763613)) (node (lf 1035941177349128326) (lf 1004410478170505224) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108807751488355205487820872) (lf 1044956066809110620) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408159) (lf 1098976173398310948) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926016521) (lf 3473755) (lf 1098993765584617520) (lf 40134926016521)) (node (lf 15637749897) (lf 7822347321140702724136) (lf 15637749897) (lf 15637749897)) (node (lf 64327672045589) (lf 990873288258060308) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329169461) (lf 8560136001704948105224) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 26939175837705) (lf 589891) (lf 7453376426261984362564) (lf 26939175837705)) (node (lf 64325255864341) (lf 12214403126) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675162) (lf 111057050353712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 7748461250260765179916) (lf 8389615675) (lf 8389615675))) (node (node (lf 31338296188937) (lf 9150593946049359642640) (lf 31338296188937) (lf 31338296188937)) (node (lf 1423171021246464028) (lf 1080980466318344264) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 843811) (lf 891820491177246788) (lf 843811) (lf 843811)) (node (lf 8657969249) (lf 7453313349478921994260) (lf 8657969249) (lf 8657969249))) (node (node (lf 778267) (lf 85766739230748) (lf 778267) (lf 778267)) (node (lf 58829979607051) (lf 1044957718224109576) (lf 58829979607051) (lf 58829979607051)) (node (lf 1925227) (lf 7305541231908302716936) (lf 1925227) (lf 1925227)) (node (lf 3244337) (lf 945863679390810148) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 7305793452179133595690) (lf 1204363)) (node (lf 2214830097) (lf 981870486714122268) (lf 2214830097) (lf 2214830097)) (node (lf 16040714443) (lf 882810539720867852) (lf 16040714443) (lf 16040714443)) (node (lf 7584211023) (lf 74770012209160) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 3375473) (lf 7453376416366379712562) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 102266258800686) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510330671253) (lf 122608700391460) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 666609713080860684) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 702640710196887568) (lf 9002956974950468698186) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 954865381221662778) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 945860937054306354) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025498824769596) (lf 8117477196528920117260) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12550627467) (lf 1116988373152940056) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 9298140914424935563348) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1004413780866187334) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 9002902902068126203924) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 891813885987192880) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 837761893560385576) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 50033618231379) (lf 1044957718492545036) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200723048) (lf 828737101985349640) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887580933094851559428) (lf 3473785) (lf 7748515317645549535288) (lf 9887580933094851559428)) (node (lf 32439284441139) (lf 13825065012) (lf 32439284441139) (lf 32439284441139)) (node (lf 16711868629) (lf 134148203995172) (lf 16711868629) (lf 16711868629)) (node (lf 66528440393833) (lf 909804095509135372) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 83418980732527781374738436) (lf 927820693310439440) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16644513974) (lf 131955220676686) (lf 16644513974) (lf 16644513974)) (node (lf 1135030266232520860) (lf 1004411580903374904) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056879) (lf 945837291111481364) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280076) (lf 14362001432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834057990151) (lf 105012487553032) (lf 47834057990151) (lf 47834057990151)) (node (lf 1958119) (lf 1044946171204460618) (lf 1958119) (lf 1958119)) (node (lf 3424537) (lf 115454224236580) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1171591) (lf 3342675) (lf 1044942872669356080) (lf 1171591)) (node (lf 31339370061861) (lf 116559507521576) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929188018558074372242) (lf 1004406080929234964) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 9002812823478508863496) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956871) (lf 13087408144) (lf 8560172059089269456956) (lf 9731956871)) (node (lf 64325255864371) (lf 981897974504865844) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357895706) (lf 97862910623792) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018101) (lf 1044912086343614476) (lf 17249018101) (lf 17249018101))) (node (node (lf 3691192343) (lf 123154966773776) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109979) (lf 138553095848026) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695200) (lf 891816086688284732) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 1044916484390125588) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730829) (lf 1117024657037197336) (lf 121508719730829) (lf 121508719730829)) (node (lf 40136939708425) (lf 909832137216704520) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487591464) (lf 1099000919389798492) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178789) (lf 909828284765110308) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605869319544422404) (lf 3342685) (lf 6936804531906789441586) (lf 79791760605869319544422404)) (node (lf 10994520702000933650442) (lf 7896161319033439420456) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14832804051) (lf 1044957719029415956) (lf 14832804051) (lf 14832804051)) (node (lf 112434528969722038816768052) (lf 8117450172732132589576) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10035244966473436872712) (lf 14362894422) (lf 8117477227315245695044) (lf 10035244966473436872712)) (node (lf 64324987297813) (lf 131953610063926) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555817045) (lf 120959097602096) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599003) (lf 7231970430594467725324) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428896601853558792) (lf 756690501989793816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139100906021021) (lf 1008926169741606984) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 909834883244310596) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 9002839851673342902292) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319063) (lf 1008892084880834588) (lf 1319063) (lf 1319063)) (node (lf 1053962173398212802) (lf 860268902083624972) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925323) (lf 8559919828922833928200) (lf 1925323) (lf 1925323)) (node (lf 3277107) (lf 945864778902454308) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p39455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154427d44f78aa213da27ac55109e913e62a884f8a29f0e748a7525f8736497a916c39f245946761c6919ca50301148b644a3808e128a8f3c1130586479c0a2527f82fa49f644387bf917a1efa153c25304b216fc153527b823e05523ebc7d703f549e601c83a8a3f305148fc83a8a4ef011c0a64809917a202293ac19703c149ce33f9271875249be41488b0a4db044c91f526b892a023a934c7b71161499e2e185bb0de1499630686130b21498e0d08150a4c31da41528218a4bf019c2e283daa4bb03a40728024a4b7473492343a987220ea2828cf5d20a206c476e52598dfe14bc39c525793722bdc1948a5a88bf0e7c22f525588e24412929c47908e2441a928c0dd0431493e110888f037a1f4e41087d2a49b063c37c843f09b9492e3808364a44348847fb8f3908d63fe22b0c5470ac10ec602083b08be716ec2f946298c52189c2c85249910e22ee45e88baa48f151c11085150ab90cae1958991065a2942195c335065626b2922c0cb03d1490e9219245036a06dc6f352459c2e06c46fe45ef8b7617ba921ce0d1be606cc73a52419f5a44342379128a47f0e4401c814323f20ea222fc66b08bd48de91b89c4a47b320c6e9846f1b3148ee8308f6108de41da22fc12908bd48e61ce860b0b210d9e1c583668fdf207c3f7523794d20ca45805235823e1182919d22b245d48c62a9854f099148be02d8258a45b15442a9845aa457170c2df8768a4530a141b242c3846a0b0a913c2ad155948961cf811f08bd488e3808366a443488479f84671e81488623a846f201d487e1cf845ea43b22643cfc8810f3d486e01f808aa43316ec12a436987160da290bc38b0e020da290ac19703cd484e3b686730e3148462cb85dc84ff08cc049827ea41f18d43188590a41b08cc0498282a4170f8c2cb83a8a2ab45549058ab1065a2b2a905d155134148263b78718a40f0e2c32e866106d54816119809d050520a64408828a407045401b82ff08e246443da81428f6f22043db485b8b3a08c442d8855113a230c3f288ad047a0cd433f52018dce0d128ffc5a70e661a528fec73523f7124c34b51f990561ee640f87b8a3ef3a4c74d846d1cfd47d62c285870e1947ce2bf85810e1945662e29158a3e304ec0de51ef8b4216ec8e451ed8c421e62450c8c9119622828f5c5470eee157a41fc0cb018a20fc02f8024a3d31fac3ef51e78ff61ec28f2d1c90ef21da2375c39b0aaa154c1ed46d98db21bac3b451e3813a0a028f0c287051210123fdc8c30ff5477e1558934a3bb1644342861aa3b704a4231430b870e0c2a8ecc79b1049475e1879158a3ab00948af82cb063d474e0528400a3a3154c8b08025032608623f8c8d70fe1473e2a3855f0376473644291cb91961f2a8e4c6fd0df616428e3c0a5080547160c684dea387029420251c18e06114427b488b911a222a8dfc6f9031e0d2a8dec38b0e12189c3b451bb8aa20e2c3858768875f011c1d751b98d1a1ce28dbc66b02520b4a0f5c65b0b221aac34c41e983d207f40f551b585d611e40898144a367166411e51b1847646be03e91ad8fc21e6e462879a8113041c04451ab8e021da28d4c86911ae1eea8d3c269047546963c48822a347098c11d51a18b0615f41eb519f84620bec11f519d8d7205b418f519b8c7610d28ccc107010d465e32686490ed14656334870b05a9464e2388115028946462ce82ff047d463e11081fb0aba1f5446b8882a31b0e5c32a8115088d462e0a287b58fca1b7644e87b48da31b4436e8768a31305843518181230f1b348c2c7c3111a23028c1c49b011d055e1c3815f0d4a0c34366880711ae22da0a8c6ff09ed023e0ab801502a102360478011011946062f6917f8dae1ba43b45179873a45e28bec31500c609628bdd175029945e630580af080545de3848364a2eb046c08c8218a2e70e3c15351338aaa18dc213483f838a073c06282190232033c01281c5039e44ca41ac881106920b6461883e8f131e244165171905a230c44a4849914e2122251c39909451fae46187ea8f2720bc42040078f26216a000c0070002225e2d983c68f1b1e3444b47ff8f261ffa417c78d105d45be1cc84990759128e2d584a2a2db0e642d283ae8947128c1d8516b893245a61cc83b08ffb0e641d747ed8ffa22d43f65167823e12140aa516591121eb645387aca2c708a406381e2a2c3059c0b58024a2bf05a40b28024a2bb154407180df004a114c27b84f50c0e100a8adc6ff033213da8acc06704b11e664448799114a190a8abc11d05a51a76041808500491a5e34e85810d2d45568aa8333064e26b28aacb01064a27128a9c11d22a3198416950cd83fe081c0f350bda17a430420590cca17b103420790bca29f06540cc8404a29b1d4c3a8839b073a109a8a5c01d0b12096a8a4c2010412079a8a3d0d505f63f8a8a2c47308ce43428a1c30f067d08ee118823aa283161c164825aa26f44ec8a091369dcb3b9475c82e91e0d45068a08ff105b6424289dd13b05e20b641768fd6a27344e417882ed1f89450616f82f51f9144fe48488df055a23aa89ecfb705d240c289bd137227744ec17282fb1f8d44ee7f382e1211144e67da82fb208d44de7ec907f05d242e289ac05f2267018c10c43b3808a0eca898c04302a944be8979131005200b474f5131a25e380c0198de6a25f00ac01880371bd1) (ReplayFast.packedGroup 6 0x4a2a99bc39f073a13d299ac6a706154cce00d814ca66319dc09d8faca5cb4b94427532f833a086240bc7d1102d234e0c586f711a606fa996c7bf0f8d157e28d855ea6570a1c8b9532985a20b3c09291c0a59b0a14949c0ed252504c609892cca64f45d40a95325807e480c0125323a4c24a22983c0410759491e1108135260e491a990c1990a52079a98fc11d02a54c762bf858b0d314c5e145931690eb21d4442531ba5aa0ea298cc759257d4c5e1638024a62b064c0ca869ca6270a1490b47ff82ba056c16187ff0f210d360c5834ca623064c0ca8024869b0dcc1a6530f82be0602986c31905a54c2e43a884ca6131584983d27d03054c1624d8152a607047c2428152a6033b7476a84091db14bfe3588768a5fb0fb497dc62508314be63328768a5ef177497ac78d0fc14ba60cb92e8a0db01740435059a0da103c2069058a0db4174205906ca3db1ddc8f68560a5e71e1c3ef823ea5e30a1495f8209242d4786069862123c14b1e1b992c6a5df1dc494452ed850a1d343a8836904124afa975c151236e488a974c285257e4b9e3ac8368869b1bdc1a6483b907622223edc7db25cb21b425540ff80ea03fa971c71b11a2222c2ac52e1844e01d496fc56124fa060296ec04507594b6e3df87aaa5b306fc8e588850ab54b5e11e92d58fd220aa969c6f907da137a968c0db08354b3e38584faa59b061c0de52cb8c2a1642964c0c901860092963c18b0a36088444291cb017606fa962c24122a94b0e02180ce859b1c140cd82cd06d54b0607092bf850a45ca95ec76f0a46063437a83ed0e364a9c26f52bb90e61f2295cc1a309f1234e38d87d38fa6234a95bc6f70e354ad602d8256a5671dc428b928aa56316ec12b52af8b520eaa956c19909f14aae30f8418a55317141ec52a7907a234294ed29d0c851cfe0d1870b09f1191e1a6827d22e51906323873f0c814a960709172a547038494a52a18dfe13e294fc61f076e106a94ed2990ac14a6e1db83e6a533222c45447af8f5e03fa94bc0e1050a4a563169172a52718dc8b952918b4a0eaa947c007104d4a3637a84dca5174a2438d926191262212926c8930e3548de00a921ea4531bd438d520b8fde1f52901c05700b208628f1c1fb0fb9478607e86430f5f1ebc45551df8b3649ca8eec5a10bdd475637a88aea39f035407f51c59f72166c7e251b98ee246d628d9288a36711b47aa51a3902e1dc428d888b2511206640c888ea33f20441a55191825219ac16a483f808620fa8aec0dd22b9463e1c7926091bb0e348ea48db8b4e477246cc547231d216e17a885a91af08848e7455d8eea15720abc32d02ad23562a4924c919700bc90548c9871e48a2195c32b246d231615791de918708c490148bd8bf2478a45ac39d23c122be2a491c4912f0e4c44b48a7806e4642452c59d233d223611891b2910300e48da4089807a022243cc779237120862cc91a2846f08c411b428384660a0a140c23305010fe61ca83f887870e4c1e143c987260f22186c38706190a761c4829c86130e1c184429f87120a7a11ec231047908e61188238847f08c411f42c5846a0b12160c235058111161cb8444878b0e4c1e243c787260f1a1e5c393079511061cb844088930e5c2244443872e110a26fc54909bd10662a684188f9720843e5481990422062406c82110191f1641087c48f5f20843d741fb911a07ea433c88d10cd1f4644687d090a72234429483d911a21e240fc88d10791f0e44687c2801f207c007481d903e20723f4c81f0fd11e8640f87a09007207c401479591021e5243ec88110f91e9644087a490bb220442e489d914e2292428c8a710a120ee453883a90cb22f44324805917a2012436c8bd10d920e645e88389127232c4644875919621d2431c8cb10c5211e46588469027232c40947d991ae1f623cbc8d70f2d21ce46b887290d3235c434484b91ae212a408c8d71021201e46b880691232274457481b913a206a407c89d101d064645a8190908722d442147f7916a1fda3d1c8b50f451fd646287f48af7230c2bd478791861e1a42ac8c310a91d2e46c874a8fbb23743a547db91b61d2a3ecc8d50e9515ee448857a8fab224c2bd41fb8fb607ea3e5c7dd03f51f1e3ec81fa8f2f1f540fd41918f8e0642007c797001d1e563ca800e8f231e44007478f8f1e003a3c5c78b001d1e1e3c3800e8abf08842a3855f110a232c3e5818b037a232437b87191106235c40882eb06950d3e1c2834e86970e141a5434d870a0d3226ec54909b912a62a584a88957152c255441b8a9a106a223c397088d4a262a3855c8ab3151c2ac455b8a8e156a931c55124c5492e1c5924a87630e641d841518aa205421d9c3990765488e1c59222a46b0e7c91a51d78b8a475a943c22723d548162fc9204a3a70e748e951db8cd6476a8e1c39d23854a1602e91a0a37f0e148df51c7873a471a1d7c399075d47062a891c0a50701143fe516b8b4a45aa8bbc38b22ed456e297915aa2df011c8b744278aaa109a279c55109e50eb61cc83ac87570e641d54407873a101a200c39d08010ffe1ce83fe88b70e7c22d436b87160daa1b2c38b06c90d8e1c5836288c70e7c231445d873e11721ecc39b07b112ee2a984ba863f0e3418f43db87360f6a1ebc39b07ad0f4e1cd83d287ab0e6c1ea4403873a100a202c39d080911861cf846089f7)) (q (ReplayFast.packedGroup 6 0xe0c0ee81d91962103c6024bffa82a0e341c7803b1a1a346417082e705b62f1462085a71a62348c149829704761f9c3f087a510521e345ff8c4d00b6347c12d8d4f1a76161c9e486bd23fd3136a0a8bf317b22ee41ee93b108ca0ea25ffc38b0706069c5ff81dd27ba35242078c1897ff2ffc6268c5101ee024c05f53b1871a0e3c34d858704b635c6008801b02a534c63998d23a7ba34c268fc273275931065e2803b282a36cc6f08d711902354c2d983dd276209cc5fc8051283a0ea4232808f03ba07646ed840f18812f1612e93ad04ba0e345e2833b1a9d2f16131826917893466a1894151a5a4f9c6948d1904ba09a49d68bca9a3300ec11d83dd0b4e1f9c3f088290f1a0ea49e484650d7a1a6434b865f0e62347c2338d229a1b00eca1894150cde0ba417a8d0d1a3234a41ee93b104ba08ec3f387e110521e341d4867527914ec61c693b0a877326c1748d12a8734bd42ec54378fc21e349e45435a63608f2a19c05102ea01faa18c38b071a0e3ca17c2d1059e161c00d825aa7cf0e2c1c68d1927ce36caa16c5850b5a471c20b83c6a857041ca14c5630875509ea0a838d071e16b42d9825b00b62f62a12c58504b5508e01692d4a8430e2c1c7941f8c1602bc147541d871a20ac41287a10fd21e3403f888d0bba0ccc35e833f1aa5505e01682e911190f262d483c8a3374bd42ed5169802a45a2636c58508050f261d583c90ff930ae2cc92f71119302e07b91b087931194a0a838b071a0e3c0088013002a009c0238041008a094c12d825d0b0a161c2d685bb05ae302c1e48dad18ce328468c859902260b9c11d87e70f6e05140d984911b4d0f261e48c7b1772311c2cc83e100a208ec3ef87e70fc21e243cf878d078e01f42ed841701e2466a1e4c38b071a0b5c23283c9177e2f2c08982e7046e1f9c3db8145036612445f643c987160e3416b838f051e505c2028c2b081a0254a0e83c907c212446ea43c9846201441c9838b071a0b5c63687890f0e0f2408a8113094e118c68f541d892232c2a0dc7df0fce1e1c3db80b70289302e1c5838f051e30ec5ff8c25182a2ec46028c0b07c20b9c0288403111a105c44bc7df0f12225a68ec093022e506411d4ccf90ba1f9a636c7df274608ec17385991a5130ae6368d9b199e2f7c6538d1d072608cc049805105ce044ca0c93a2981730ec5ff8c25182a30ac5d88c0518160e4c11a82e70226014404e888d28331e543f354178eba082c240849109ed50561c6838f28271714033825a8f6b00dc17981750f69504600c825aa81f17fc8e1540d810e502e00c80cea813011c24f83aca80f10748bc54058b660f0aa01c4e12385500625693ff80ba0f629fec5ab07554fee2b184c6a7f3194c22353f789220eb29fac7e5112219ea24ec49d07554fce32f8692a7e30e2c1c681290cd60b5a9f7c5ff0c354fb624a93eb8ac6133a8b5c04722d5000e001800505061fb416253e9828649a433f53e78cc20b429f2c5630a854f8e00f81528f471e8c3f153bda77a08f29f0c6ef067d4f7e2d18698a7bb0e349edc6e7067d4f660ed9130a7af197c398869aa7ab01049e9c5a90ff91ed60a187b511194f4635e833ea79f0f842d9805107914f362d583b0a79700dc0a187b504794f261ee85b324214f1e2dc83d8a78b196408b8444a787047c0a953c18b56125c1d853bf847e4ef633f93bb91221f929d8d3b106794ee602087fca76f197c91a53b5a2ca4e2a9d9ca41065226829d8c755071a1d8c19d86f0a75f1b9c19e53ad871a0e3c9d5c05b04a54ea61c286f70fb14e9e55e8371161d4b5696a823aa74b161c1eb845988b212ea97cc66925f14cae012925d26554e8e01b8236a74302ec10f81bea73f16ac941539da2e60a2412285908d8b1a8c362539b8c02186a97dc0db25f54e66351816109554d1611380d5268a15829cbc02d04ca167417a939580fe46b68d6823ca727068c38584f68e331dc438c5391844a01d4984538f81ba037c0124189816e06240df538d83161bdc1a5521786fa485a9c5c2270ac120564048814a713148c4695067a0ce0f7c82f53878a362a1a9c2c2651f854e0e2cf83a8a703498438f48d386e6234a9bfd37f27023f941309044a70309bc1348fb4a6ff38fc73582631c45223e44388891176227436687490c7d20362b0830d101a223a9bec48309754d8e1969362861b0cb40af86a506192a562e78a94a6f705b425d498b8a06262a9bcc6f525154dde1128180a6eb1a8c364536382be4d8a9b9c19303c1048e093812304314dc62e983e6a6df112c266536d8a2e14642808a30a6d712c42525369884e10c29b3c5170a32144451653658026006404553638eea4b7e11292dea6c30e2c0cb8218a6bf065c1b4530f80ea4c3a986d141261949be9378678a66b058c99a535da67644da9adc19724454d663308698a6af14d41159214a6ab063428491f0a3c3087c3b780bb23c14c4e8b280fc916b065c98941798c6e4a4c07688b5048609141ec842681eb062c1c2821f01ea06e407980f70f8e1efc0bc40f58f9a1f243df879701ea05e29a9c5a70d294d46149934fa52610d29a6c133043a06f29a5c7c310154d261748e4ea68f00fc043534588322144444534386f648529a0c1930292078a99fc2bf237d4cf628982250e314cee08e82ce8e334a249308718a673118c252528b8ee2) (q (ReplayFast.packedGroup 6 0x33c45d84bd380fe30641ef80cf18ce069c23c8146827b326c5e98ceb18c2167417a802d02ea08f43f387b70f3e01ec07880f7183e033c0d388c3027a360c08993f11a2520765e6838d071e16ec12d801b0022486412e8277103a326c5ef849502a52f7e2ce8bd3005a0bd411e87e5103622443f3879f0036006402580111b122f7c612807b01e2033c0d38bec984b362417a859d184a32545f6c1d917da355a64ac14f08ca0e340a784851b06195433f832d140930966c481a7029e11942428d830caa148c3404bdf9b1216745e9802d05ea08f43f288910fce1e94675801b0022307c07b8bdf184a02fc0d38523029e1a0424286551b0530960498095198a50846be4bdf80360044647481d871a0e3c2dd825b0036006402580112432097413a8277282a34d4647859b176200bc5ef83a91a7620ac07887e9103a309460282f50479301664380f718093096337838b071a033c0d381d904764d7464a8cb117db1c4c1bc4bdf8cde1d743aa83df1b4e103c2048c251a92366a5d8c66f0eba1d545f6840f08122ec45ef8d498bfe1684327861b052e1ce269ac38d071e16ec12d801b0022486413b8d3503b612540aa4d3b805e0ea48ec807c9a6b0854101810d19e3158c327843a991f11940a94c5b853218041474c1980fe01ec1ef8cf101ee30925e6c38d071e16ec12d80190096004490c825d04ea09dca0a8c8f1a6a2f3469d859f00760f7c11d87e70f3e20a403e8c19075203c40678d451aa611e42398c5b03b635226a2c5bb1a63168c3718d298c9e17b2691c6e327d5347e241921e996f17e49059204983334ec6718c1900a2351216cc3c905b232dc2cc8597193532de6c7859f196d0b661e482d89a3b161430d486f90a221ba682c5a70d26162c30d4cc982c24dd4645d18502f931ee1568aa2987718ec2ed4bf3894e132a5ecc5ff238d2f162d387310d250b665e282d9193650546508cc9196d28f69d98a3c978b0b64a0a8755071a1d8c1c78bc517e636b46bb8db3072200ec61d86bd0de2347c5ec826907c608f43f387e110521e34465921108ca11b423c85ad1b42319c12d811f0022054a61dd415071a2b2c361833f1a752fce6458cc917e60e348aa833f1a9d2fce6648de1286234a432b803b0eaa1d8c35e86f11a3e2fcc02883df1a3a097411e8d050fce1f943cf8829112201f41d4867b01ee119423984790e1e30ec6ea8c7b03b64f9268ec38d0675346623c926c9a1b00eca1b823c99b3014403f4cc987ba2af2645c7550ec6363c6ca8c8b17a6347c69a8c418de21b0c5654bc585b250541c6838f188200dc5e28d771b1e322c2d98bd3275a016c12e825b047a16142c387e50fc2206c3c68cc90e1e1ccc3988d571a463622664c5a71ab92f1662080370cde0b64a0a83911a322f146d68d0d00d209a41f1823d0fce20a44658d1d08ca11d46648da719b234c2686c0370b4e50541c6838f17b2509c9d6805b04ba096c11e85850b0e1f943f0881b0f1a34346aec61b0d2a18ec35e85d89a1b1c3c39987311aba348c6d34bc58cde346408980370b4e0e341c78bc507ba0f7c5f993ad00b6097412d823d0b0e1f9c3f287b71036343438787330e6235b46ea8d23836a0de2686c75d04161a6c2328493090605146ea84f70a4614345784bc5871a2f146918d0d04ba099c9d693af1799348e01b85a7071a0e3c5f993ad00b6097412d823d0b0e1f9c41483a908ca11d434d87311ba92f160288bc518a24f746a74cd98dce1cc48fd4c51806e05d41329394988319bc16c8c510076346462093b100a20f7c5e293dd1a9e0994691823d19b21f9c14a93d09a470994691823d1ada1f9c14b93d18f3e341461d8d4581ee01f25e2c03b0722169c1c68269178a08f4a1187310fc2232c3c6846527921af419f869922aa197c6a484671a894ec6034866f1a3200ec1c882d9282a36b413483e3047a1f9c41488cb08ca347466493dd1a63169ca0a838d071e348c6ae87330d3609ec2c382549a470e2c1a48aba9a3b0a54a108c250816366a620c66f18a234642d394150716348c68e8c6717b2310439987311aba369c55c8349081e332414a8c249a47169c1c58c7b17e6310439987311ada375455c8349081e336414a8c3a9a3b3144686825d04ce4eb49ee8bcc9a1b0f74a13803b0722169c118875d04160e341c7823d0fbe1f9c3f0878910521e341d493c908ca1af434b86990e62161c329858b0cbe096c2bd84f70096006402d83c7080a0fbc5ef4c51a86250541c58d771b1e344c6308c510e1e1ccc3988d571b12322c5e993ad04ba08e455c87e50692206c6628379052a06dc60f4c8b8b660e34134802d07c208f43f0878d0bba1af48aa833f1a6931466c794151aee169c6208bd3005a2f12620c38d071e016c12d858717ff126c34d4bc58b66169c13483e1047a1f843c685db0bba18ec35e861b0cf3162c34a42d9a82a0e2ca1882d91aee326c689943b072608c417082e705b636546ab8bc518c234d42d387331a3e4ec41c18bd3091e0764149802d00a2360c60f8d1d19890b66a189415071a2ffc65b8ca119160f7416c8c8f1a3e2efc0178c51197a195c17582e5188e3254620870f0e6e32c423983a9104e22449e8867898830e2c6204c5197fe50c464582d927ba323a626c65f023e123c90f42d987160b7c16e82d9197a311c64a87331883) (ReplayFast.packedGroup 6 0x17d42ce83c10caa4abc2328041008e009c009885d1c160bd426dc4db047d2176009804700820f0414085f50b3a19549578465004e0054008885d0476136e3ef8855088e13442028e1309a6136a42ec25d077b353c2c38d0e850317d40208047004e004408b81151c120a043ef859d047e0bd4705823b04ba381c4108e190b76353a140c115008e01042fa92af07820ef417a82fb1c1a045c00680470082382c3f58e090b3a08c432a8015002600441cb843d0526343c7028587050215ec2fc8e13080a12449c9830f26510a062b8828105360c3c12d43bd808e010408a859d0caa1194013823f0fca224434083bd0e26136a1dec4650caa167401380470082045411f87e511221a04387867f0b520ef470586c31c322006327861a877b00540238041022a045c704800d1a1e01040238e0d08ca19542ce8027047e1f9444886810e1e004c008843d0b0e19a41498e05077a384c20284910e974e4c27b819907050f069578041008e17fc1e081151c26103426dc4911c2d0f0695785f50bfe162c32a84650082011c013801500221d2c7018e130462167404a83c10fbe08fc32682f505a60c3c70543c18b0a17dc1cb88550af61e1c22284a70782136a3a5c5f5255e010442e8801176e20042ce82ff008221742fb865508ca009c1cb885f0faa11143a583c12836229a3a5c0110b0a129c1ec85ff00823a14206874a976f1fa44534801808217fc400485d846208cc3008e1c900338ac3f7c40d0db11d2e2488e868db31244717464d8c9a0ba41758e028c9b382417f8e208beb010436c8e911c66011c70d8115255e11940138015002617fc20284d10bea1fac42a844718ce15e42b786531cbe36b473c82931c7648341a382d48beb4abc00980410db23a442ff840509a238cc0238e1b022a2fe45fe84650b52009c00a801107321f7c3a582e705f20bcc72f8e791cda46541498dcf0c9a38ec74e856d0ade111c42f87ef241a16ec1a38591059e19948cb85f5067217b23a5c7b108ca1d2c0a246d980824abc20686d88c9b0bcc73682f91cf20b9c72f8bf917fa373c11d8e9d04ba17d4324864d25f2344a3a5c1b30db3124474d45f58be217d42c385b505aa0d5436c4623828a111c42a87b089b70f6470843db90ba20021dec5f90caa16741188bb717760e5c11f87df0fca1fac2bd83bd11220a0426984db0cfe188c34043bd872e20b442a857b07f2110420b83bd094e0f6c70846238c461db4350924d0e95378617e81b12325375637f84f29b9f166411f823b05ce0bcc12e8e5f1cda0c3c6898db38b0e09626d6c2f90362462c11f4da78bfe100a6d0c58504ad366e30584049b2b4bd411d4d8f8c7636262b184309b071bb43b44d7d899e355c3bf87689aef14e40cc85429adb14e42a18d5d833213ea6abc4cf0d5a131a6a9c35105a90f1e2d983e100a20f1a6a7c30f04b135262d983e10bb934d621583d69a270bcc169830f1cd9343e18782d299e3217c3dc814299d71af42654cdd8d724dea66cc57f0afa10741eb8cc58032100a65ec03b047d32c61bf9356994f00cc0168df499430a2c0cf8362991f045c17082c5191e08fa64dc2c511020dcc3404c958b3a195c11e82c3191f1fec3ef4c878dce47f2633c1170cb2111a630c5a70d35311e2d393d6984b1b9c34b4803858a200c3ea4c1f82ea0f8c91f4c19807a503260ac015003e033a605c6ef068530162d08d2897db0e2c1c6933a97cb1b0c33f4bdf807a46625e6c03d020e41b25e5c07d243a176a5d8c5b30bb5207602d93468f3b0ab44ce43c98cbe487a16cc38b071e316a09ec38d071e0f2416c921904ee2f3409e881d17621e7401d802f177d1e761c6838f0b76096c00c8011243209dca0a8bcb19422efc65e83df0b462f7c3ce80f1019e076c5f2479d871a0e3c90c82770b76096c5df941519420f7c025825d00fa1e743fb838d071e48642d18c870b76097415d863b17712f961c6838f22961d741058cb10812329ca0785ff09ee197c2c84bdf977e0854101810d180a255a5e5c38d071e16ec12d801b0096004490c825d04ee50542cf8bdf05da0b6ca188d0f27ce2f2c66e8d2d07be2f940ec8c0b18292f9624d815497bf167c1c6838f2432097411e87e710520e341c785bb04b6006c008921904ee2f7c9828bf897bf0e341c785bb04b6006c008941517be36cc1ef8c8f07512f7e1c6838f0b76096c00d801126092f4e57b832d166d2ec640e813d071a0e3c2dd825b003600449828d94903b04f45e68bb110392ee637185ec903b36541c6881c97630e341c7921904ee16ec12d801b0032012c008825d282a2ec45dc881d19012ee601d859f05e608f43f387b70f3e2f4c5f28143028e044c08a81a717be2ee45e54be582ea34c45fc4bdf87160e349f882d70cc2373a5e9c59f05e62f4c1d18c5097a70e3440e8bf89773306403d80f1019d2ec61c68cbd103b1b8c8aa413d979a0e341c785bb04b6006402580112432097413b9415103a04f42cd8bb119422efc62383df005e05d423c8cd923b20ea25d8c59b05ea00ec11e87e511222f4c5d8817518ce0f7c55e4bb18b3608443b18bb908f22ec42b18bdf09762f9426686550d7a19fa5efc47f15812f4e2cd803b05ea08f43f3879f0f6e2f4c078807b177211e40a18113022a2f2c9f88be497a7166c01d82f5047a1f9c3cf87b717a6)))) (q (q (ReplayFast.packedGroup 6 0x1312638c48f2355313e5df8c229007128c1f9cd2b01b2300c6258803189e0fca62ac30f05a1313e2cc8803273e319401d8c4f10561fa44108c54989f1544a078c710752102423291fb18f1200ea28926918c90fce6958c0301b251046328c4b0076320ca378551281e31c41ca85990462513c2a9947107521024232846d18f231d468f839f23b6117462f8c59021e0bec1f788030692313a1f7c5510aaa0fcc1f78adea8e31544a078c71072a1664118944f104615ec2fc8c4f852a313aa37c5530aa2195432b8c751c263162a36c1db0a9e1544a35c4950a7551a60ee808ea8cf2efca04d40918455196241914a891312248a55463a4be3332a30c01f02a95146a2883dd18d534ae7028d2aa8bf04740a64dcd80662082695cd2b1b9a517624a9420a8b72c641568a9ea34f16648d354598b3208ea245c48b2355515e2d99455a4be3292a29c491275d37366958dcd18e151462a9855507c60f5402e8bbc9b9b02cc102820d1b9a0784a2884911a3d37366e69451881631926e6c54f0aa2124429d4d2b9b9a34aaa27c5530aaa16cc92f8c6aa7af12049eb4dcd9b9a512624c94209b9b37342079448a89b154c2aa85b324be367aa25c59707c609a42ee5449881a3602a23c5530aaa16cc8f1d25f1af513661318cee89af136426b91e2a3a700fc8a9c2731bcb016c0454dd98aa6155492f8db69b9b36f4a108499081636326e0c047075936c62a985550b66364e92f8daa9a5731e42068c70997b1664019823e9977134c6334c7f823a0b5261fc30f22a530a62cf8cbc910315442aa91d281b30364a108493110237625fbc54f0aa21cc429f4881a882364c2048c2881b3153c2a985511bca51046c98e050b363704204840b1bb230fc5fb80d90a7614e40d381db0e1e31fc01c8cbb13b237341cf91db245a34ac329888093b319544ec919297ef51046c98e051b8210246ec8de50b36153c2a98465289231fc65d847f1b9a19549f894411b26511c5fb8de5005e11942cd88b110520ea41ef8db0a89351046c98e051b82102424a8dd8a88f51046c98e051b8215542a7840b187e51160838432a88701149fb54418a9e155460bcc17086550fe1ff857f27711e460038790a87b153c2a9943b8922131aa13c465098d508e23294218a9e50762a984c6a7cf1bc42664db1a7ce36c2905c1a724151f1e43687c6a8371254918540d82c208943b8927f25114fc6715867ea7d712148d553e78aa6155492f46eb80ba1baa06cc47908da036463f53dd8de248c29ebc45d245a45a62c09168a7a31b9c91853958aa615546894cbb85fe32ea934c5a925052206175854f0aa24b749ca85390a76364c38781a70b361a049348880a3f7153c2a891faa7671cc4954c49325514ec6398854f0aa2128429c53af8a9e081410685510a76347c0f053958aa61544232847908e2364c6e69357875a005422e53298b524c1624883aaa603162c23152a98a9e154429c460b8aa21554057860b080d49b633082d4a4331cd429f520b8e1e14fa06cd1ab1b99035e06b80d90f0d46662a985511c25465e023849902a538762a7855309992766934868089b7136c70e89d70a36276270ec5050a1e2772614ce051b81305e10b82050b524ee4941810c98274a643224bf987aa0f4c008857d0ff92efe61f8c290b2e2efc60e8c131c3a300c01c9197075220ac41287b90fd21e345fc86bd2462305c8cc8c45092630e40da814505f230228cccc1d05fa08f46044c178aa615440878115022630cc60b866b08c5387661f91991c3a2efc2a78205041a154404781e723f71cc429c4e1da33246ac6198c3f182630a42cb854f0aa6311470e846d075220943c68bf923b31af426451ab8aa615447485199987e2efc60e8c290b2e119424a849b090a30e46228c330e26195470e83a9104e224434082fb1811465e232847908de3114619914b8cbe48b2748c11f08b9384e1cf91da977f2efc609cc0904c6304a5dfce1d1852165c7098e05104620ac4128bbf10aa1fa43c68c3917f2388435e8c031d223114604906d85fe08f2748c5510aaa1ccc8ff91fd0d2e162c32f8661187211946198c1718ce134c1ff8c2e9c77153c2a98e2b8d7a1332710c4951a3d387601d8c089c2738145df8c391a3e119424a83a90072300a702c5510aaa373e2ff83fe9a3f153c2a887370a7130a62a9855507c60f745da8c291a2701741ea4bf98aa615549e48beba4be30a25dfc409081e30ba5dbc7710e3d262e38581a306d1261e1b989b290bb4164980483d9d423d642058f548fdf145c364924925111b6603392a88abb151c28986710aba17d692486c889b7261c4c5898887831dec8d542818246347a0d6c041008e0054009843d255e17d41e081ad1c062f0c5df82810c9a0bdc71184910db20b3c16a84db1c56100c20e841f19ba4be4376856709991b66717843d272610142068e2a850301040238e03022a195423280270026136c715840509a2111c42f87b90501136e02087ee8503464c0d986d8835b009c14085f50b3a4abc23284db1b5a0bfc118865500820e5c45388c30fbe1f9c3f288550f6e2244223844523261a0433f854902c206b40d481b30eda1bd4351871b119a2344436883d0956137c04a879500a607ec2488bea89b70a042fa859d0782195495784650082011c013801310ba193426d485d8502) (q (ReplayFast.packedGroup 6 0x20219ec30f067915ce2a9855523551356134859905e61ed40058c50809f4e5402785850afa15442aa84d5020e2efc1ff93b91b3e102c6bd44d58a9e155421940978aa61544087811508c6509a027c6eb194a013c0408d4f189e1bac2e384d5012e0bd41768d2b07e637646b08d67177d135602780811a9e313c37587530ec2171c26a8d7b27ba4f9a26ac6eb04260fbe5df840b1c0a367a109c54f0aaa511206bc4710cfd013e375805b00061d9410b82130ec208d415e804f189e0c7c12c825b04ba32948b9859905b6182c6cf839501ae376426a8037047a1f7ca3294270cb20fbc2bd44d59a560a545df40d7989e1d4c3b085c70cde3102027c6eb27623294027827300b6154c2a8859905ce00dc67a8263047a1f7c3fd92d70ca61964a138463002a022a027c5c723a60fca001c5c70b6616bc06b83f31a42000c040804f05d2313c63c8dd88007171c2d685b300062f7437580d707e6353c62791531a36126c6ec40d78b66000c5ee85af0b5a348404bc2e705e602046a78c4e809f16bc16d8d208007171c458944707c6035c00185b3009e17346ec40818aa6155460f404f81ae16cc458944707c600bc5d685b10ad615cc2ba85770aa615142aa8c79289e0204232849309060ea46d894271046045442a8445088e134c26a944d0c16013c0b98171095621c43e5804d0f0e025ca31404f8b6602042419427092636c42b9846501ae31e4a2781151162511c1f1802f0ad60ea44118855088e1354222882b0f421ee43738bad0b62153c2a2813f0a0a013c2e589da81034f4406b404f810201fc10f804f009a1f1c25540d78b66154c2aa85c7189e454c6ec80d707e6126c92f8d1a81af16cc62791531bb222c4a2383e3005e15ac2b9817501ae11942498483075236c4a1388231056045442a87b9088e143409f40d782ea16cc8a98dd904e222c4a2383e3005e2eb42b585750aee153c2a88555229648c4a1386bd08de04541d489d513a2274c411882b104a035c3dc87a10f1a04fc03f85e1031a1414027877711b122c62d785b30b5a50d44588c4f22a6376424b8d1b05e6348268dc5af0b66171c69583f3177e348416d82ed1a3651c46b051538b5e0bd469048b18b8e4f5c2d694350b5e16cc2e68dd9092e1b9c2d586990cc2346c1738d208b9b16bc17f8d208b5f16cc2e388b10b9a511c8a98bdd0b5e4f5ea2483f2a2a701048a945af8b6651cc6ec85cd288e2eb42d885af0ad615cc2a985450aa200ac69092730fbe1f9c3f288550f6e22443ed93d7284d1f6e08a8471088a050c223867f0d02058436086f50fb527660da871313b151ce2e694471162125c9e8527384d208f22e6c5b30b9a49cc232847908de37648a59426a4e722c42d992731bb2519e3738e1ca5af0c141878d1b02260b0a939c5cd007217246904bad8aa6155492f8bac8b9315ac2b985c88b9b16cc458856b0ae6171c1f98d2127d631e401d94271bb211b42e4c5c924e60ea42e592d68b9315ac2b985c90b9a4ef2a28d3bb0479353e139805b1a9d1ece3cd87b2a357497c6b04ccd83b614ea60fd25f1a3522c62d98c4f0a9e154c60f919923562f74666802b284e045445854278aa6155492f8da4999b171c66683f2a7cf31046ec51ab8ea6153c2a987610b8e4f9c60f91990b664e546d28ccd289e509c8d581150ae6153c2a994510fbe1f9c42a87b7088e051428684c7092636c2a28d1990b664e54a288da4a8af099c11e5451a84e46ac08a85b300b615ac2a78553099a131c34684931b6251440a281b3177e00f40458d2104ba08f2a28c5730f62215422385010a162bca9eec4970ea61d849e693dca84f16cc232846f08e2511c9e68dd8a35700dc6904c1fa3563482458c4c702ea16cc2b5857308ca307c0a194470f6e125c4588be51bb146ae2d694350b66313c1338ccd289e084c3b0831f0a9e154c68d811323562f74a1387b4a35716b43b2821700b6096c8b9860b289a1d4c2a785530ec2171c26684c70de2125c24991ab288d50d62a9855507a52f762a9855524be2f72666c54f0aa6333493bc49b098d33362e387530a9e154c3b093e6989f154c2aa925f1a7d2fae134941680071d6c4018d2b01b216cc6908dd9177e03642a9855524be0a542d98d1b05d21544a07944d0ae615c4666809d052e35841a4828300061fac3ef88a4977f154c2aa8bea8eb70fcc08e8d2b0eca085c18791572676161c3ad835122e6096c008814d02a6076424c8c4e8eb70fcc187933b023a34ac3ad8205041a0da414a9467177e308c0f39276a76309cc9174d4d807650d2690c5530aaa515a401c3f31a5615444018c09281e128c9d88cab193e347e2048cb490070fcc68f88031a424ec463c8d4d05b60bb46938d6b1acf04740ec849b226134861f98d2b28ce30e2401cd1f01b216641f98d2b0aa2200c627940f18e251446c0803b08ce0ea441587e90aa2503c4108cf898e331c424d8c791a8e0b6c1768d211ace51c608e81d9226131e63738c78a8df098c1348bc8a8a3134c1f9854f0aa2126c5b9851116fd350e3d088369a3f0fcc06c8d1f1a861af42cc84a3288e33bc13191fb8bba226c3f482389a87347c35e83f31a5603642a88bbf281e47ec13182672762340c2a8940f0dce10246a151fb8076166411e87e10f1a1774a2693b1235710246d84d1f87e631e62a785530936) (ReplayFast.packedGroup 6 0x505e3b686730d914fe63ba93f1844a15829eecfdb27ba388a9f5c42300ce0f5a96ac01325a94f9e71983df200934ee0288d3aa7bb0f7c7ee53d78902337241dc83b0ac14ede09993a5a4fe1582986c3b7095522fe98688bea73b083c086538da43a01f29c2c12308c54dee20f9178a6f3124c267533d8dce133a998c6a50d9949269248560a65f1dcc35293218c7e1b34989c8bb11454c3e444930d913a18fa984c6ef23b94bf65b38ac90666270a974cacb0b9e2af296bc2a30c714b5600c8086a5a707f4104810ca50f08a40f05279883e471a93bc03908f2195c8ef527382c24b7a919c05d07ad48b6114810ca2bb08248ae4c8f8cb2323a140d465050132de1ca8cb6a433483c9ce51f9844a4c2246ec58f11b92f962ca8be483b311ac0ec45c98076172264ac2e9192936b60198dac8abb1db42ae51e98a064de2686c5971a19478e031930ca3b71dc499e51d984464c3a8dcc5212661157e1b8855ea3574eb49194c418b6a310246cc12511b11f1e11087c68dd7089c37545af8a0a16ba8d3c59924e518f601b863c827f165c09f43c187160f026f0c0311bc1462e06d92fca2d30dec974515b831e4b4a6adc2771ab51f6e35c87daa2a700b48d34ca78076329a22cc6b108b1452e1b9938c916b0df445a509384564c827b4c2212371232e1c888ca917b08cc45e48a78462229a247c48f276d37662a8915a9b634dfc12f826d1c61367e27084049acf00fc0a94d618b2e00eca2b4d5b8b461b8c2f94d4f8b6a16dc3b44d218a5a3482185c6a50615028e051809f22e534862258d1a9a3f007c00a810903aa033a68dc19909ed33d6020808699cf0bcc17b8e32997716242c185ec98e301941ea4c51840e07fc0f14c4f8036059c9d24c418bf616842c84c338b7a0f5a60fc06104312fde9bf8beb84d609c49c24bdd82a6078a5dfc22901be08625d6c47308f23eaa4ecc9d905d20b9c7cf49d99ed20bfc85249d393a642b417f8f6c93a70ba41738fae93a343f4174909291b3083410588b1a5f20b5241ac55501c60862401c39b0b8a47223edc48326f51f1e28292888f6b1ed43e38ac1026626f23e3c13b026a26823dac98313ea04e4508475b8c5e1642375c2ad01a64c4c94344e7815a139c20246bf8aa24cba323c1850412191a2d7c18d0b5d173611081bc8b5f08840df44d98eea4dd21f8c65705850cf617f82eb191904fe1ee9278812f153c2a985c70f6a025c09f85a7193e1664a328d87067a508c08a803707e2308c6d68d5b0e66136429e82f305ce34e468b86e70cc21a5229ec037231608f226cc54f0aa2069c0d98d8d092614f21f8c13f012e327ca328d87006e0454118821317ae0fc43ef91a687e3013c0288551281e36041c98789078e0fc43c3433d827e025c26c8c9e827f013c2cb83dd067a16bc35f813f0b9a099c64c8c091a5600c40d89423022a0bbc8fc413f8b8e1f1c3ad86bf0b5e0cf402783dd0b2e000ca118039022a0ea441588250f721fa43c6863d0bba1bac09f47c78a9e154c3dad27707e504fe09f833302891d6e35f82670b5e0cf402783dd0b2e30246958031284604541d4882b0f721bac09f832f02891bae2a78551034e486460481b319691afe35f86e70b9a09741a246bf992617341318ce68b9b173401d8597009e0f74a11860ba5aa0ea22e6c33d1812013c1ee80030b2e34ac0189423075220943c68e3b0bb916be19e804f07ba165ca328c331a5600c4a1183a910561fa46578dcd19f90cf60279465067a16bca1180390b9a182c67e463d85e608f2305c3dd0b2e0ea4412878d0006153c2aa826d0bb618ec21845cd867a5194a338d468b5f165c2a785530b8e0fcc9f58c79093632bc6a38c710b5d0cf602783dd0b8e200c19e85cd276632d22e6c551281e1024655433d8aa2503c2e68039009e0f742cb9423075220ac3dc882310aa0454131826728de182c0a281a717ee33e46818ce719761b9c19e8ce08c17099c1318ce70dce0cf431e45cd8072013c1ee859728460ea4412878d10561fa43dc882310aa000c2a885dd0d7a503c2d3860b052e173433086950e6208ec68f8caa8c171544a078115028a08f40d38cab17ee32d430584d327f247fa31ec26305ce3382305ccb5036a32622e6c5cd191a0be468845cd85ce0b8c64c45cb8462229c8f488bc867b09cc19e45b1850a485a2d7c26723b234322bbc8350fcd15d60159432809f013c04041d985fa276204bc497284102062a9855528a9013ea108575284e025c6ec8655009e2f7401682690b32153c2a985c708ca02041f1857309320fcc17f823d0fca22449f84081812e37640278bdd005a16642e381d924e62fac17f82f501021d6c62741d988ca15d4a1380971bb219542bb8397009e2f7401682690b322eb400185450b8e1f7c3f387e50fc221543db882911221e3446585db0bba15cc31e86bf09320fcc17f87da812f013c5ee82690b8e025c69583f3284607645df45778aa6155492f8cf483b3126c63c8c4f04f607645234097a846013c5ee8269012e1ed4a338c4e8aeb15d4a328dd88aeb154c2a8839f23b602042ba857708ca11e422e922d22d215ca2bbc04f17ba09a4a0b87e511220ba432b85990a9e154c9f845758b8e4fac1f945738aa615548f141d980860bb416d85730102076408e8154876716ac1d94097822a044c04b94270cd6))) (q (ReplayFast.packedGroup 6 0x271aa69ccdd29a554e60338c32a9f71d7c25d94fb073e1d6aa9bd5372aae54e4a45954aaabf091c46e555d91de242c19988e0aab713343af84bb29f60e7c3145537aa6e2712aacc9c1043a2852aabcacb1432545c5b555558b7e18e2aa9cb6714321ddc46b5551aa722d82aa7c5a12a114cbe5b08b330b9e4cbaa42c6cb26ea52145a9554d8afe18e2aa5cabd141a2ce4a888b32aa9304ec7ca55478a2e286aa8dc5892a3554ee3b387590eca1d44a9d55458c06100aaa1c5cf1d32445688a83df2215550607184308143028404f8218aa7f004400980ee80c301841eb553d8cbe13caa9dd22b04b554e65648b692a22285a553c503154d54de4d089c72a22260aa3dd47b09994df69be84ccaa2704cca895535826608743b686732a411f4e37a850f031a1f4aa79c6730eea53caa99c3332a01322e10e8c8aaa6304cc3398182aa5f278409a8a46a9f753ec25d552d8eee4eda46bc51911ad54ae29b8878aa531ccc34d53eb8b7a4faaa93c5fb0c71549622a866caa47161c2c58638a4271d0c44992128fa706f43e99212aa43057c35294c682d30c7c0b48256aa2f1dc40999516a65b05849964c8b8266322aa88c76d2a2122fe3b98673117e1b1aa8fc20702a154461109510aa3b158ca4a551b8b1a18e2a8cc18b06de47c29a5c133057e05f49a5830aa6634cc40be55178a365132a8ac0430299544e28c944caa230dd4a88544d843a4a2444388850f7e472ca26817caa23146c33994f3a9e64a22a87c3d719b954362b190d4aa17158c7bd55098b6a17b2364c7770ce2144ca6486c8aa0f05742e79505805a46bc8a9475b8c661d6a364c76d0ce21b2293ed27d02f5540e09d80bb1d61540609c8675298d4ede0af8225064a4edaa7fc39f0cd6164279dcf3b03210f961d183e4a9fb400c1ef8ffaa9f7113426746cf8cbe1a62365c6cf0e7a1b2a6d8cdb104d64dfaa7cc19908c153d63b894f4a9ef03bc10c45f58eea19d428885f4a9eb145c2ac54f3910e221445d88930d9253c63a19212a9df2cac8c58b30a9db2e1c5bd867515b553ae8ad94e9a616462aa73c4fb040e12eaa72c13925cb08940af927e82c7036c0b192e4a9c719dc56548678a3a0e8c09c86770e3a11f443388d0a9c3147433b871ea9bf19bc37852e5876e1a9c97254dd88fe13eaa68c4cd29a2133aa6dc77125bd53661318e98a9af045429e54d591261c522fac5f50ab1534e3af93eb04b6018c25d47ef8eda145c11287190e861fbaa68c44b19b9533e1d18414a99b016c04354cb827214741d1817f08fa218c3de452f8a5e4ab2a64c7430e29531e64586c8a98b18ac21951cd82664732a61c7750ac15306443886508f5529e00f801b01dd49fe93f855aa48f145411183330eea529c07b9246a94f04cc1998775294e4e92a5fc4fb264711fc2a151cd86ea47325dbd323176d52f63ba8673270152ee4e989d907c20642a5cc16309514e0628d8f6906ea4e02939c16101e9493e1128561110a472c09993a523f207d407b81b89fab493c9444f3b84de098479d49d393a63cee79d8fd5203123063bb927283db350c03e419183da06423e1c6730eda1ef43e1889311821c5c3a186c8a62718fc98986ce9fab0bac17f8fd4a6631f0c4609330a96f38c4a5ac2e91cb94b96972841aa9671cf498654b1821620d2a57d36315fd4a6e1148834903f1dcc2e7863f103e4a6aa56c225290552ae1f68f1e97bb007c0ca8bdca9530584a4e54a783ea235a740cffb04c23a023cdc15f06151e2e03e879b0f15529627c84f3033a487aa51c333148152865b389c316c2527e3ba880ca93b0edc35184aaa937224c45c480d844a2032a4cc7770ac1525e3bb85589e77274c7a149d993b23cea990c773264152561d1851f026a3e52a49c21d141952462b18738a91f090419f827a82af173c0ab4ff387c60f847f9548d82d6096aa45c5cf290546b68d6807aa91316cc615538d80a24e345d8532f96c64cbc57e548786b60862a42cb550b9e2cbaa41c777261e1582996d32d02f952060928218a30b46140c0547f8eee4b7a9b7d36f099d51f671b88bd1d0951ee24284baa8f3068c0cd8460a8ef12448b784811f5604548935475805a454c1f08051235d51ce3df817ea8d31254a3441578ee6055aa38c03b0479519600d8086903f207c4545463844e15848b2d16501f1515e120833e86a704941a95427868a430a326d427021907b63268e1b05ce397a0e0c1c103da070aa2ac6730ede1f44468871ea89f00dc11d41ef8eea47e20c1c6cf11821f0c0bfc18303de05faa26c1f503795126261808ea39b146c7b491cd0385157e3b8855ea00b38cc033863718652c3625384cc956f133c266847f097526c60cd869c926f26c448b832d066624da4d8c94d15960c9448d49a993622b2c55b832d135126c65868333064e26c2586cb0d064a277a7e6c33513853cee8028f3b05d63f328ecca43132604cc4f2518783460daa719c06704ad1e3e352918723b106463268e32826f19cc2fa856081373a2474e83dd1d0501ae339876d01aa153411186c9118222dc3e1885303f64ea43ec817d03021064088809b0dea04cc09b806b03221e3aa23c065096a0f621a9c35305a9511611286a502be1dd42b088870f7e202445d830b02fa0bac36454359f2e2eb47d754338c6e10c2181c1390cea0c0aa13c22d0861) (q (ReplayFast.packedGroup 6 0xb2c31389df244e02cc4b18965127619cc3ce940b12c2248c0e1821d0266332425e895aaab717ec30d5553955e2a5c1b88a9eaa733dc483f82e71fb1189e31382cb2999189ea31827b0c4e185419f862b0aae0c54a9c955aa917173c4ab46278c4e0b2c3ce948b2aa64d8aaaac3711631554e19980b312f555462fd954f8c321642a96c27b00b654eaa45c2cb0f3a0894313861d12c22d76a458956968356140124627938a2b2c16587592a5a277c313862b238e2d0430b8b6a968308943b88517155a2d04944888711062194425918b16ba066427d84f9087a14b45a6954d827219dc23d553184f6533601e94ccaa5b0b2c4ef80b31596185c50c8225239a2daa8b2d1652511546e60a9514a65f2cdc99789b8a9f704a423054e79cda0f7c86249639276258c1998916953b2a7457f54af80c212eaa50ca1728f70ab44f8547396d20ab45574087807a021a4bdc97b19152a761568a9ca8c71924aa7540b8ee625829b1cac9055a2a5a4cfc2ad0ee627c45579531152d1b162a586c48387248c49d89590f6a259410e852106ea51540e1497b8eea01d497081f928c525364cf897b124e25dc4a6952d1595322e9b18b348d9b256c351816112c21dcc491893b19161b329becaa512b5489e913895e954b2a941568b52a44f4df45b049df92c6489c5b3499f93be267c156891a8f3b270c3ce8916a6fb0ab45545363855a2a82997c33315794c86008940aa5d3079c24a81e0a4a31d643af94e6937f036c14f48dd87ba2ec2165c64b059522ae1ee89d891531db45b2430987ba3dca165c309010601a430e85fb0596237411480cb11564ba4619951b2a9a4c5492889c3138a27043ba89b90b9e18fc4dd88a9103e222c4df855919ba13f4267848503c54ba618482cb11ba032caa780690c3a10ac20f92e925fa27144e087751372173c31f88a3115220e444583e90ab24c4e204840f1e414ba616589c311ba0c2416588ab138a08a43b3861d1372173c99088e10d464c544df816d1069237646e82cb0c3a27044e295711386522c4dc52518c3614d41c081e696370dbc58d4b5586de2c3a487c1331d4606dca8542cb8596237621587c58bf65552165c3090bf601a43e282cb25fa22ac9898b672af64df4114808501061d9c3b2875f063e5554071883526c256140ca88dd05a922ae184883b810654ea165c8ab06121f142fd8085010601a43af957b25fa2d5430c8b6104e64944974883b02b2058418f9555020e0b2c1cd94fb121d4ba62fd80690ece1d943af837d020e51cc18f95550532038c1ad810b0431494603494ae85974644034957b28e61d7c41d8161059630cc25d8b528597464430c93b901c61d6c33082cb029a494439b84a5099d494614c94d328f52d563e292fd2aa222ae5b387c586121d6430e87c525d222ac5aa86190702494499784cd0862108c0b694faa4a31dcc06582290bf60c24034876528e6555414c80e326c249425aac30926261d64aa787c525d222ac2fd8b5516662b1c5b285cf0ce6561c86b4b558ee60c24042808300d218743af822529164d8ca398af716aa0c7a455c0cb00d22b2c5b18777115647e41c0812d027207a429b8b4ca5d31f140658229061217ec3b3861d2aba560498a88352aa91f1630e87c525d20c24034861d14322d8cac18aad043a1ddc2b08887110622143df87f1239605ec0fc81f50a32554c2e680b306da51fe14f827d05314c4e1398308a33f19cc9894b55857a2d541b6837b044a4b7ca6181f516722c3c44186f7233d2d5606582290eb20a645aa9250a8e7056496f4b55832e0d9c47c931691571ddc112822900d251fc0b091f9025a04e45a6890b16d62d5498a8d2103c22d741b691e88f8b0c24034861d29421dcca398b33158e28542e781330c7e05fc3e288aaa8e755c4a4594c3141a51cc55e54a196c6560ca5055878b4e186aac2c7670eca0484a4046c58d4619cc9d488b70d895606034958125d30ccc97494ad158d56065658b630eee08942b088870f7e05640bd812d05de04e46288b4d0a6e14b4ac05537851602c2928c7670eca55aca6992509363067c4d85473826651cc44354d3815655aaa50c77723f120eeabd883aa8f755ec03487670eca042c10c937d82b220ee96f8b6087cf20ec1f3480d942a2c5c1b98b64861317ec325830908565552404c77326250c2626784cd0612192caa7939d25a617ec3b3861d0ebe555413d80e3084620d4190956726fa51ec10d94fb0c32450c4048b33157a55a4a9b4809a9762b2c563948b15910c2614a82970186032c2fd87670eb21d9430e864b02060424aaa954f0c6610ac211827b099a133c19094d308960e7c09184b12592086412381a506ca0af4184932f16c50c264048777061226e459b880d15ed2026a508afe861355c4a4c948b110e27144048b0102be0c22ac0cb632b022712ac1cacb138a04cc50c5581844a2dac8f48b5caaff1464a26556daada2b22abecac916320dbc50b557b8eea2d82abcc37b18fd55de0289575805a46c2ab9c0632a7554461999510945f14642808a2eaae308841128982aadf2b6c56b850315a955b65b48375142d55ae302828eaad328341ba8b38aacf08a4065810ca89b1ddca2655658b7a0f4a9cec1ff273955362be954caac70b8c844556196d2285c1b98b18aaaf42e47b882eb20fd552e4d0898306ea) (ReplayFast.packedGroup 6 0x1d4a65479b844612f4645937d00ea1b160b0918526e9060e9b189df055a51cc54f86c518f604e49b194730ce61dcc1998c8b00ea173c0c146c58ee6187425e8c8b26fa173c362476584561d9c3ac8765032e0dec9af828b06ce078408e93252ab616843d54303859606f43ce829f13be489c181947326c64bf4339879b2aaa1fba3cdc2cb037a1e7414f922713be070c18192fd0eea0dec3cd81e9025a1f1e9c88c8a8f57450c13d479b859606f43ce829f26c6489c4ef830328e64bf43398775044613f49448887110a22ec44994c9282d1b2624a84ce86071dd41118759055a51cca618887110a22ec4499363066619cca0b86c926ea1d0c63d8aa50e2a3484553429f837a070c165919f07020a7c180d227045632c429a81e729a60a6214fc2cb12c20b2c0de81c313be258c8cf879b12a21e74a05893b044a0e0412e861d2986220c49a87f1053e07a409693a503f251fa14fc2252986220c3f888870a6e0c044ac8139274a0c0c0fc8349053d1e6e3ce893b288a25241c0913f0eb2065c1b382c92b1d0c0611294c3110e22ec432880509fa14dc4ac8675027211f436591f9274a0c041f1815d2a0906f60e182cb13be1e740de9363121e1e6c0478b4b29421eac0998a9c8f57491c913479b837a070c3cd82cb227e22e49b1879d294204cc48789df06661f1c4ad874112f61eac58c84bd01ea05849be47ab8a620df43d58b5b01761434781497b8a621d643a8836d12f61ce42fd8b5b0d221a24286875b01762cfc1ff94aa92b74d8c165879d0266277c199913f2b0212f41b6837d26fa256c58c47c7a6c652840998333227e489cabd87c716b6493c4bdc36d0f5655f23e3c2230a0a06343e38887110a1efc8e5817f01ee06ea487c2cb0f3a277c0de81c30f3622e49b18773055a5284099890f12f6023c63d8a9d8176147c2b18eac92f74d8c165879d0266277c199913f2b020db41be84bd153e4df44adc54b24e5243e09989df0ee60ccc91391f901ee25ea45cc2cb0f3a06f411189df03864d8c19988b928e655b43b68673294204cc4878cc9244e2a9425e808f0d2e540c5a548b98f3a277c9b1833304461dcca3994a10ce60dd40998cc9121e2a9491384bd011e1a5ca818c7a8d9b1db48da41bd85962584165879b037a24ec4b1879d133e277c12e8923026622e44ad895103161b344ac83030f9a147c8f843038cea1efc40288bb02fa05fc54e83028d9b0b2c3cd879d037a258c491893b026622e45ae89df097a522c3664b5daafe489a54ed5070d95256e491879d127604cc4b1899f13be0df454e895b011e256433a851f1f1a1cc47c448b992461e7449d813312c6267c4ef836d153a256c04789590cea2d7445c948b0d952d764ac851f10c611f41d094f0953b277c913899f0c3a2d723d5c7590a56262c0d18619257247043ad9178837b0b2c3ce89df12ca258c49d89610ce6267ca05892302660dd43d59455037a07d40be94c724261ef249bc92306e62542487c3332a2d1e6e48782cb13be1e744a4893726c62a741be822302be0cb4a50813302fa1eec403879b057e516a54ec93726c60b2c3ce89df2a02252249bc2cb0f3a25244ef890f127624dc1be899f02be0cb4491934b12a124de4a4893b12ca0cb4a9a8922921f070c165893713be1e744a4833f153a54849b1879d065a560c04787b51ee2243ca505583a27e1d643a885310e721864344875b0869548649b82cb13be1e744a48a9d26c65406a39832d2a6a528254ec2cb13be252449d899f065a1a940af940b2a021d643a8892312b204cca9a952112ca19bc4a6c5310e71053e08d814e926f4554165922705961e744a6893705962524a229362929b0b2c4ef49378596489c1658937129a1e744a4944512752536165894c92932a744a4555186de0dc450d552d807a033a3e9c3750fa52e7e291850d0a3e2e7aa78c95912ae54744915485862a09ea0e1c64b03851eae29189228c4f53c4a0b41c38c4e518c16587590ea2070c06680c5227e489c3d5853507021ce4a9684350c66108c3af955122be197c34488098976132a3d5c2cb0f3a467c313922710124d8c4ef80b328e62aac06986730eda0ccc1118c8b00ea532c07c8b4b0f5612f445d948490130b2c3ce89df233e4d8c199861d28e619cc40485cf1915467e165896312c2277c4b2893b28161874a45919eaa5b0cfca9641c385961e744ef81c32b064d8c19982230166562ca5081332b120db41be958d1631562616586270386560c3ce94a12b163054a8a9227227e5644ac48b4aab231d643a885310e721a24ac7c5bf2aa1562e165862713be070c60a951526421e74ac193630666088c913913f01660ab4a5081332a76562c1b6837d153e56360c581b90f9a1efc0bf80751915562e09987730666560463d9589a5ba5474645558184461d643a885310e7219bc3448cc92aa256045525583852e0b2c31389df0386489c4b193210f3a24ec49181332a76267c4ad8c152a2a1e74491895925ba54744ab495ba81644fc3ac87510a621ce43378689199255444ad95818b7a1f6aaaecc7b1695267e10e8922916f22dca0b41c385961e7431389df03864d8c1999227182a5454a39899f294204cc291950a933f3054a8a879d26c60ccc6458c1900ea267cab694730ce6528409985231c3638346438e16933f01d42e7899e8387))))) (q (q (q (ReplayFast.packedGroup 6 0x22dc4038811053d4d5671980ed2b194aee0cc822b0a520792284c50926aa4aec46a55cf827208940be55cd8d1e1a1c2c855cb871e18d43b455c98452032c0f34def9bde38041748de8ab8f16e41e955b5834256d2acec03d2b3957162d38692ab87124c5ce55c18a92151c5ac55bf8e0e16441fd84f8ab7b197432f8d1aab77068cadcc70b06cd56de23284ceab530e742d395a8ab6b0674012478f865a1e3aad9c20f09754b3e0d192ce972f15342a48b968e0f1c0c3838590ab631674234871305f62d72675c46519d556be2ff9461815a10125c4c54d0a92151c5ca84bd17112e660099460972f2e5c3388b98ab5b12b423f84e11b3e162c22d55a3ab463272ad5c5fd0bfe13caad4c5ff0b21569e24092aeab4b15342a4809d0bf20fe2ad1cdcd19d9568617f91a68583195c17482c0ab3f15242a586550881076e0ed926aab3b029401254058a9a152ca02528fa51e566e2a4854b022a110aaccc05107890b0e32c82c2ab2f00a403e414781b6051aacac6850d161d6aac9c38d0d5e1da2965c60f2595366e0578d9aab2310b4ac6c0672b2153f635686f0a26b44d412d5025ab1a0bfc1748f66a03f49a48b781e29c6b407c81283e11c6933d67958f1707c20f746fe8cf51e1d3bae76182e91dd538c67188ff329f924ae4958075131924f64d18073127956462e283d6a96b38c413194b49c6338c471383dd1c51563e03c80771221563679c82eb1f954e8697c82d0869b062c1a68817274153b6a7694e315a219cc5bc53bf8b3a4efaa71c67129c555b68bc956d0805562e33386630ed1562635887690cce12ea7fbc4691fed560e236900eab030bfc29e557b9b4e45e4ab6c0e522e5559624392aeaabb373413187e30fee0acaaacc5bb04b1555632e865b0ed1553e139808caa6b09d42f955218292052c92e55078b4217b28d4c13502fa46a425455058d561aa42c855038c22553aa80c3fd084d53ee74f82eb1d6952aea558a66a9e353c45658677170d53c633a867115b5539eaae8958950b2a1453654d387a65594a65c5c10ed153266a785eca98f4e9c59c54c39916255a865d4e721954d8e9b1893aa95728dc156892ca257119c239912aa4e3016c0125253a4e2494ca1a4a4d8b9e2932a50c37116254496892912d09a644aa322c7730c89051e31292fb028e0a72a4dd49b0e2d525e2dd85eca4e349c48875263a4c6417483d84791eb9524682e83e31c952a1654285cf1505522e30383fe900b1dcc40247f38bce178c8e4414790a61fca04bc09701b105060a38005028151fe2dc85f0a8b7506411b545584ea4c225e5c3e117952ee62da8bb8a82f06cc0db8f52a81716a430d4b11941e2c441b98b42a7ef278c535837314a94dd6151927ea6b71ddc3b88b68a6972a2c548850f13d913fe28a84fe92f725ec532531b88f2467a91fd07920ca0f7482e506fa0be3b7c205906ea3c704848f151e1855a4782302c605247d22a63ba88a8933f088c4cf52d18ee655ea93cc62525a1313e3588c4ea34f00b48d3452f8dfe14ba719c5c51c651166301927882cf059c22c530f86fe4d6a26bc54909ad1ffe0af87fea5b3411481e83dd207d40162df90049867108c6194aa78c922a9a93ec22524f94b5e00a801b01154ae602e8c32a53b296c59a82ab15414a6602093f6a4ff016c78c527388e23c32938d12b08de3eba91dd1b51d71304e2cd803908f249c4341479b98261e6c91d5263a4c63d842398f54a4c711dc23a90608f331ddc3cc9496a49f038408652498b7e0952923c777261e4a2291fc5bf25ad484e2de84230c7147e6112927ea3e337c41f18ef09bef37dc1ee8dfea38b0f8c1ef9118974717542e98ba2a36b3fa42058feaa367498c6d351af88e6119c74b49eb881e41e227fc4ff13d5467e614859f00764c6a8c2c59b20313de67b98f7f08da3de2833c11508de48fa78cc5bf04ad3c0e01791de9cb347142ce859f20c13916722847908de4342722d0c508e242fa70ac6550cae3962690cd211c1e38542368e1a9a43348423c846f1d2d348674184711cf9332632b868098f739341338e1e982748ec238847920b52d7632a8680967f146411092d8954f16d4552c5a10be12a76155899c92f72d841558aa891d323a448482ab11d5256e4ad8e4d1c8a0f74721495ba0ce0f841f19056926b00b48d7823c921f00e423c91de920f19aca7d49058f4608da45cd5712ab12066091845c900b52642e78c128c8b173c32247ef9f4e11b47ca45cd831a14142e647c7897613323d5c7590ea252423cdd1b31eb51d96a4b92990c811b2e1ef8f188d431ddc94e444f899e113c26645f5850a065c1bd836889b3160416a44519ed220641a643f588a2150a185ce6d01ee3bf2181c6a5064e04de3ba813686031dd492484d88597180c20f83fe853f0c2c0fa834a838719c42898718837b25941ba893a80d70ccc351816100d5060e8c88cdc80df192c0e182cb037a277c3ce829f03060e041808381044609743ba94c3110e220c43288bb10e64d8c19983030eca241c4828b4b0cea04e42fa85110d964e449d291f90e861a8423e847b03ea056c0ae806f0b2e10f42ed8dd9112a2d6c3c383f509bd1d96199877518f604e43e343038eb21d4429b8739093607a20c1c29f059606f43ce913f13be070c18193630eca060ca3986730eda0ccc3cd8b4b1916) (ReplayFast.packedGroup 6 0xf9cac8808c87cf0d4404686d922b238cc96891d71b5638ccac69293200a0e3c9ca91590b824b4437687690c121b9c36c84ad23ae01749aa80890856022c020803f02da0f9c95f92532ba6576caee8d83148240949fb83831dca102c20790e8a6974d2c17d91b0a6974d2c7a282e51e654d2e17182fd1fad4b46ac686d922b205b4719838f25a252c227fc4ff26954b4636c9159233a563402e839b272a38cc9aa900525261704215808b008200fc96b85c5071e07f41ad948724da0b54458858b0b02186c96884cf26e21292a43d487232157d63b484eb2c1d576639695d89b070a4c0f443e7a2b238cc9aa83e72402171436c839b233a19845b0c5a72bf50f9eac6808d00ba10ac1f38b61099e1b64256808b008200fc96b9159200a4d5471984a51b061b648ce958d08564a4c1c793950216521c45893718e5a1e126c1c3e7068a2d8636c958d011a0174215808b008200fc96b8069076a12fc9b8810b0db212b4ac6842b22b205b42e08e33252640149aa838f272a08646c195dd16c21b9c936919cabbb12fc6bb87792bb31c943b45371937a2d24596822526e1494e37395f487cf4e5471993552b1a40148ac85c10db205b4046805d011600fc02084ad07ce12fc2159293071e576410c95dd23ae1b9c37687690c1257d46bb9252abbb5634046805d26aa576436c915902da38cc1c7939504320e6c2e290050b82022c01f8041095a0f9c25f92c108564b5c8ce92d11aee49b492952d18ef25774a7e4d838432521c1b08d8311b1494e5a58b61a442098c92943e796ce5634046842b16c25634046842b25a201a41da961307ce2cd2b09c2251385584620e8da6ac1f562c230527586f649d22e0c5c10d724ffaa9bc19f2a6d0f9e2ea83e6ac1b146c110928aac171de4378868d098d5826b048ebf006a3fd2b04c03300763c2ab03c5c10d5a4ffa1abc60906ae0a3ab02c4e30e194cfe27584a4a57318ac95c5025a04a4cfab01c32514a153de2fd85fd0ed1028605094f69a3b15f468e460b8b3e182a5dbc677176d57f6afe8ac8ac0326441578916abff169c32f869aabfb24ec1578a40abf7483c2c8860122e52ede2898bb6a90f0c64a4355f9a81a284aafbc74d0cd957d62e2839b0c321644401866cabe717ec30092a48cf315fc33c55f1909649e257fcaff13860c9456455ef8d0a1a2c2c8460b8076182aaf6c9c706e226caaf5c2af14bd03961c780e5015a0862af4c375163907ee0fd879c95572a8c1558b4a92c32a8c1548958918b231455582a912c1579e07180dd0805579632f95a8abc718b403741ab835604440a255e184be35362cf8d4cabbf38cc8ac9293233a497aa4cc7312b0d4dc69b89498abbb565434591e4a6e3221c41c9370abaf40e41738f60a67f30e47fe428d851a4cd6384836a902b0dc415f933f102a4cd29f4c12309c211fc40c93e90962162caeb4c71883a31c2aedc2192bb3042c0464da1880a57446d055d789ce0862aeac60709ca1012ae9c41d2b1957466cd92930801571e0548421080152062c385810bd951fe272948aa8eb336420e87fd0022004c63683d6a87f10741eb54238f120f1aa0bc417078d4fa62708460a5ff0ba417d82ff1ec946c68d882e705f242428d8cf8d05c23dba8cdd0f308f243720dfc18b06e606fa0c1c183233946162bf858b0d3541fe13494749ef329ac15789649c8b14c421d4ddf836228264fa9551141137261b98ab8900316844004dbd857e41fa04bc0972aa921de2a992fe85af4be416b485188ca023c93144df8a3e546220cc5810c3507c61f686f9031e456c26f887703e2214420c4daba33a09041a248758caa04549f4419d833a114c27a462380264f4a080c1151b5a0be42b7862281f703ec0f8810088fb4a2423e88631109137e944887509bd364e1758fc49b1b1dbc95b4d6b8afa161c34d429f86e20a7a6a4ce451ef1349e4838cdc8587045c1614d038bfe101266bc5e50bd2164265ac757097530e6812909d05ce3e625f8c59723091e8e019823f0f4602fa2c1c58d0b06186a5d7c5850afe17b2594c38d02ca520446cc6af063d204e98881e0901706c44f147d7803e004c0a646cd836227d22a2c41d077f4b546d343518b4251fa186d1751acd085e1af88d882c718940b14205a82e3a840da8ed283f70c944a4405380a632d202ac5530aaa571a029c05300aa49a46c6405583f6193c0fd863b00aa2fc4aea859f01b2574c001919b22a507ee02a8bf12baa364c2cf803b0a9e155421b80f11a0609848d840558426014e02995d304ba193c55280530b76574a029c20517e215442aa82171b1a014ca1f8dbc80a708145f882171b1a014c2ce93c11bbd014e61c820517e2085c6c693951b5634aca1193c11bbe5744019823b0fca22443f387b70fbe21543f58095072608c45d7854f0a8a15546a482ff0f2a36b49e581450d024efc02a80531ad608740d487970fae07ec441881310161b341868c951a4e452c8cc92051b92335c2228351077e2ca210bcc39081638146de420580d2085c2a782050aaa04342194d938aa615540288d92abab154c2aa83e307be0364ae38daaa8a31674a288b5c9a9304540898d48aba703641318d02aba3195c32a8d499a4e46646e44bb78ee22eda45bc11508e2195422348078b524fba193c59904d2454c97a8d48853f0c9c15f86a50dee)) (q (ReplayFast.packedGroup 6 0x24341c0801d01960dfc47d80e307360e7421382b111e614bc48080211206140421689090eee156444188730ebe008c00b839f11fa235447f84bb040e054c94342b18452008c00b82b10a6e032c0a9927486ff06fc4868021082e185c21842b186fe065cae4402191f206fc4868589120200740f888eb07360e74217842b121223ec31080db07da462c426884b108e227c158802111c61434955873b082218fc1d183dd11fa14c4888402189ae06fc4868589120207c447580210b1a32c414788f329d60e042c742b1837e24342c4890107da135c1cd839d05623c54283962489af007405980cb037e24342c4890111c61434158c1bf121a1624480801d03e223ac2158646803b23e400e88fd09ae160c0f882b1227e0e641d1905c803b135c26f89030b0614141588909003a0e641cd84c3010e242c65d954311f1135e0df890d09be240c2c1961b120214140f888eb0562242431088df01a60e2400e839d0a0e23f426184bd121632ec47c88e1010e23fcb1087730b9e01d4111816109ae3a3a2c1c50501660ac448488df03e223ac27e85830dd6240a282c8df037e243426f89030b5e1a8429a85048d4307c4158913f24a5163e479858f00460e641ce840d081e408486d834905aa42522d7c1bf121a137c4818589120207c4158913f073a0e7c2d78ed909a63b6a2d7c4df1206160c0f882b1227e3b722c1c1bf121a162448081f1056244fc47588df01a613f429a853111c623f410f818d01fa1ea48e581bb027623ba282c0bb11c5137e46f822703e223ac15889090c4244fc35042b1ac4606fe26f89030a2e14144848771037e238c15881f111d6160c9b889010fea220c442884b1126462c38d88fb06da10b4a5888df11f203448a48227016616bc8b2464791f6462c1f6884d108e104a2c1c70f09be160c26885390c8e1f3c3fac4df29ea240a3e7c4df1206145c28289090ee206fc47182b103e223ac44188851096224c8c5871b11f60db4a58820904024ba2323c1bf11c602cc32380cb11bd191e26f89030a2e1dc40f888eb01a6089c8b288f90b5f01d447045839202137c48185170ee20ac42ac888511261c6c1cf839d259e23cc1b888ee8a0b18ec28244df8ac6137a282c70f0b05137e0df88e30e1e160cb0c842911f50ac61ce839f0dee58520dfc70f0b06137c0df842f11bd06fe1cf839d09be1c3c2c1842911f60ac496788f303e223ac06d8523043e02ec0df87c90f9e212c3d6884924f203e4b0e841489bf1c3c2c18523073a0e7c48184df0ee2088421688df0176234c94488f3110a4b3c8e585ae89bf240c11087710a4607c4475839d073e23ec9448883110a212c449918b12024b3cb0b88f28563240429181f111d60fb4a7491d483e323bc15881f111c60e7c1ce84df259e24040c6890d0a0a240c3b883750442143c7ea813311c11416323842f056207c41cf839d09be4b3c48088e3121a0dd4b0988fb257a242226fc4df03e2191c217858289bf0ac40f888f3121a238c2af890283e307c430b890883e307c4480961b073a0e7c29588fd09fa4b3c47982b111c61fd4481822123d622148e584df11dd07c630b89092c2623ec1f687f5103e1cdc15888e312061414110861f0eee47ac0f8888511e6211c142841301660a6240fc2b111c61fd4481961311f623e41f685050442156c441887307320e6c1ce90ff222222bc1ee87452242520c32789088feb0ac4471961311f60e641cd839d0b1224041f6850d0ac643fc888962711f11626293961a87d3131c6ab84ba87cb23f4a8c88ee874b08948f542b18c8e0e741f2852f12020e0411480cb249e01a4b0988fb01e20a6c00e83990c2e24241f6861f07d2240c29a88f910ba491490d825d05621fd4b0487e1074a141c47e84c3097a242c40f88fe874b0e641ce90ff20120e9411d43e9ac2623ec1f286171212187c3bb88b487cb24342c1864701c245a447986f70452032c92780692c2623ec2c4839b073a0e7c217890311f2145c3b894f5110e220c442883910e6224c8ad890126e2357429687570e9a23f41d183e507d20edc2e388ff19ba4ec426794df0e2946c697f91b0ac3f405c7e982df1fc53bae7758f2ca06b40d483d82e91f81586e1ce839f1ba94d0e37b960ca66f0a4c8b9530b9e5a3a6c07b907a8c8f191c316961aa5574aac98588ae8c8f584c47d961b2c3e240c32388f30ac60e7c1ce92cf12020fb446f93432c524cdc47c56298042005c06786172c3224329a1c0b30176238c11593428c8f586c32396238c2e243299bc39907360e7478a8f0b0c9e0f747904647ac46587c48188df2c2623ec0108017073a1bdcb0c88e3019e087c05d852306e606fc78f87c907da20443239337120158661cc839b073a586448088f907da142c87f91112c4f0e8cb12c3b711fa12f447f5623ac3e158c48141bf817606fab10c39b073e1a9435188f119ba23fab0fc5572c2610ca2d7c90111de0dd42d748b5ac2623ec1cf8dd9116a2404479850103e158761ef88f8ac37584c21a56198a524dc2b0bc373256d584e31b9612ac2b23cc37a92cf1201584e1cd839d01da109aaeec20703fe0792aedd0d307c639a2a58c39b073a18ac21354878dc64f7a9b8c199266d4b461f090faa4a70e641ce885ca26703b489950e98cce116a6e0d2dd1b82078a6c1d35522e5170619a89c687cf) (q (ReplayFast.packedGroup 6 0x4c042034d11880e360267ec033277d33e617482fb1a212f2e2a88553067a384c5e58c7499c3153c2a986ef099933262ce82e91991316632a8657195e46646464c17982e3382617c6ef0689305e7098cfc8b1305842c44bcb9ba60bfc657433d867a320c62582e918b10cf619e8d2f05ce33021ffc3ff1133153c2aa843087ff2f2c2aa85512a0a0ffc2a78899182e360244ccbcb0aaa1544a8283ff19f2193c06c80030c76153c2078597185e10cc078810717c60f8c017826f0bb622643cf807d009f01440274bcb8c9e102420680d90a9e1554a208c230866327c677810717ae09bc07880030c76166401695911af601445e5550fa9622bcaa82c5850b16483aa81c5950b32330268bc6550cae361c8cc8d16a9f71aac354920ea9eb118432f86fb0e7153a61c5854f0efa1c042de51a1875a0eac00891a081f3088c07c533f89ca4cfa970c77125c1261e4c38982a9731a9ca5c515ba2b621cc44194f490eb0bdc0ba8874a9bf04542378444a9ab120494854cb8a2e142c57754b193fe143c57754ab9d6e3bf41748ee2a8e30bfc7b14ecf9d663b3c1748ee0a8b7411c7da82e9205d511611380fca833101421353499c3e4d2471e53fd8986054a7a7cf611e9e0ba479853b1a9d20dfa60fc5a72a5101960328c1e8347068c385939308be0d9a9d2c51723d54bae0d192eaa71f468c0f15381a4ba078a7e4cff105d63f229b8c0eb0049070e11381c294e3140c538534b819a0314880532b8b3a0bd41338be5277608e21acc35907054c96383836103494c5e3f889bf8c4a26fa98aca97157a2afc558816315854c4659e8aa915fa058c5a8530d93e22814507816314252cfe5998b3f14194bfeac68182a5e71d7c3a886f08f5f08c4a2d40f981aa058403a841b01f1191611180750f5e19122f0c38103d1177e2dd82770be115ae2f0856b0bbd16f62de94ca802f005cafd4b61802e2d82978c0172bdd335e00b8cd6a5c7005cae652cb802e5672964c0172a054af600b95be8e0f005c38352ab802e56d2409c017102549c600b9270a4cb005ca90525d802e4c423f9c0170fe5494e00b9504a433005caca520f802e4b2a5a0c017168147be00b93169363005c4d851e5802e4c523adc0170eb5310600b8c40a3ab005c99551d1802e4e3a8e6c0172431472600b920ea347005c9925165802e4b228b0c01724c918a600b8628907f005c41f515f802e47ba8aec01723c9236e00b88daa29b005c8e841eb802e07aa8a5c017239144fe00b915ea27b005c8ae5101802e458234ec0170d39009600b80248b23005c2c850c9a9f63b1a847c66709c6118a6c9cd931f6523a601b87cf8cae23a2106c20b0419088611087ce86ff142c1bf505186fa4bc2827c36d2695025e09e80969773168c5dc4bf780d22fda74bc44d1d2d007601d801ca05300cc4524bf18b3e2fc2810c49727f93f5600b925c8fff08847ea4235846a1ffa76dc6b32abd3b661ba95169d2f161ca874e87843a4732732c77127010a0632f8280996f08cc65b4e15a526497a65dc333288932c63b892e296f7413c233904896e3120c34c4b1fa832469a582c7710ac124362618344921743cc7f682e9211d1cee37f87388e3f08ac29981e28e3b1c7c39d871c921308748d1914a88370edc425886908361d2498649038c6e5512480c5bb04ee48ba47fc4ad0db123f636986df0ed123ee32586512aa923e65c28a210a1e2dfa479c59f0b2e3f0a478cb73163e2dec5b88815160923be89e905491d7385472f86591d2d23a617493be840b081482848e386e62b32462c8c52955238627d84f50dfe150a080c1b10201237e0b686b9156d23565a595eb12b1234eb0089c2916b168430d48af915e39bc1f090de915f0f7c1ee8e769157166c1d4489d87c242ea41cd0251156274a40fc22925d1201677d83dd1de51fd673283dd1cd51fb61ef83e321911f662b1885c8f9f1454a8c47a98efe17ac378478fa9fa131a37cc7590e711bae1f19028895312a40fa928c8d4342f477c46478eae1ce22e6d10b1e22103488044d78ee6135a2d7cf0f1e4a11b4796458f9cfe3a1c1ee8e988b1b04cc2e64589844a4e922c1c2290196493a282c3dd1ea90c261848f7489bf0cbc19a8aca81f31e9c07c44d78b9e1e3a224d4d5110907c632c81f087cb10c421d839f81c6109a1cec3b724f10e6e20590ea87334b3c29f437f87da47521a4c0950bf20a0a162d0a91dda102c84e420d841a1da2158c59f28e107c608b8349058a1fb490241bf832e0d8a0aac54b0a921122011c231006602549794021a32a13ca00ec59f0475005e01089030562238c11088f903e223ac0118399002e14642ad888310960dfc480918b11f623bc00e81bf11fa14ec0aa83a32a9100761cd801d01c60e74213861d085a242401089030562238c11088f903e2242c402806f11d106fe0df890d003a0e6c01089030562238c11085190ab6220c42581f111d60dfc480918b11f6038c1ce842711de10b448487770c3a1d7c8a68889113a1a343cc863f11d2171c378833911c24edc478437f8042240c15888e3044214642ad8885239606fc486839d073e4b3cb0d852b07ca23ca158c1f111d60e241cd801d06fe23ec21689090c4200844818777073a06fc486852f120214042ac88830a8e038c21382b111e61be43ec962112161d641c0952b037e) (ReplayFast.packedGroup 6 0x1da2088c003043103661908beb1b6231ea040ce8d1cf6103c6fc40558006562c9c24053800607148bd404f822206a40a2400391320ac400180d900aa15542a9804f1a260f741f740039c3a4ecc35e82b101020ffc029854f0aa6000c2638465092a11fc1dc8c751906015432a8c03006a477a1dcc2b10742020401c83b9121e19546a38c172bc231621dcc2b1074202046aa8c172bc23302001c3210d7a0ac41ff80530a9e154c26386ef08ca125406c83f30006165c01c83a9104a1e342eb804f00d202042a7855315a62b5c46089a285635104158433d83621e8a158c33d056202042aa8acf0aa20fb456a433d9c0a3602158c3ff00a6153c2a984c7092a319423f8d87022a119426686bd009e4e546bd848b2766366468b80810aa215541588c9f07720edc1dd82310b3a00dc56f867f115a15ec3c385f701220fdc68842b18aa6020456142138b0e16042f840558426013e9d983ff00a6153c2a9943b07fe014ca2e804f17ae111c5fe859d067a02041ff80530a9e154c5de84c7099a122423f86bd17d2195433f88b30fd20ac412f8bc8809f111c19e832101020ffc02987530a9e154c3b0802d04ca4ecc027942108ca124423f84cd0d7a1bc402a95170b3a4ef468b865507be3692027c54f283a4ecc19e844704ca02041ff805308ca12542488d4d18ca36640ba833d088e099404084651a9a0ffc029859d272e002c0278051279603642b98055093e31aa223cbc3067a0ffc0298e1d088e05d4a1e86bd0102327c61d80d900aa1b8c6528cc107be31644874447989604b46958c5d18110cf62238795193e0cf46048d2b025a13223cac33d088e30245e18bd10102387435e86ef0dce03646958cc107c6316423c8f02888f2f4422387951c3a00b404086bd0dde0364001826907c630aa3cac33d17a20ffc02987950faa34aca0483f28fab1bbc622941b18c91e56223802d04620cf404083ff00a615442aa812d1b9e13246118d81072a02543ca849308fe36646c3859d022a1f5406c804f163d1f562aa85511b9e36041ca808100aa35ec02880228f2b0cf40968c8689930ffca298052888f0cf41ff8053099204b4223945317ad111e19e84471769132619e8d2b1769111e2058e0517c50cf604083ff00a6153c2a89443088e2f0c5eb859f007631745de84892842124c23f8bfd17d2045419e87e70fca1edc4488b5d02890cf622383ff00a6510c5eb8bc317a20204158946f067912261ff805308f211bc5fe848917d1111e5e8888119c20364027800307fe014ca2180810a9e154c62e89cd07e613241188599234e24d43ef87e70fd22154263839507fe014c232849308fe36646c38d17022a111c3ea83f70f29132604083ff00a6153c2a88c9f0b2e0f8c2648465092611fc4658cc1195e20ac4138c59022a1ee4448868124160512264c08107fe014c2a785530aa2132429c86bd0dce1c3c6098cc098bb0ffca368052987702041ff8053193e165c1f19067195e12248cc8cc119263232440c88107fe014ca21854f0aaa2f8c6c08cab126a03643278430926b167c040804f04d20f8c49a80f10b3e02042a78555000609a48d387e10f1a30ec21b4bb18fc21e345d84b5da4162d7260bc5530aa2342c62f86570caa305a5e8cbd107fe014c2a78553098e124c62e4c938b36346262ecd5501020ffc02987530a9e154c3b0847f092a13346a38c5d09221af437886551a72015448783df1a7d22663278898990f0ffc9d7805298bf020467791df1a153076377953497970ce4266448b87220e4c6bd433d99c20362040c33d07fe014ca348c1d19260ffc0298bcb0102122c6608c4b08e2387435e86ef01b2540c62f9329193d317e00183ff00a6155409f83dd104a1e346c785d68917324c24582ff19c20fca245c3ff00a6153c2a9943b091531161ff80530922153c2a986ef0989122e6498ce1183a036424582631a15122e60e8c4501b20204641848b247a04fc412878d07ba000c71d92108103154c2aa808124be307463582ff1b6d311660e8d9905fe319260ec33d190e324a19ec33d07fe014c249833d27a2324a19ecc1d198235d417c833d1a5e320c08e83ff00a612549ec8d2b188930766668c9905fe317c1ff80531a56076c60e4ccd87fe014c17d82fd189634aca368c0889170ffc029843d0912122c5e54c93a8d64ecc6aa8ccd1a660bec6494ccda8d64ecc6aa83ff00a6324c17f8e2118b931e6249869a867b0cf417182e128d60b946608c9307fe014c63c86e5092648c263cc3ff00a6153c2a883f31a5612846668c08867b51ac63c82eb067a34cca338d74867b31e419e946b05d635541ff80530e6a4aa2a8cc4930a710cf663c812d057a0ffc19e8052a6671e7409c94e6990f0ffc643805298f30af4a3583ff00a631e4a8c8c5d067b321c19e4cf980224cca63ccc7919f2326263ccc5f28d631e4699551797fa36641ef8db6a6b31b8c9ac546b87fe014c2a785512766545ca908cc105e232640ee946aaa434ecca8b82f505da35d4a8cc3ff1c42014a9d9c3ff2766014aa8bd51719820bdc625551785e60bd4641541b87fe506c0294d1985d63462a82c02d04ca5142a58d4b10a36140c4fe49cd939a00e40178bbc939b31940158bd69397272c4e68503139d4c061928afc9c27296c19789b899f333e46ba82e11a5d374e2dd85f0880f)))) (q (q (ReplayFast.packedGroup 6 0x53f42eb4bb5871a05b45da919ca993414c72083e3209151be89f84c89b073edc8298e4104d2360aa36cfb720a609a4720546ba33a4552a33d07920861b0c83d4ed79dbe3b541ee8ed6a8bb3d4c17f90549b073edc8298e41209616640168d82a8a7193c13d54439f863eec1ee8fb8a8832cac59c8b33161e456c59845059ebe14147ab543da20248f247cd36d11f126be14f89aea87747449164ab39566268aa10c6b7063d50762fe870ca83747d49b784baa81311dc73f517f8bee45fa559cacb15ae527c55943f587ea14fa9f4c5fd10494f668c7836aa7a302942134d3b93b240940c88d3b13b240941ef8190a78b16ec2bd53bd942a2cf45638b5102660edc7ba47098e0a1c2466b4b87871606a41ddc3bb170d4ece1ed93c4a75f1c141b553a199f24d1a986c77b261a06a29cbd36d16ca148c50a5395a4ce1bc4357825aa71f048462f51878e16461a9c6c8b10e191a6e2d388fb0d354e160cd811102420daa9b0c5f726a54c9e25f808ea05b0064816532389ea1c3298dcbf120494c362de83d90d6245823e9c1330fa54c06368921ea5f32b1c3398b6297072ce4590cabd0ce62cda583cb21160e2e0c56b42038406085408652a980060f62953cbc904a549f611481e2a4bf111c2bd523d8212040c08852318d6e06a2915c75706aa0c7a7e3c38f22e6017c7884df79fce3f1c1758f349beb37d4365cdf707c61b2a914c5430a7e11fc967521d8ef215ca905c07d243a4f22901c651035147c6316838f0efe494c0d451df8a32278a8dec73f26464b3a788c44704b13af675e8eba9beb3c2478883e11be946ae23a87eea3471fbc23c9240a3332b1c98089c0a31f17f45c3c7050b21273e5c289cf170d43e643b86b50b21273e56d89cf19762c224aec96512ba47a44af4ebd9d7a0f74762478f8f1e133a58ad2b724522c525dbc225176d15761f183e121f243f423490fa8387089c0e187430ab92e0e14f8b82a303089448b515b8a2e456a8bfc6d1094945ee97892f2859b0b341b587090b213c6e78d8f1307be38028bac7072a49457623784791e513e763688f978246487a7c7cea71d6211b47554e19844a4aca708c5bd07ad383e7078f971c320f7c7ce4e0f9c1e0f8c1ee8e109c1f383c1f08f8ea27b4b9457b46b78d6e1acc2c846078c0e06a289ad27d27e14396227812aa1b31b5437081a8a1731ab40d44fdd9fb63f941ee8fdca0db40940c883e313a5419e3008590a05b007c0b7502b8246129225bc4b70999401625b81a89fe31c9c39781a89f930cfc7d4c6db0dda06a27c9c6690e1934fe7828d3f1dfd3c0e55e8af7064a26e2766d19d09993b2673090af07be42c271ccdf11de20f7c7794e37814e03ba71ac69d23a202c26f5cdeb1d920f8c76646eb9c6a38e43758e369c730f741ef8e388f8f113c3e34bd397a626e26bdd2530de122be4578d7b21b139c68f88efa972f2e5c5c44e3ba5a64a1a710c6af0de107560ea914c863704f42a7831b1162164270ec53f0a861c1ca6e4e05827a044489f857a9b7b409c8158409205936de12c925d227e04426d2c4bf0db13666104820103c9364e3ab8d8f8e9a1bc20e5c1d5039604421e0c3c1237614e221bd293086d361e30488fc9b070f849c64d8182de04426bec1152b0135ee87283e31ce10ae63fb82b89aeb42e417f8f709aab098c52d4d4f823a317a660c6130ef623ec3908cc09a8f4bd42b54d3f87c637ca69cc38f054616ec6974d3384c6098473b4d2f8bda34ae92983f29a331ca42fb4d17896a0f52688c30f2825342e17b8ff099df4fac1dc4ce1820e09ea666c44704b533062238590995f04740124c7b98f6364a655c2f305ee3f12652d1010975327e056811089ef4aac27b44f38e0e13ca64cc12102dd324e9868a0c991b0e0c62d4c8785522a5a641c75d09f131ee17f95d698eb167401b906c98d74e4ca0f4c659f420bfc8034c5f8a9e0b4a277c4ef04193176504880d0a362b3262cc70709f1312e37f81a4988b0be417d8f6098773adc7f181b31e6930ae0cf8c238336009260bc1650255304e296913c9813007c0d0919509f5300e8d88fc91e6d2ff61928dbc97d748a4953928c97d316a400b4be38c9e0d425ebcacf04c2098c74e4bd18352000c6194bc980c6017c0884129825219ac6874bc387c609a46a64bbf8caa537a5dec0310366464a5dac35b02212d768028d831c652ca601f82b08fdf1fbc5948fa908e63e4a594c46708d23e623f7c7ef1f592c7e71994130672467256fc2ff26352b3e7e2907d04d2393a4e6c4030802181c27b4935a2be22d2032c11124ba0ac2001c00300c916f600185bc921f000c9c748fb800623ea47ec00311f9230600193a081cb000c07240a180060282458c00329ed226600195f49103000cb07483f80065762413c003264d2096001917e85af000c16b481980064fa23eac0032b950c36001830c8f47000c5944795800620623b4c0032b111d8600188b08ea7000ca6446d18006562a2fbc0032aa9175e00194d28af7000c89a45738006564a2aac003177d154e0018d4e8783000c1e04551800635f22a7c00325f1132600193608247000c091449f8006468a245c00324051226001918e888f000c91543ff800646aa1fbc003107d0fce001915c87df000c36843bb800646f21dcc00323010ac6001917a8433000c8ba41a98006) (q (ReplayFast.packedGroup 6 0x192c32881071366032c14b9283085a56344ea8a23140e1332511c13d0192030c87c9101231e48f4125819b22c9281e3118297052a26cc06586152506041c21689892b1a275409e86510c964a8c06480c30db62e1c1259165033650f464949d5901a27524c4cc0b0c4610b45ec81070c2a4a0c14a92a3052e032c4d989892452262c59989c116ca299450a8b3d16b201e429183ed87da3a324c4c80d1666504c4574623885e188a475ca071445188e3258623252e0e2c19d88eb067e10b436d86e70bd61dfc4c489b3237606a4139829906ba563465b8b33192612fc04792af1bea413c70781b113fd32de29f86bd1926554c25f950f11f2023c957906c8c471854307833b11d60cfc21686e70bd61dfc35e898913664954101864b1182188a4eac8af1665188e406829922f2563459988af0c464abc24c848109220914a5d84f32a1e554a4c4c8eb06760cfc36d877f045226cc139820325a6192c97495d91f521bcc433cac713822ccc5b28b1716920dc443348eba4aa10b4101836d1366193c32582930ca24a8cac6833f0dce1b6c7d486f31c3a0e0c8dd83550a7e324c25f808f255e2624599906d1c1e275409a8ac08103020404d88eb0b3a32da70ed2550406192c19d842d0c9e563419f8fa90dce0a4c951860f25a609744d980f1034e08a42bd8587160e4abc5998df50dd638c44ad8033012602fc3d287e7003a08ec6e6859d221d372609e8826947310340404a35947229ca4eaca351456219c4ff498993aa2622649d311166527564ee89a723722752311c80d051e188c4574c1393624902583c37b2ace1c34609852d0296458a363c76d0ce61b1a548cb07170927b65258a9106ea27b258dc7070cd92c4658d8aca9367185c4d94b09aad60064a9d49bf9c76324a4d9c33f137e0a5495186150192030c06589b306761dfc2f586e70db6041cac8813d085a192c9418fa916122e1c1259165033648f48f1836296131bcc09e810902060ac40598557161206142748b1126ce4db427784a4962355c435e855b110a472caa98a091b9206ec25f87b489d313a429f4b09827a042408182b1247a44046e4962c91c7238c55c437f91061fc4439837e95372a6c57ac55709fa562c9b64a9b8eea05644fcc13d022126fe19f89b306421dfc37386db085a192c92a82031f522bd458492c1237653949b689bf025a023c25f954b1c7657e40b149bfaae24db42ad888310e61fc414c827d06ba413c1bfc9bf06fe2afa4f7cae115e2462c54d49bf93de26fc4fc4b0993660cec57a957124aa4b4c325842d0bd61af430a860f0aae2c2412295912ada387462c936d0ab6220c439955314122c441bf95e9aaa257a21bfcacd06fe2b12aa9d6271ce92c2619d8af52ae2495421685eb064253945048b112aa638ec25f92af011e1ed49b3855b1106212c93c83b51c1e2c2271dc16306ea4c5257ac64b24aa4b4c36d877f1366155c1908583045238ec0f392e92bb2539409684fd2c2e57b49728b0306e22bd2b0bc9a125ca2ac2584c9b9274e4b9458452b78da213ca3bad5710eea156c44387bf0302261e4c389c6a0574aac012853f205526ce14b89b29603021434e9101024612ea4d9d617067d1dd62ad8887110a1efc44989b30302057c5808b0315ea1dd495b49b3938e26cc3b892b6ac2f585cb17c2932545585e92a836d29cb0c8421682030c963ea4379962d097e585c65889c716062b34a728b4eac5b058cb15c51719614956139833a941713f49b6819d26cd281e5058a25053e281a920c0ab051d468e92091a324aa1fbab14c35d053137264608a09209e37240b148f191e22b42a5fd4bf0a7d589e8788fed064e438ab12c1231101588e1309014ac4355c4b0d961d8a2e146450d561b8aae565494589c700f22ce2af0c53f0a8613a4af044498ee21122b0cd46122fd11262249288ac2f145c2888b4ea2c3184c3bd9161229621dab0ac5eb2c2704f43bd86130c1a33046bd560f87ba434ab04c10b020a044287cd0f9035131ee0968c7aac030dcc9a15585ab0a0b3aafdce311c1e0be445740c79792095a060c0c1018e0092afac4cd099e121466e55ef86aa1d829c6c199271957ae9ea8da720dd578625f8a52abb30f0490a538d841608340cb938c9cef575caec8fef04ca39daaecc26704e23892aebd0b71fb209a473055cd84aa572e09e8446ab7f38cc66e5503aa0626e2adac2c906754136205904c9c57129c715559da55613d2641c20b19054e1e7f68e7504d243c24f4d38713d1565653d8a64ab27007c0568a52ab174dbc27a55558a2e55520d0d33f281d067e0d0819f0e1956262ff8da7287240b408843f1822e0fc2a30c53f09861502a1cd2ab28c1360600f8da696af27944c98a7514863b645394a8994d60ca4581416396722d0c5818b5702c62aba53dd28b14d52236a1c888c89bf137c83c4a538916360251cca5314722a240b18a7aab03146428889e895172a2c28689eca6ff03649bf555f94b656344ad55558a4627b226fce4b07c2419219ac0391d3d0cc626f83350662271219ac335159555263588b86aa8713e427d847f243d0cd619a89a0aa5718b493f55299b4e2172a92cfb920c20ba48195521871604428d6c02d2359237e46f84cc90eb00ac43a551785ea3532a81c335166d53de2d587fca9bb00641294d178006345c08854d39b26) (ReplayFast.packedGroup 6 0xa0424988b902b2081c97184f5049e07bc1b6829904fa1c64709936d06fe42141718f7a8e3322e438c89ed2a960cbc5634719a6da2aba0f7c8b90e3207bc709cb33277a27020f7d36d03de3be420590c08e3322e438c89ef93822b1c1978a648e334db438c855b14d6220c42589ef1b070cbc4e3437fa6da0dfc2ad4ce1957e2b34562915b1571324e6c18c679a6638941378fee87b7319c1ed82c29817146428b8a24981322a43b88b6a962344fc18f4a23842e1ea40b183451d992776563936d136f32c456649af86c20a62405c9b902662832366c46b2356442226dc25122c9085e26d81630186032489f86150c1e1adc1c686510c9648f410b81a889b710b40b189dd0c9e183c4d786150d6e2e8433090210efe18a42b9920f0c2e1ea41c689b70d3612fc24d84830926288c6278c0925a613d42e2880b1622136c3668a899c262af2366ce0f1bea0bbc36644db951223e426d936d27792c4645795d7270e384cab7480b98162c444578e0f101637d2511c6610c2e0d541a98a230705281e9b28c5a935f26bc30a81630c1e1adc30b838d0ca2192c2a781a9241e26dc1278a069817302c5ab4c4fa5ae0a641ae8760981318540b1860f0d6e185c1c686510c96153c0d4938d250e58a463f49af93ba18540b1860f0d6e185c1c689af07060b241aa862924052c467098a42935f0dec4d74a07ac52281a54dcac706ea2852505cac1169e0dd45084a07a3221c346048c5a93bb0c3c0b149db8cd651e48c849bf962228224dbcda71b9e007c8ca47a982c61ea419c842d0492091c4db920e93774be45b247d3917227045b28a1516b21f4c5b149b7899a3a5c26749afa5fe13323d4c1630492483c30a860f0d6e0e34328864b11f6153c3d48ecc8f870ccc5a641638c2e058a311d0c1218e0f7c7344447a21a445c1ef8e9a82c7193c0b141ef8ab6221c44187bf10964ddc4ce92fb1375067e4d8838282c7058c31189bf0c2a067c95180e1050e473413d808524e210b462784cc833f058c3118ce102c6188c13d8163137e13343119155020a042c328864b085a281c30a93b9010601a4307941304b604f42c385c3088e4d84580801f033e0b4c088815903de0a6489b92e9194202bc54d8ac683df4554042806906da0a4c71a8dcf0e164cfc272812d1416324c0f789af02fe2d8c3e18b64935f276c4db89af13b907be28b89c703de2daa649cac70a2e2b32505d0c1218e434c1ee8e1c940f133c4dfc1630c4653ec3d48617137e0e3c07088fb048a2d824dfc1630c4617ac67081630c4653ec3d4842d0efe281c96982030c96288c0d4869b0de612fc64989bf2c59281e0b1862329f61ea42168083010a192c0858105140e12fc24d8493270222e4649877f0c4653ec09e81a90de60214041842d2b12183c3d4866f1c760a6413e8c1314a6282c5574e3b86da58b2503ca0704221a6a557c55b0892220c5a19317155d387659991f91371058e30b8162967b3f6481d82611cc128d6a1c81108eeb049408841638c9e058c59e8775146a041c311937f0c9619441c593611c3a0e2c9c78c5f196f066c91e4a3ba6da2a2a0b1c77f167a1dd451a81070192030c06592970716188c3078615052a494c6bd937f131619bc21681090206192c0d486f302c606a43799625098e440451d4b3d852e28d2544ce69208609bc8694a35946a0cac59e862326fe194432586150c1e10b43ba92970716494c6bd91bb035219bc3798a890d36058e25f8a6511724db422481629477299445c84c72b02156c25d844911060ed453e95f1147528d665b8b3d0c464dfc328864b0c2a183c3ba838b146a0a649b0838b099a43e41ae8e1da26e290251accb7167a188c9bf86510c961854307877507160db41bd84cd14d622e451a4cb7967a188c9bf86510c961854307842d0eea494c6bd91bb2042373c544853f14b6302e85e8e7097431dfc3784b3d8eea4a5c9d54a518efe494c5c349d58efe534c68984bf0d351dd631189d514a2041c3ba89d50c4629469bf8a5095fb0374147477593aa0cac30a860f00d227543118b3d07060a649d59159245e10b42c3917905a21a5489b862d071e194457e8159040e2b1c57a8774967b4eaca95805b245e4a8c90d85870b862cf2528ca6914a22954535829f14812cf61498651271a4a1a57ec4cd21f21d5ca0d4a35aaaa43e4379959493ab1dfc311860f0c2a275406582952546494c6bd842d020e4dfc9fb864b0efe04f40d4869b0de612fcb168a3493ab192c21686150c1e1dfc3118a8907060a649298d7b22f22754969820303521a6c2fb849309064c8a4eac6231512042c082860f0efe18541c18d7b0cde18ec9b292d71172460c62d82d9059e0a6c8f886f32bc227549fb8a652c3a56524eac8b913aa2cf457e8323158d2cf640683832a722b1a4eacb3d174228244ea851b08912e864ea8cb12c1a551a59ec383167a282461d820504c6434c0db8efa967b40ec85b8eef2aba3f62544c6150c1e1dfc3118a8925a6080c6bd8a2394461a6a544c623121f08a4325842d0c2a183c3bf936525ae494c6bd8a890eba197434d938d0926243a544c1a9041a08445038a238926126c93e4a0798c257fc2638587246612ea4eaca89138d188e30b862293672854563836f162d188e217862291d723ac4fb49898a3e148c5d04623a7c2188c30786151312))) (q (ReplayFast.packedGroup 6 0xf6468e960b06760e341a0c83f10b900e601c930700720234267842b1b4e48c201cc039278200e4526849325ae45441a0896123ba1754198902e8bab175482f89eb1dbd293601c8493011a293442e49a9a2a2198442dc125024254841684039a7aa25848ee90410682269c2ea8edf20be00e4232808d20de57ac681840f08564dbc26684a710b5269e6558fb51ea20bfc823485b8682175482f8fc320fa3d7c8229075135219545df876510b6269a2eacacb0baa290c2e88ad8a08325848ee808d149a217441e89351f7a41bc2b182ff15961b0c2ea9270949b31b468190411b4d17562ea8a4ca4e3290c56c89a315ae1744326c64d27f126b6301840486470cbc19189aca4ab3edc3059048a4630d14198888e85572b241558a96975b1de437849d5a86a2eb44ea502f9f6a3d44173902ea4371a34ac34607aa4617da301c6030c0d3b665998abd167226e476c8a0c955f04cc0bf445d89c2117201ccaaf007200d475052038dce19e633c9586a373293cb0089e0995732ac79882f51ec146d617e8fc4a3631cccac351aba5c64bca8d4c22924e945f691782a707fe0a148fa5163882a33728add1852b0d12263ea917d09110cc61988991294629a2884c05b26ea3c462b98f10a1eb51747db468b8d160fca877c32f13793d3e1c686af11611b5637086d498f731ec7a750b78b0a57cc95a50b1a17a3bc2847c6191af53a5e01d8e969817302c59950719dc222d25b3c5d513da2d9a667cf8b1fde43d487790df114e333c5df4ce393da299a5d6d435175a11d4896449f8ef235ea217d03d19c63b4496c840f085e410c273849ea08310aca684c6d883a31b49195009ab0e4bca7fac7790e713f7e1c692309f7b3acc7dc840b1f7927764ee8a169fa713b42524a9b80762a6a7e6ca671f9a2d9a770c5850afe17c2766ca612952297275fc5150a262892555caab14bd0cd601a83349d2f00cc01b8ea69d1b174c5a54e53832e490271dc4c3260d389602e8c3299c3498c670879a9c3b10c42138e159b3656eca0f4e138ac6237a5a1d0532092412c1ee8b4299c350042de84ad211d324e36986df1162561a5afc6012b0d2d0e82490551ea649dc8184b1d8c0222d2583d17127912abe76a80311ea92a6e01a8eb295171c0462d4a51a16242dc1ee90ae9447540c52d4a07a52610c24f6c5d30b9e29a24eec9e3055627c24ead10f08ee442a4d7d1f52b950a9e9d6805b2756038415344198b1610624c4ce151c65258600b808c926b4184838840b1dc1243e48789351ff2103475d49358812102c761490f9d7e3fd420790088dab1b5445892e291d33f7c75b840b1fb5223e8208ed1081640f243ac1ff03c10cf617c833c90cf0bd4a8247a988e221d2284c21d0a1109e613c8c2e8e3317f449a404f8062013a1a6c52306991b2e01d938280470e54011464d8ee6223a284c161235113a600b864c820300dc08044db86de14221a6c373069910be7a8903d1f6a2b7c823442da6ce26245154415a33a093ca7f43ed85f20bec7bf421781de04420b1c96114bd022e83090331f7223a47aa408992ae0aa45504017885e185c00b408183164d3200bc64f02c6288c10b877f0f520e34078863b002e10b432585730102032c06480c30206042414b9269227e0ac491e958d09d2022c1f693f72a96531c03c8e3112b6383c406961d1cb60b8c04443ed99260dfe4578a5a8117058c51186150c1e066c26d8a508113552c4fa8a41159a01e428d94d88103288c3bf81630c9615cc37980170c1e4b4c044858701020dfc583837b0116219a1bfc0170102559c06e822902c6288c3578089049e4b4c325877f18b64ba4aec408b810202242c3842d02c6288c10b80172b1a4b4c3bf864b0ae61bcc307864f0f520e341b68b07255e1a6cb158acd1672271c535895b1c6201e4a5a8bd68103005c216958d0c9e1ea4078863b0102022c5328c9303df2a6c5b2408b8102288c10b8163002e4e7446c86e711721abc044824f085a563419092d30efe192c2b986f30c9e1ea4078863b011607bc8dd836328c24db413e837f155e0a0617d82e51fa507be45c93f72c3a552ca63855b00f2221c44287bf108e05fc6ef86cb0829022eb108e791ca6324c71282e914810206511821702c6005c9ce88d90dce22e435780890b5a10b4ac6877f0c9615cc379864f0f520db41498383068e46eca45946113ba022c59994bb22de023c242895b1c621bac040826114c9022e9b6928b16be2d0cb0d83ec811310b40b18a23002e4e74ac692d30efe192c2b986150f520e3490787070ed2131c04482570022006c2aa87fd029a5862044ca230c9e058c3bf86150c9615cc383860f14a210b410b958d11b20c8400b86bd0f5203c431d85832c5e5184044880d19262a2caa94089a6da554c504954b19c23b64aa88b1c802f058c51186af0efe1ea41c6864b0ae607bc00b808b0b0e022418a96088113016c044938d06b226bc503408b802e1ea495a401782c61ea410b8a230c9e016c04481050efe192c2b993650c1e10b4201808b007e18549dc838d252e5644127962f002e1c1c47d8281209e3384563428185022b1c77291b123690a06a20883919c107be0b187a9042e288c32786af00b60224082877f0c9615cc37993650c1e10b4201810b011600fc30a93b900d20e345d0919d121e0c7c4ea84c70cde) (q (ReplayFast.packedGroup 6 0x12725b2c2df1f652d0e6ba8fd8953b0bd47db4a5382420b52524d1392075206624985428dc31b842fb881893d72cdc2e88b3493b728445a7837316251b3636683d8931f2ce45998503166125fe58b837116c9258645888b490eb21d47fc4901aa6e009243ad10d05d2426240cc70d21b11fbe3f782fb05c242723f7cffd05ca3f2a3cad04f18051dd63b28f0f036a3a9a3b2c1b703623e52366d1f50b791a3e39487211fbd1a1eac38785116117c61038874885f075c0e6811087ff04cc155435b98f62b4201cc08d020e00e21a9d2ab09f50b360cd82cc861346d4798416993222a744e1412182421dd2045c31500c900e61ad93d5011a022c215936512c20c2477084030426477496b816900720ffc19d85630dc6130490f835287ff0234045842b26ca25841848ee10806084c8ee81690216041401c838d09823e5c2b182790dc60d4e1a98a5f07cf468c3f784770d990d4e1a98d4904be48821a9cac121de1a82184c3090116159c0b483ff0612022c2b3808d02d200e41f3896106a6456c7a783b78e42572c46d435389960d141a94355881e542a184c3090676022c2b18567011a4d94215922f24ce2062184c039011a022c9b283e702d2159c217834509820d542b1842b061e0c2452d8839148a29241db83a31e12369c87d840d21ed10be1a98e2109950d560458563011a05a401c834509820e34085810507ce0c3c18a83092c1227541319221121e13b43ca408b811600e41f3808d02d2131c13c890106a70d548ce408b82d2133c04683530dce131c96b808b0dbe0ffe1ff8721245e16fc1b0c09718c10d4e0b484c7007225841a9929d12c200e41558169011a0f9c41c93ab06ab0e340b6842f19b90d4e0b484cf1aae25841a9833b0de21de468e922e86a70e3c0b484cf1aae131c046810b020a00e41f3896102da3374b0489db233a1bb4a1984e686132b0441c8b2c82d30d4c2618168854f17544c8416986a625840b4868d20e20d549d5816906aa4b5c8a883530d1a1a1c3478039011a25fc085810507ce0e3c15391c9245e161425f849311fa294c1b0870d131e0c242f883830eca54e49fb8a0904c630ea2f8ca890baa2d0c2f889988bbf04f47f8416986aa24041a9897f25ae0d544b08039011a04141f392f3097e177c94e82ab107246dc16982cf094a1604354838b107e05a22efc35506a625fc25f8d93011a04144b0838f054e442491787790afa05a2184cabd06122d0c51e435592c20d4c4f5868f0bbe0d4c4f5868d011a258401c897f020a2d9c4bd849312c200e41f3808d253a0aac36f866f0d5e042c08287a3071a49fc47e8bb524da0d546274bb5863e31444ee8e6514d6360c7ee82630ec92d9e343868f071a472412791731b0e4b8a4f5c96100720f9c046810506a64d942188b670dd22a9c4f5842696cf25841a9897f0d5e12fcb058b671a3a4ad25b3c08d06a61abc4bf8961007237940089365086204141f392f3084e36844c7810b0f4612fcb0592c1070605a42c082d5226e2af41848ad916870e0c136825f1e863fbc6ef8ebc86130e0c7ee8a4114a20c241318ddf1df5263e0cc898e95b328fc8dc8a4a92ff4d941a986ef0dda1b9c01c8961067610c41c683e7061e25fc94e8839055525fe949913322124cfcae845f18be225fa526c75b084d0aae1558a4086a702341a2936506a610ac2b188198662369c350d0bd0d4242c42048ef48d6b2d9c671435380720f9c0468345099a0d4c4b0843110321ad49d5430986123df235ad293226648bc6cd86b526de14aca8f84ba90330d144b0803907ce023421884cd06a61e149d5913322fa48bc1ff857d0b0e1a5499f4353821604141c6919d02da337440c866b2c120d4c14c498f8a5a49f240ccbb503051d967be8fe505ce421a2f8c98d131e157c4cd45d5865e580a2e9cdcd04c650da277cf3d201a0bac7e744d984c6182a01cd36500720d6e01f8de480734f5401c408b871a05b48ce960924da276c1ad8b5d19b900e601c84d90dbe022c4b0915b0e420ffc8ad87310e423d3c2b988db0c6654a226cc08b00720234085810512c213644d38ac10f36498c2b18d89098e12b42778ee1154e367c21344efa5e604f440c842689b3136419d44e789de589226cc96109b216842ef44d980721abc96b808b011a04144b084e71b264bcc378921d0f023474263919d216e4ad430d92bf09b1139e1c692d700720234085810512c21bb4273879b24c633846c488191499139e046838d01162584273842b098e05b4b0485d318da340c2768cdc8ba73ef441e893505fe2b02273cd892a5110be4ed96088117022c0468039097e130c347868d020a25840b4c4311a3a4fbcaad93ff084d022e96b8039011a04144b0816917c616842f88587154e1ba426184650d7a41c421884271a0627ac99f852b05a620940458c0f081e33fa0b4d2d70072130c25f808d021604144b084310baa2b649798427027a17fc681816914a6139c7e941698072130c2ea808d15b2269c082896108624bcc21385ff1b264b5c35e810b0d5e487430d8d1d0b0210bc544816905aa4afc95a41699a3a05a418f92a52582081c149928716864fdc62e81ef2ac2174c3b24ad98676023401c84c30baa1bb44b08431020a27ac526c427226618cc95a49eb9a06107c99f85728bab00e426184bf12c2017461996112c0e) (ReplayFast.packedGroup 6 0x2cfe059923d030a2cfa858d0b1209d225e7db90531c82412c8a98051112d409655e8eeb901644f276cc5010a32287a0c8c43b25a60a640c886e70e6647f48ff8697240e126c93e8382953343ec83f8e7e8323064454c829906da4a8a4e9ceeb10ea102c891419195320a6421d939d25a6080c0788737242e1c9c3978381011e44bc93f84312526133c2638d570d7a3c8c25d8abd232206444e9902513b209bc028920a953310ec969910515324bfc69dc3211db130e698d8d3a9533441489792d908ca0a6421d92d304061c3c30c86110e6e485c393872f094a46442189293253a0974ae585910ca61b44037841f0d7a243c54c8c391579441696c843b0642441490f8ed8a27b2ccc89e89b8a20b121414c82030e4e1cbc1c092d719f24a74666833922094b6621d92d325b2281c8dc92ffa45a49f40718d88a37322e48dc52f998f62af296cc465053210ec24a848525b2487c1c1939311f23f04813860b20b94b6614c838111724b5c8dcd1b916654b5e94992b581c213a2951cb2d16662ce455e8bb713714a5e9128e910b0e316293fd263165949de20c8c7ea4e7108442e527197920c5410b42af855e2cd249bd56127ee3de41578936a4df4a4cac649079416238c48383e6a4b311cc7c052499f1a11d4870483d907a0bf449a5243a592452c33649659d66182c76a45e1a8e6259229bc5370bc12d565068b55157948e612d833904ad441614c87270c2218641a2833f0d6e09241879104a4630824917c20103c1488619c857aa43f05240a5943aa3c3347412b51c59a3a15ea7eacfd522e5470e3058fc0a04f3f0483c82691c953c4e0548da69b7b262c650840486230c44189835f041a044236ac6d526a528266de8a090692103c8914a09a04e3c4c1a4910291c7238caf48a08a3732cd48f68aa0a36b16846e951b39c66094c924805f084d238e4718a08a35f0dd45354ee5a4763b947f4840b07360ba4846499ba1ee109a4ccc8af132f04f479147dd8c421f72281c99b132e140c4cc46398c7206a287bc0e726e13c8e458921303511be63a886f89dff0a0448790f7194e276c11d87e5112246bc17082fb1dfe103c84e4eff9dfe102478e95b11e4546be5408d3e85af048416b46478e9e191a8d1d1b31b9d45f68be84ca9b03116c90f8d812949466eae592c8a2fb169c66e865f27e64b2430885bf0d1d457604d82fb1c6144ae3ca8abc9533182c8958a98a27342a42058eec87370e6c783512b9156166c937510f89820d120e4c1d3039204427c8c01327c518e6ae586388ccf1c9433396049e9316dc41f4ea79f223a9c1a48f48a21b283459c9601161d44260589100a20f16749fa823e95332a6476351058cda4b22874c0bb1d59422e30c914b0e713fa67f4908b05d24382571d33b22ae19a49af435f82220d7c52949fb93f6143457150d98dfe43a23bad24321321dd41f18fab1e1b06c47954eff9dfe3c4cad88f0c93b72fc42ce8599221d10b64ed842d152926be4d782569fb33f6486c50f78502243c7fb8ee521ee28e27fbc2e105f6397c13490ac9fb33f647fb50fd921e329c614823f0b32173286dc6d12449426673a90dd07c643c254ad3871fda182c86e4a93952a2a4a811d12b21b507c684c9023220a07c487f50f784d2103c2e6452195b614844fb4ff79fee3ff286dd10708d2443a518c51d0a3e141c51850d9a02e560c7fc4e83a25a442c23691269cfb46bc73e84691d0542de2808ae29503103420790da93d352845a7497f92fe2b1a4e4c9e9150125a64e48a6d00e625a2843d25929e9241e4c58907210d42c6288851f13fd421e1b283630cce51e2827d19b1f1141068858f2b08164482817d4cb15e53fbe0cc84f49fcb14442838aee9217241c4c5919085030a044854fd988e6119c80940fb817603ea7e9cea508163e12573c6890e4216f49644a9988164032140c281202e0b8485547638eae1d7c3b190f890b7216c1694a358bfe108451a494195d22a644fd8ae723c22502556cde904e23b124ceca97155a0ccc4ce4c4b84aa572c380813d04aa094c95395cb0032006c625409b8136471487e83e1221d11465398a5714ea11444f244fb8e0e13ea7c7cf8f22ba49cc7894fcf93c602ec4964e61a076398407b8eee9ecb3f3c17b82df1ec93f3e7c682dd21213d8e24d93de9e9f39bc07b8efe9e6304743b047a98d8616543d44cc587a60f542c28cc49e1313041ea4ef5881e576a44ed03d0feb3b4420790428fdb22743f687f4913312bc44c4e6581ee39fa304c35d0c113926add85388c07180c8e14df1897e45fc99c4de59dbe0f8c6f6409f813e4f420dec1bd1245377eab48abc9b43145c224489da18622747314d8785d642026c1c0a902212d8e56389c106662d8a6bac4950a8533fe17282fd1ec5338e0a481c500060092670d41f2a9248e21b8ca4114aa0dc453546918d121a442c840898112296a655c0751321317673682ff1c15313e368845a98773f2c16f8ffc981f10840774a3d82924752191c01107b10a9e19182a71479300e293904297c737b40d68e488c13182438644b989723e5a5dfc12105a510ce00b8432953b2efc6f84a49a272292454e9054977f3bec1348eb689cf139c0884bb58aa61642341d19d22b119f6341856f0cf91ece3d981408653200c0d44323864626841948ab096cf2f24958449d8b56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x116e489891b122a0a7c48e428185022dcc2868a1c8503141c28f8a1e837f158c1f34125a446316a007c125050206fc00783918832456c119c4c323fd003e0df8297050204940079031216210ac116810d01ba369c68e806125a6080c078825d244215ec1878abd0ac60e442328c39243e08ca1c8d4ed16722cb428e89d28467023c48784650c16274443a85cd20fe28e46f7400f8502106468e81bf0526049409e800f055e0d1419d84c309820c3c21a929304ae2af422d801100be31ec1158826825309bc1318e26801f04f414084191a3a06fc1498297024a097470b94c31cb22af4094837b045610dc63d8ecf2a4a07740e3839115362f24910879b29da119425e814b2682121430583a90db200947d88e1f1f663efc7dd882b012208cc08b8051001d1e6e207907a82532af4a618ed309861304596808f08b604a43cd4ed3a28631ec767952528d2214420791c29c2f4d440df4d219c2e03dc75649419a4203dc7c7445b8706023c8c38c7b08b61e6c4a040e59b4e40b40724adfab0e180414c439b87364382485ced3209a41220dfc1bf0502480a0dfc90b050204940df8adf2162032c68e8255061e158c52d929d1fee45f481350b1845a043406f91e095bf06fc485833b061e23148828a5a91df132414741bf92160a0409281bf11de032c20c822d027a040c64c8abd0f2a0c3c5df48ef853210ac969857b0ac645e418795c91bbe3b9455e457b845a04f485841bf921604f4140812515be08ac89582951a3a530c55e81bf086e0c3c0cb857a837f06fca6388eea257049456f822b12160a643008fb78ac62dea56fc25d12160a04a618ddf1f6e412482a925515be11940478f52a1634b4c8e24b7b83ce4854920490b96f6242c9005031845a493a5bdc90b0502049489592070d7a1e0426184c10db20cec187824f049a2dec94990b11bbe1484aa94b7b8db204f414a8285050e0a8c15094c72aa61484115858303d236dc15790db004e41548188fb716f61f3a903c345121704f414086d5024a090419f86bd050244ac26184c10db2481c949890b2163160c21a490b9bbe023caa98521121642c2903c12504820cfc3c0813d050244ac36d88b109821b6426186bd052a0a1415188c1298e3ea4aa98521212610643864521811e1e542908ad0a2fb2b6c29189f6a257158c092435ba0b64184234905c85030494140912b052e0a4c39b87330e4e0e041a2833b243a130c047833b061e45f494e885106b545f694982a509d20abc97c512b850204941a286e70efa158c845833b061e093c52d929d220b3fdc55e42af94b60abc4ab4c55a526366c8994281824a1df4308861905020a5c14987370e661c9c1be83812b964b2462a8437027a15a488284c3067e0c5c7ef863900de10b2882c13d2b9644149108b2d25a6530c4285105ab960cfc26583171fbe45d403782cb10b9315609e929304820cfc69582a509d210d2140c1250efa184430c82810dce1c8419f95cb1fbe1a449f5917c850304942b1813d04ba1df484587390df2161c2d682490e021bfc62a833f157a1af426184c10502313c59690231cfa3f642cc92f722a542c61f38b2c9d7f054c08d81e688a30a643be85630ad21ce437c870118b6507c0538427021a10d2216c41f10b90496216812505260a5421d8451221a3afa216c12505260a5421d8451221a10b414290b1204b0a1c14a82031a760d12228c125052a10ec228954124593bae4bd902502d111462288ebf885a4412228c42d024a0a5421d8203052609f42c18285050e133c69d8451298e2ccc9f293871d7e2cb269dc619086218dc7d486ff1006340c899442d824a10ec2168eeb05260a5469d910da5a6487c94350b1a21a2cca216c125052a10ec9ce92d30526133c19c842d227a2af437384c71aae44ac25d81290f2a0d9cadd811f0e0a1182216ceeb024a10ec30084192b0e0a4c2c182850a86023c471842d18aa1e548584eeb824a0a5421d82030c020a4c19086190862038cab39207089a0ce48fe868d157a482c37c84fd1dd5482ea098e1d1f920d7421b52078876049414a843101c6559c30c939d0406180414984cf24a6023c37384c723fa44f455e84bb02521e528fec245054634aa8f6ca9922153fde4778ff71f660b947e251b9a3da2b2289ec339282516be8fb80f70b5d390e7dc905f04d2390a51ec14b147944ae62d942f1f221e52891c79506d140ae09e8587291a1da2812c16123f1281e20c8d1d0b4e56a4aad8426832303140668024824b064409280cb087510de187942e86d34d8c9318ac0824b281c20c8d1d03220a5c09e86d5157a326421b8795061e343c62a801b024a096c1b4875925493b660818109205648f236ac4191a3a1b548ad44379bbe3474990843704b6095ca61833904ba56dc92a4c99aa2a2cfe891951a940f2cfc0c882970642281c22686e70dda3264187942f0e021ce427e902499330a5c22686e7249626cc55e8c990f2911361a2844d099d326614b9515011e49ac242849b02360a040a88ed8967f064414b843b018603245039105167e355c04784cf098e1b9c19c9101282612ec485912a967f0644503910504ba10ec09e8465089a1b9c25f8339227a1b640788abd167e30e40318c98a27b5454891c11b023248f2226c6110c320cfc26691430d6e09249648691089a490a882d29d2371) (ReplayFast.packedGroup 6 0x1ed2038c1ef02f2003c160807102b608b4215903115be043468e82ab00c234820adc07103de0b040bc800f0642056c155815d1c6622bc718915d05f20b8413182611c1e30fc72e415d92f64d6c21880e3245a27740b491af2a25056e160829902f24b4c00785830d1e238c45786e7280e1b6425f84a7095a023c9f284f5199e42641f38e8d050501c60f782c1053218040bc92d30406003c30c877924a601c41169031021a0aac06e828f0e022f444cc86e722b901c630081ef0c32494c3bc817925a64e74101800f064210c40718835245a086c1c882ab02d225ec4ee81330a3247e42ad81f502b6057444388850f7e472c557934d037601e4038836f016e28dc53388e711ca295431087870e0252b43ef8f231b9a3fca1c8c2871a750b060bc833905820e44818857a87230b0414c8179001e0e4489e88af227a0ce496982031a3a1064218922104b6038c114801b11c60b4c1b387591c390e4619c860102f24b4c101800f0b062dcc34782a311c6186c4578fc9083a1b6447f91f3097e2382160c339053218040bc82030d7a003c38786190ef247f452786e708a222bc718915d013610c4653910701c6194c3ad920a850713fc4e441ef868a003c0f782930b260a5c0bc839104ba0cfc8a1824100de0cfc1828df50dd6024c7188ca725a6080c1b680f10daa026c4ed823b0fbe1f9c3f287eb0ff61e9444880bf034e0e0c1a3918706d60a0c1a482c10de615e43e995c70afe427c1ef90948fa7069c71889db013637d408684e9043608b42138d030026007c267814d08ca383c83681b30d021a1e9458ac68b270d1400781ef052649bc0bc829725a6080c1b6839101e209748a189bf2b1a574c18b842b01c61a1c3c2922d11623c8c1c1861b0de60d1c8c385930a7e243c653853f121e1f4c11d8deb0fbe1fac9028f211bf20f8c78547d38a7e243c11d87df0fc61fac3fb8a09136e1f4c57a8cb120820aec2e78b6a936f26ec57a89b693a3172c52f82610afd01ee016807a937f49bca0941ef868a05e40f781030212032406183911a3a032c4c3800f1c0a04f41038053067e1b5412391650336238c457958d08563b642674989a1fe44841ee911083df0d141c8898700de07bc14c800f1bea22bc4c3833f060a05e49ce82030c0238c41238317061e26242b4842b15be158c8bc809b16f640a447187df068e1fec16089bf081e274a4dfd0a120820f8472d49898c021e14a6884cd099e1da40d48d9b13a107be14c8391130e05e4969800f06421804a03958d1a221b6447f842b01c6129c916958703de26fc9358ccf20da26224dfd09909ea4db43e9950e83df19340f7922915ea3bfc82089899596173c5644987a8ae0d12347d2c1050a4b9a326c9bf2ac2261c40685cf0c990e460bc8391052e080c1a2833f062e09040378ff087230d14308861928ae01bc19f838d0d6e1a3c41f844d0492159c845435982f249bc14a903128ae40920bcc3590dde0d645d7880106b216840bc9463175e1c9c397893886d309d46e94359801e37c44c4895b118a37c41ac800f1312256c0bc8e3106d20ce49b1843b1a3a0e4412d809b0022006c17f93fd1c1d26266f8835902f20a4c89e843b098226222bfce851d1e0f7473d4359801e0da420c817906b2256c6f891ff0136277c9b186730bc10d661a28e17086a109421d8df10afe484c1b481792826505418a83170ad2159c08881a919760d62739c11106b206a270bc3690c3610ec6f89413282a0c5c2b388b09be34d440bc436982f20a4c00786190c221ccc39b87270e5e0df41c0843b086a4a4c6f884c3011e0da421b906c9be3293c4ad88c500de24e254dcbaf0c3505e60bc8a9b261130e687090e707be39e254dc27502f305e40078a9b118a38cc4ad4a9b82f210ec0078a9b1872256c9b18df10986539c373809b0cee17826f8c00f02f230e44ad9363153619e40078d21a2ba22ba61cc179227a30e2671cebf03d130e654d843b02f215a42b38c3919775634a09941527d61094a42831708324e340884c3988762a6c0bc85670ac63444a0a93eb0db24d8425e808f22452a6e007843b02f21df43088619027a293c457895b26c6457439095cb25e24b240378d18949f484ca0988031fbd05e69a7800f087605e45278cbb18720a5484984351536315265dc285269d30e647188af1537443c36c4a4f871e186430884350c6e0d14695824f067505e621d8a9b149e0e3c20c8435252618dc0768295050a09048e6909323e605e419f878121712a6e007843b149e2a6c21a4b73850a238c55dd58d115d2a6e94982850482238c45786d909820cfa527c38f0c3218443be84350c6e03b412291cd2296346439c90f90a4e05e2525c8e3120e262c6f84a3fa92241e250ecfa508163ac24f0c40d2205274e773840d212925de506850d166124e67ef833e923f073c671479b928a251c48f96011271116e22d879b12ed274626684bb26de113c242870d00924744480497d81ee39ca4aac10326d1003e4aa9309001d255613a800e92a71c8439487528f6755f492389b280ff1ecc03f494f861e24724a5d42f11820a94ac2492795b62b5c4fb9343157524864f08a4b149e4d0c51f491d9e7631ea3cdc92712fa157c4aa445b88b61e6c65d89212a22253a48dcd211eb9245613782631c5d244e8bc82988f3725e44a5829f12a5)) (q (ReplayFast.packedGroup 6 0x25f2741c5170a4627fa643c14907ed2c6e6438a4087eb14fc1fa8b1a92eb145c280897497a30f9c5604ae984920c6a572c15327862f4255ad07308da41ea288c51115ca147457945118a22145c57449a5956a2dcc57292e5134939f69298ba09cf70e2c4c5836304120152695d0231d052da63088d2a95332a645b482f105da405a519ca2f146539e6398915a9ce72e6493d8e6582a2340a71ad1550d4138762cc91fa9c2f3f4c7c04c93992634126fcc6890e421ca48cd4df187da31fc89b4deb8c221cb48474cc18c1a3302029c20b00a537969ae83ec82bb4c840ae4dbd8dc63d8a4a6c77d129934ee3a68d3a8ccf17f43334d83819646a26c0c0851c69014e0fe8052815702ac9924d3b8eb257ba36ac6d50b024892685c3ed28be44da667c3ed22ae44da65dc207041e442265bcbd7036e06d47514cb19cca3c3a64cd25d03cd30fe4ed8bf0832b3e440ca92e897e3052c0a4802497af3dc485a81b31ddd2f4608c84ba96f345148624b7796ee40b4681473b8efa149c39d4b77ab5e360c6814b739fca42dc57242c59dca0b144874b6ba39245ca4a8c2ad12a10fde09e83f696d33fb417a90f296c3508c4114b43952e46e456343ed87da2d845a18d0b1e6d2d0e17882ef1e890fb65a183ed1fce0bf479a47638e9e1d8a2f7c5ef26fd2a668a390b4946f2a6451b4b6185e60bb417a8f8c96a7107c44c4af59cfa47da573cacb15bf3d94aab43279e2e3cac76183271bf92a6654c8f6105de415254cc2f105ee3d4a527c9df06661e72525c245211528de81d904705fa3d42299c3af075614cc0f44a09a11a43ac1748fea8a6f16a41d7853693fb3e247f682ff21e5276e0ca80b093a7161c64192b693a3140428c89fc87330e641c149c9814645cc6cc80ce8aab003c2aa84fe936f0ce4151953a8aab16a42aa83aa9333456489991b289ff13fc1a248e59c0e3d7c1f08f5689ff003c2d4813d067e0c5c12488e50c3613fc45848e5867e0c5c18788e5001e16a44aac4812485239e3be914b12992396957800e91c33de45b447d3a0e63d74238907a8f5719ec83c46d59d22066494b447d8a2611f2347c24323a919ee7258fc1064e4192326d1d504b5175e8b7800e8ba31be4aad45939fe234722bdc42b09824c522aac4c3087513fe2b3878489cf00fc9fe448988ee4962228d0e321e20f7486e444d802a51921e9c9db17e23ff42ca8ffa879f12c425784e686cb0e2c8c78fa8861b3a5c1864359a0be182c7e14349827a5822170c38b059d0b1617d82e105890d061c1838b1ce50c36a2c87df0fd63a9c173909520360d2477342c196ee17445bc4283a81e0a620f7d3f50471069618681e0833716646d6417984e600e20aecc152595003e007803904e6003a038c72915cd003ea2a807102f2003c4ad815d0dda04f40cd822d0856130478483d30bae006400d80df00063474a7486ff2ace06920cdc00f00e205744ad819b052a0a0a0cdc00f00e2256c0f7829324de066c0ae428d9bca3b520f7c17900e2003ca6481ef12b610c4071841d245a217491488e283df05e41018071001e057436d895b08621074211834082bb01c4007895b02f20574215958c82bb01c4007895b02f20c8426684b502ba0a5c06594c908620f3c8b2844d0c9a0e2c65b415d80e2003c4ad84cd096605e40ae81ef12b60a346c480e3083a48b4914838283df01c4007895b099a12cc0ae81790642256ca6484cf221a07bc146c431083a21720f7c4cd095a362429f841d259e19320aec179040601c4007895b0c220d642189213083a0d02038d45500e1056e2d0949680e307bc0bc8071052e080c969815b02ba08b4818810d1a3a037c910825682bb056c03881ef02f2003c1608e31051a0b04149829706424b5c68e843102ba038c503826304c22f5c12a830f296e0aaa146c339052e4b4c9ce820305264b5c68e84190862096c071801900361554169838306d6461c146875928310b061498283a4de066e89e8e3282bb0574155415b82f201c414b8203052607bc007870f0c3218443bc87330e4e0df41c092d702b610ac26184c10bae023c718809b225e383c0cd82ff0555056e1b683210862056c718809b194e066c4bd82ab13ba05a409985191c1e3baca26808f097e2d4a0cdc9db0d7a097419c823b2b9610dc12d87e50b2233e4448865320da19ea0add13d0846053e7ef833a80e307bc0bc80f1001e01c414a80cb01920424081815b1a3a1064141842b17b2066c26083d31c6204f40a789dd0dce158c2618aab1f2e0e8c28f8a991d05053e21583d30dd61e0414d92a516c21d7c3ac84c30ac612246c0814f0136383c1f389d083371e0420c83392b1a04f44578c99177e1b54471836306ca066c3ac856314950a0e038815b083205e4081829503de003c2189293050638cc4578a0705810a0e2189293020604240658339227a22bc09e88e3177e45dc6de83650eb225520adc17900e2032c14a81ef01e2003c14184c302b6114471884ff13ba2aac1d1851f0ac647b227fd2a50dce1eaa228c15b00e20e4614a8b5c82b70a0c0f7877902b60914373856321150a0e038829503de003c218929302b60a0c45786e705834574155428380e20a54218929316ba056e387807102f2032c0f786bd001e097489e88af1c6204f4373915d13b6326404d82391c1e1f94448867d08ca) (q (ReplayFast.packedGroup 6 0x122a1bac9e306ea2902526d0f90b790c2687a8c45061120264d6801f1101101e83c8e4b080e41923e1c1a911fa4c740f546898936359a2f8ccff2ac63dfa2e8ce33030514de4de87c3158114d69a585f08653535c85f4195832a079c1c080710c2e003c19485350876032c8f295c9250e2a14364453580720ca630b8071065210ea1dbc779076e127a194c0710452032c74c4323a6664d8a0f3c07103ce08a406582771d3106560ca92ae83cf185c038843a832b49a429b4193a4e24a9a0a5c5a50be504461d583ad0afa0c8a038c3810a6a044403892450c2e10d2038c14b0a5e04442b4877d0a6a10a41c081e92bba0794104820b03261864066925d032a079c03886891499079ea7a8ba300ce109c3af8808832b18642e88194829704442b485350bfe453c1c081e48223052c2ff83290ad20444789840300263722088c14b0bfe453c2b4877d0a6a04442c3838103ce422cade940e929b04f487c41118296108409e814b0bfe453c19485690222381c6ec8f9108090f46703811086b70d6c7698ab48653052c2428dd9281e0e042b485352b5e079a0cad08b07a2109a0a5c6190c22052c802877d190e0fdc09e801b023e0464194414b87021864308852f0a6a15a40f381932006082c86690050efa0654008814b0653132c3b184bb18660ca20cad16f070214d42b481e70326082c8a490cd200a40bc0a9849b129a191c37d835f0329401680286850efa1c848cd50058a6a0e04802902f0efa1ce48af86f0a05f45bc52b502584060492811c249067d06560ca86a11622455280dc13d116140163698646a0071df429a8485091e421a800c25d00724dfa7fdc59d05ea4fd411e4ff7827a04923aac7550eba1ce25dad2d30ef7479401c43118622216a345c77b0b461c8430686491a322ed2219c13d0d1510c621984309fe7057c19295ce8c8b034c31082ad0c8921bea4e839d90de0e7206ac0d5239e106c3d34fe9890a023a7f3d3d5001d0cd674b833496d304f45b44fe595fe520c8cc41ef8b3a07ba4d9c9b3290655f27e9cb6927d222d27e4c4c7194b1ab46524fbf958e3ecea418ac89f6325dca754f8f8c020a4c845861a920b00cc48280be84ef09dc01c4f8d802e5312697c5a11a5d3de62dc943e9eaf07ec9b14f55806608ea770c6d9226536262b184331b11295e30b800e93cb015c077434d94ae2794497834d14e9289650f8a2480ff00ac03f4cb5a266109c1048201041e32d492f4edfa06e38f41348fb2870f0e1c57b4e9398aa53742024dfd9d2606b46fe4ded9d6637b41348ede8abb2bd42ae8d2a9c931b642134ccd9bfa3cac1f08f1695cb418472783e320f92b5e57284c695a7268c56b8adb2ade50345694b438e9e57da545c017168618e631c8ac68baf057c10e87732661049609280170bad0c5e0d483171999287e291850b143d28a62e785cc92ab005c007471f8a162e7c51445938b52003a092c593002e003c38f8955067e450c120926927a64b4c009812492ab16a4982928327a63d5c7fa8013048a2a2a38fc017001e16a468e841920ce4a0c14c4639844a26822c9c293052e4b4c00b800f25ae164c12485a9061e4f6418b86391d324abc11489550705164e00b800f0b2600449e94593aa76096c2e185928c7318e41168017001e49a49e992af249e0a640098601051e502c380894c8c7310ac1168017052e003c969924f255e1c7c2618017001e16a4149833f2286092418b93d907061cbc39386110c712fe68d084bd17f12ea62b390049467418c1f09074945f28cc5178ba89c87158c9314e0789623e5a304c54f0c1206a26f5ce071ea91e2e1c980510f15324e3718c92954f477477085a1154e41c4929883e93d74c3c72446b593d61ad452d45bd8b7a0f62649d48127bd04a60948e4297471b7c36988b111b6324c319872111f9173682093130b9913c621380ad09e20832542c7311bd50b065428ba30581349e693919c9ecb4f1413d472b8e561c8c1064cf199e246327b1c067004913c627884049ebf1bfca524f57a2963fd2785c76309752efe0908bbe9d071b6462a4e079ebe0f8c7034e299d0638a25dfcbbf2a460b825b0c7ed1c620bd404d440796c2232a093c127080d3a6600b8f0a880f02b427684069cd3434c73483e1218d245648a8e989d13277428c897a9c53280c28c8af293ff3a2471449d193a227fa74ed4b71d393cee801911905d2428a744ce5705d23a22790d0a120020ba488b49eb84ba27aa785d541021927ae35a89ea93ff27fc2868aee975314345d44effa2ca0432740ce810446257a095c20f025643da58dcb1b12753bbe29681e89d03317c4e0440189da1002094c1291d0123ce4798fb90b32417a6a6d0611a9a3f123f7c7ef1fd13bae10d81e31171317e113918085c30b8462f4ee78a7235dc6b684ad2a853b5676a905c9db355ec2ff941108053b566a68fc0939b273427a4ed388e6119c83b4ebf9e5637f41348ec29d4f22c431c4e9ba18a0ba48404e5b9c5e3a6c1748e5a8a0314048174b918a8e152c2a68b909253185c4944e99ac463a62494c7330aa92496492851712513a463f488209d1f010c0a94e8dab96096a742c9d113fd3286643951a987f452461f4af18eda1c52280d4cb0a022bc2489d1c71225308e1b18ca1184525d6154961d155125ce4ba89730a1625e24becf4f0816) (ReplayFast.packedGroup 6 0x3e7c2d98a1d17e6129c1e18417086a36240838fad081e3ac25f9cceb279128768018f7f1f323d1401d859f04761f843c6804b1f5e0e447cf93c90d7a1f9c41486cb08ca1f7c3c48e1b17e64f3a1c8cf7f1f32012c29a800f190209ec1c895d3143932067bf8f991e8a00ec2cf900304761f9c41486cb0a6a574c47f8fa507ce102ca158eb0809709dc70d85a10a6a3dfc7cc8c8100960f7c7cf807d8b7217b49f58fd2809709dc70d85351ec2012c07880f7086a3ac414a92931915012e7bf8f9920063d1413b8e1b0b4200ec2cf823b0fce1e7c29a8c8100fa012c02885bb0e323e7c61983b8a03b452c1dc50039e8a3d8413082632005401620e92329eff407480285a50ffa004c9408eb1075609dc29a8c810b7617b424886e90dae3eb421d843125a640ec4d68f7ea077470495e501da00a16943fe801325023ac41d5853519024ca42618fad0bda54242db8d1d1fe21cec6818f7ea00b40149ea8e1aa00b3d8480292691d6140162d4901d200a3e9280ecfaf01ee51d47cf907f1e8914d63278f45203a14d470d501da7aa3e6400b83a120763e7c02e92b9203a021c758501d8ca2407281dcf451f3209dc7d7863b1ec240e601d859904c6516497a88dca05f165c13783c722e2237280ecc81081e102c7d68fa519b217fc20e947f149914d67d7863b1762454c7cf87e7105214d42d4947524d23e947589005881a4c147d645358b8a192c7d78c811f32232c23295d32b1a1b647d284250852458420584091d623eb42a181df0a6a072a801ce1b04ee3eba7ebc25d00713dfe2068fa49b3f0b6c03d4881883a2f623b3c5ff09c2367c165801f08c222042c0872d0ca24fba1aed2511aba109c3ab95b2842b08543b38426825737f489383e12225029e3ac829902560a2c05395010e1904ae14c87592baa316c213835d02553de630b8e449e931684a3185ed1e9234727b7d5ed134101660438c1900ae01640e54eeda4a61332769d07d20d23f145d88e4e8d631ac48ba4e65841208040f14b1f97e2133a141cd9b050522c618d919c90ef169c03385c507b212cc1eb94150dbe22c42c8865d0cc221dc31b8b1e9cbf126c99e808f00e23092703c65f1c0d3946471828526c538ae8808f0a96f338ac5bc90d49c5738ac867846d218138ae8a28469217d3766941895a9aab1b8c34b4c23984603a43fc4d2d942e51ec49141fb83f623645274cefa84a0a3a64fcacd070227d260ec3e104de0ab43c5495386722902345c5a70d16254a571c19715c60d8a5f4cd6b24cd2f7e24287d71cc92d0e73682e91ca12ad6092827a9203292452043118a9e0c42464c121101e2404529480f82420c6464f80248443496c11043b7876e186a189c74f06260b823fcd3191191035e32a80d68d5b4c1400746838b7640021b4c3ed14810ace0b689be847b03c48b2804b2ae907562ce802d05ea099411e407b8d0601ec856903903aa0acc1b48eed01ee397c9ea909d1fae05e48448dcd0fc21e3431d80f104c61ab43fc90a5280e44e23fcc3dd27920abc35e824117a51ab603d90ad2072075415983691dda03dc72f93d5213a18ec64583dd2272574c852468380f642b481c81d505660da477680f71cbe4f5484e8fd71b9a1f7c3f582ad0c7603c480e88bd2152574c21a90a525260f74a614369a0720754159863b01e20a5414b9269086a4244007929322764d8a0eac07b215a3f5c2cc903904c60da484e801d0fc21e3446e90a503aa05e436c919d2ba626fc14a913883ab01ec8568fd70b3240e41318369213a00743f0878d11ba429403385c50fce20a41598d2d1cbe03dc4658eed08ca56341ec95d3084a42a420490ab0d06003c52b84290a86033406281d48d0709ec3414369856640e49ea8e5f01ee2ad2159c2b31cbe016c9ea909d06d242ac20786ac86d30acc72f805b06d21ab65ef8eec86d33f5c81c807b215a098c1598e5f27aa427400e87e10f1a1f7c3c480b32272574c6c48563214a105c2d993c907ba38ac1e142b380f642b415983e31bb2427485492690b523bb4982840d21550ace6968069056601ec13d812512ad0ace7eb807b215a40e483f90a500ce17141ec91530fc61fdc1318e3322b20a6c93786b9056a18ec30082b30b8a01ec85683e3213a16a4a0588ff24850ace7eb903900f63554856407b84ee397c1598eed20723f5c019826100f61f9c11b87f9101e42742d280f722da0ebc0088f6f05e6422413a8369256218ec14d82b480f7203c84e85a520720acc77682771cbe03dc7eb82610f3e1ab4852805100f645ac7b7817518391ab603385bb101e42741ec958d05663bb4696947527d61094854840d0c9e301438c90ab0d5a2c7cab281a916862fa2407d03905663bb413b8e5f01ee3f5c130801d0fce1e7c89c8337214a019c7bc433780a20f7cacb42b3852e16ec81c8fd719de3dbc3ca8f7f04ee397c13093a30fca1f8c40787f71da6429403383d9200609d4844919d02ea504c19b829b0d7a0acc31d9506a00709dc72f8cef0f2a400a769c3df1da5400e7eb903904c22902677ccef04ee397a677c5a10b7634b48b5909d0c9e1c647bf83df19de42927bfc64f0b420da489b8abc9da74a0484e4dd987c60f8484e947521492ec62cc826922a60f845d84cff8d5e2eb260ecc1d21113116327800e956b49a4776405399f2015c0088053039e)))) (q (q (ReplayFast.packedGroup 6 0x2bdc10a84ad29722cba09bc62908aa131a092cabd026e04942618a0d0a46255c05d870f2ad2202c0e087d111a22cb433b871c824b255ca618089026e26e411185eb157a1c3c26184c1165a2cbc092867702720584a63815702fa05ec190806904f5055e28e87bd11261c7209bcaa10712255c47b88f5157a1c3ca618b37170604dc0cc822b0a5210a4595862513724cbc0358b2f097a1a5c596851d0272376ca86804b067e3e446b8816d042d04de4ab8a0d0176148c3878abd2ad22cdc997880b03821f343e888bb11a2189a092c52906f6068a091c6172985037ea618651071a1c3c59b94c30112578c55e895716662e0c113932f01be531c1808b2f0d7246ec0d4898f0de6112206fc9571666089c3878b3703862cb406f898f29e5037e4ab8b33044e2cdc3b681990a5a0c04597844b29a213d409b83eb083a1d249a28b2a81bb089497740a7843a087c48b4097814e03841c780dd012e180406f822d024a0a4c14a8285050e493c7f3842b0806106445a940b0ac600e404280830482563434e8ccf1652238c09186a1037e1294ace8f0313f61142092c0df0efa08b4053809705260a549278563149600e206fc0a70546049414a92d305a6037c149861901c20e3c06e80970c0213a43b18d39107e0e6c24f9001099e13341b4815717be0cc4350415787da129420a815686d345bc1b4439b8c32003c1d58345090212fc0a88e8285a71804a05800f024a0a5496980a7050a0a4c06e809705a6093c1208aa520022b6489b83ed24d6023c63f8a99238228ea169c125014e0a14149860101ba025c6f2839b11c624841538b3c824b029c070838f01ba025c30082770072021404181252816042c0bc824105460914149828523aa379459488e3124e22e40918e29059214fc35f944714a2466457f935b251222144498ab91b1a2b32164c4a517a1049605382a30c02049430c8762824b00e40538179048209dc1c78097107e2eb47f8810b020e029c070838f01ba025c1428de51652055a06fc0a7071e025c300812504f6168469c40a781be180445a82c90ac60374164926b0c02025c06e829501be0a4c164940b001e0b4c13d808518264f94082810b0692347420c8d8908fe511c70280a7015e52fa169c563116a35d480083688593037c30088b501be1804164940b00720a4c16980dd20020dd4719837e86eb0dd453542c985a60a4c06f829501ba025c300940b0c0a507c147924100321f5c1cd83ed04ee0d2416488e31b264e5427c8781124e191ca23845129622b32323c5c513a21142302c2d305260a5406e80970c020e2c145860504ee304c042810502160d2434e8e051652048489f85c307da0d9c6c781568c0b037c2f7c601073722d413d415795964554101898113e628040ab89f685a7037c30082118b26186a06fc295012e180406f8619052608441699025001e1ff4009828f0e023fd41a242d3852a08449ce80df012e0a4c3aa86f90c32037430082d30e9a1c048a5828f003e1f5c3b083ed284227d41028203055645542f2827a85a71ce47fa877d073617bc16989011d122a621cdd49704f50b4e1558a8a84230a4c06f829501ba025c300827700724f5460980850106003c3238bad0422507c14787d707da0b2656586a1265e28a456442118c8e1c04145836723c61ce401291ef0efa504c3e3420ba282164412482d2840732dc5eb8ef903623dea06fc0df071a1cb43928737052a037404b86010c321adc7ef926b0c3a080c9ce912f0ac64c14791843126f622e4409800f0eb61af435688d907da194c2e382c9030626cc263839b247611949df420381be180430c872d0e4a3f7c13b9299001e2a14302842b0846237a06fc29501be082c10883490405037e30c872d0e4a1cdc06e80970c02037c24a8531092222e400783ed0ec620fc30e883b150a171c7df483b8c021d8c14a8813107600e2409d39d1e462ada3b1c7631dd9037e30c860101be1d8c92984ca81bf158c957800f107e0374300853b098e133c5428aa719ae11549bd92cf161103760ca829301ba03841c78229052a559c14380390d3a08649b940dd8452180472980df01ba186c68e88b50b26559c13d8afd0716031a06fc6011ca60a54149881e81bb0a54114860101ba0a4c7db40dd91de0eb413b82950452025c30084cf098e037c4c68813003e03740578293001e2dec6c992f3083210c47738426902723bc92e8039052a08a430082930d3a0a3c409811d2b7123be3008013007e360c14740df8452006406f816b11dd263614982950452180429c8b7a812f18042d380970c351a46a49817a812f263413b85a70c021ca458e85910d224bc404b86050856133a58ec7290e42572a4c6c98d0c022c743908729052a080c2a992f10d152c7658e898d8526169c300829504062fcc13d900119162d7c39887210e5206541d581eb011e06a49bd8ceb1a3e57ec707952f1319347e21192b5242533ae54486a09917169c640c6011bf2186a5f9c5a70c02003cac38df907551ab630c86ad15092876810800e90531f5c6574535a4d2003a270d3b528891186a0184e10b16571c2308d1f02450e4620e8d8880973dfc7cc804b1f5e0e441ee8f9f0a6a0f8c70d95d31f4a102c2048eb128563eb21c8c04b1f5e14d47bf8f991e8a00ec2cf900304761f843c687e710521f7c3c486cb0722) (q (ReplayFast.packedGroup 6 0x185430b804b16ba3e2c0fa840117050cde7a98f811e6e00743f3879f1d4a0a6470b80f7066e45e420e8f828d5b3e0c94983df01111a8e09e8f810c16385c232846d0ece3e1a348cc4125e50e261c487dc8c8f0a141b182090ff1189e7c6843a8c4b01d446140a7814e267c4c14621897e0cfa303c5630f1d0156104819900a918162b18493098e362421183910ac6124c25684b3079a18149bc860711fa1c8c29c85a709f5181e249875d0e6235b2302c72b1aed164e2d3862911f914ce07b81bc891b1234367451b81ee248a27cc2fd0e26280a26dcd43066d1176256845c897303dc05f44ab9ad20e446b1445d88fe117400f95ac887f11e421f44a9952629d224fc49f036a06cc782449f9e1a43c222ac11519e1112e32b91e6889306d40d88f2c887f166c0898657193510562488f8888030f8c9418f80873b0e74a54429d8c420a7216cc401082a155400786e524d245b4345801305b1105620081e70c22168420a9269075e4abc8b6801305b210fc1f689f71ef2080a21fd21b0d15105620086110b42105414a8d39011240f44478ed10876366c2078c02882b100420a934f01111056308870f0b4240f47da803b0b7617b42c886bd11b6194c8238a49220d10060f38097053249a400780c90c2216ec2d085ed11b6342c55e439b8d7a19f20efc56303be0e6a1d8c63b285101660838058874b2cfc89843a1820e014a005d3cb001646b21cdc7351031014e0299346871f2fb46a74053827a014a1c6c59711b90e2e1c5938483131d740c4413183fe04c206ec51301b90c4e3af8312866b0e8419a438181ce54021b4cc5f1d010d7e056840086071d7469d43018c2a164a04bc017012d0b4e12c85870afa2dac12942c7a44209ea151c36d120d022e1c6808a844b26dc13d42218c32490a10fc38d24e10876021891e842f0e3c8fe421589fa28e2106c899260107d689e827a83874a0c29941bba862252a0c6d41320550626334835e830f161c3584131841e12e2044c187166202f4098808913722a8409280b30196283410e818d12ee2af440581bb0f92212c8c5842b1655061e04480bd0262061c09280c3002e1df437f85270e7610ac6d38c830c0e466a0c3c125019626e4506821d0166005c59a8b390ede4e245878097131502f609880891372005c59a8b330eee02f459c8195141a061c37f8189161e2af45aa880b04422cb42958879265e55fa0e0c80b157906260448017030e04c4add929d017a2ce40ca8a0d13722ccc1128b350eee146494488870f7e06241638125048e45920c4cabd15ee4bac7f9852b1659061e0448017017a2ce40ca8abd10162834598818d16662cd43bb813111ae02cc09240bd811204c405e80cb024902f655e80891372005c5998a0d2a222cdc28d880b0e1e55a41128b350eee2a8431093a51d0e1ffc923928b176e221c05e80b703ea061c3a18189165904c6044801702620e0459c837b161e1bdc59a876f157a4a74065813706da2a8431089b9038249f40e1842b16561534106851d165a130c59b8b830e2e231c25e93a90d462cba106c6f70e3653ac46688d11662219442992fb07d613d421e84852a9a2cb20e1c13107022ce41bd8b0f0dee0db44dc8e19166507060448017166a04c41c08b3906f62c3c37b876f06da26e455084fd0e362344445885303820e9459941c1885614a4a77413186da02244dc8017166a283410e813116720df455e8b0f1016062c0e0934d0f92472c44291eb1666070c39a85310a4e2cb40478b3109b6012c597867509822cda0e1c77d109628340c58089137208745508389002e4a742158b2b0a9a036c0e192fb0f2e1bfc1f5816109f2375459784af098201bc10641c1941a04c459c837d161e062c0e08519166507060448abd101626e4506821d15420e24215851f16562cb42a680db098612f4997932d165d04c650685230112005c59a876f0e1e26e4506821d06da2a843108abd101604c4a70871d0e362cb45c1874309862ccc9d28e870ffe491c44380bd016e07d40c381898f7e21b447a84bf0d222cbc60e84aa82632af404489b9043a005c59a8aa111ea4a7412e80f1119a23443df888b0fa2214c8f58189269a04c40e08b3303ea02f42158b2b24f21e2c0bd4137a3ca4b4a092c017012e0a6206fc017001e164c3738ff709860ec2044d4c31542022459b86171672037c5068137024a10a459893b1165504de59994bd1579037e0448b372986185c59c8957042a2cc40928b3301be089c09b4215a986185c59c8089166e2a844ab86f50a16085459584291666089c22480892986185c5c142158a161bd48c5884d11262c8457841c39f622cc209bcaf706062af2091cf69258e2c3a044c1231672022459984c3098204944dc8b2d165e2cc428e843f026e070caa68abc83871bd4430886510d221cc46684a90e7a1c5209bc67715790226a618123167202242f594fb0efe255c1138517026e2cc437a91e91b4219bc3788321067226e457b8abd05fa4b9209bc957044e048c59c8b05110a211c28b8557038604dc50680bb2c02104c58783eb2379070e28b86f30e16531c945413792ae530c113812316722c14441884b29f61dfc550813707d64bec595862b02af04f40d4413792ae530c113812316722c14443886d0aae183c30a94fb0efe4ab46ae852d087a04dc7ef81a90862) (ReplayFast.packedGroup 6 0x48d478540ff80ea03fc96d817a8ef70a9c46c83308d7f4f9c7fe41ef84ba025c13b80170b4249a414b80c30196032400785bb0e32541c35e877b137e1afc37186cf0d22556c329870f05b2342c9ee81ef21951dee00b85bb2a0e003c76d8c410d9d1afe00b85bb2a0e1c64934800f052e0324065864f0b42171c37186cf0dd21874aad908b1a162bfc27e85630c72491c8cc463589ea10844e645eb95822d3c5a28b471626205457c432f95560cbc46a45d782c617aca7342fd82c20bf20c0c0750446221c44487bf0f5a06040fc80fe834b08a48f281070349149e04b92a4821b372401f804302191166551832f865e149c508808f0f6a26f400b8b4b169a14dc59685cf0bae2be41208a5f068a00e422c4527865e2d3429b80e1002e2d2c560956704ee2cb435f81950b9e1a5c5a7867321ad0cbe070801716962b044de852716921ddc59693f1110a224c1978a110196559c114916900d200e404180850ef62c4c0ca8dc9270227e45a789e909fa056437b94db24120bdc89a432f937a005c5a5877727e2221c3df93b715f20cbc1208a5e865f01e41978aae81030dbc04045278ac608b400b92af012e57cc00792a50c6a236c97982771002149c92741ed878e01440f648278ad2209a493c6c31ff51f4e3e989271eb611a402549779fbe0b82340c6810b2a167480a8ec51e862ef48084961a01e06cc79f494b9bee252c02582e700f5252e1749470924f1f4c235847720ed04f6099807c80ab04f402a4461827a11822c9c13d0b25248e09e8e068ecf04f43b3491f827a4a6a407c13d101d245e09e9592920f04f455a48c9827a2322481c13d20391a2e09e868a920304f47a447c3827a1f0a47ec13d1499064e09e8192901304f440448fb827a2ea2477c13d1a5d16f609e85bc862304f418848dd827a3a9a46bc13d19690c5e09e831691a304f455348cd827a2e8a461c13d177d182609e8608918304f47b240c7827a031a45dc13d16ed0f3e09e83ce917304f45a941a5827a069210ec13d0439227e09e90da839304f40e44899827a28d216bc13d05ad083609e820c858f04f41634879827a3cc2430c13d189d180e09e8602839704f40e54131827a04c2429c13d16cd1b3609e86cc909f04f44b046e1827a1b82426c13d14a5212e09e89ac824304f4090442f827a10ba41fc13d1f2d20ee09e8f10906b04f4580469b827a1a6a413c13d1a2d209609e92a8902704f48bf480b827a4d823ffc13d26191fe609e8e108fbb04f468c47d1827a33023e6c13d17911f2609e8db680cb04f4032479f827a2ca2001c13d00051e2e09e88fa8ed304f447e4761827a2302050c13d01411d7609e883e8eab04f43b44753827a1d8239ec13d0ea51b4609e86d08bef04f42fb4735827a20d22a9c13d0aa5154609e85508a9f04f42a7448b827a122a1f9c13d07e51cae09e914c87df04f41f742b1827a0ac210cc13d04311c8e09e8f9c8bdb16842dc85ec87a304f41e8471d8f6a0a8c1c1807c8bdb04f42f6870710490ee623a83b88ceb19d4025464385ea012a20dc20f295d0bf630f929f0836213c44f886d2966190a07fc22301fd0b9609e8d7101de209a171c2e300f60bf47b38e0907c63db2171c2e305ca012a38ac6550cae3ba4853840b212d1b966ca85d88d9f04f441243bb8eae0eea1d2c13d07491a3e009801f0d1d1afe0708fe72acd199630786150c5a0a1495f8209048a16445c3866527b11aee09e94fb0bd61dfc31686f10bee091490741a9827a1854a7d862d0efe06a4122918e8d630cfc356c13d1f511a8e29684c68a4f18c497882970df1116603c8e0a877b498438b4255883a331202fc11d061e455c1de82cf0b0e006402f825512064afa1dcc47300950cde1ef957682bb17fc21595e717b213a203ec07d1c1a4f547c083b9066e3e2420784091d4a3e14083940f02ba4aec21d4337827a0ee419b870f00fa38349ea8f810e621c94396804b14ae18647b884590aa61d4c5538f3725921af412e803b0ca63fea22cc07d1c1a4f5419b8a571ee21cc40258f8b0d863d4c1368f8108b238947c185b307ba0fb470e8f3688b304f403e8e0d27aa0cdc52b8a850e623dc40258f8b0d862b9c30886190e5a1c9441f8fdf21f2153c2e186ba85970b2c20f852708610ee630b833780fa38349ea8f811ea60cdc7c4840f08123a947c2803d052a17fc4408459020e27244008f831f160f7404443379e6e0ee419b44158bfe20021dcc07d04ee383219bc07d1c1a3e2c19b863b1a3a1064a158f5304c601f470693d51f02385c80295a91f06012c1ee86a2866f3e2c03e8e0d27aa3e047a990391f060cdc1c88e16866f01f47068059827a016203ec07d0b520eac20a807d24d20a642d48337273618ec3008f371d4a10347c2880128ea3e2c5d88f82866f01f42d483ab07723e246fc83368773185c03e9269024a16a472283aa866f185c03e9269024a3a942068f8508761cec141407d9ea601f41308f3680fb04f47c08f531e6e00743ef87eb066e0a547a383b9002e1ab47c288bd053602241f183df1f163e0c2d0807c8d5b3d4c5ec88810d5910069498088877304f414a8f471ea63cdc00e87df0f1210047c183df00a21ac47c28bd9285a116420b83c71f161684327871907711ac63f588bd05360222200c29500d249bc4408f8508123e24a1486050c9e))) (q (ReplayFast.packedGroup 6 0xe3c328864b0ac6152c2a3843116a20ec64a6837989ca1c1c2718378871f158c5ce8ba5097e26ea1bcc5c51111097e02f81f3016a11b4610846904be003c3278d9106f20a4c64e8cc7006620843ef882d2b4a35fc45282ff05d2318c1c78d1486f302d40f9805f08da097c2348d59193a11b4007864f1b22165431d8a57184215342a485470b92098c17d87df0fc22294416878d1afe02541fc85710bb219c42b18af284bf017c05a81f308da11a461084651a6e10441bc80bb193a049412f88410fc61fdc1d882ba86f302d40f9805f08da327405a81f300be11b469b8465184211a42088d5905e2151c42087e510360de41bb870f068e158c4bf441189fa1d1c3a0836d05261cdc64e8cc70066097c42087df105a56946bf84110bfe1d9c42488011b0a233c6c886550e36249a234c1f3016a017c2368c2108ca362c23b846918c6361408f851d0a3e10346bf820d001e34dc64e825f05ea21043f2881b06f235641498cc70126241407880f7103a2f52455c7e9193a21062ce825f1ea911b62398841186e11cc2368dc711aa047c232840b1b7622ac106c64b0ca20832455c40b1b7621f46d4811f001e352c26d8d6717dd136e13580f709b6260243ec4ad04a92106236846510fa30c42b18767185a0e8c4558c0d2b4a210441788ff184e50144c08c3d116b09dc5d948ab8a92152c2a380970c0222aa43ec46d08f2119443e88b50746102c4bd8cd30ece33424bdc09712f636e4141937b0ac613942a8c551087525ee04b86010a92152c2a38563115710ec3138b7f16fa185432884e3129921f6236847908ca21f445588b58e6e102c4bd8767116a31ca4bdc73718de22d60ee93e4915735943b3840b1ac521f613e836d053120361ee88ab07734694a02405f877207cc02f80b48b930bec8148c291841017e2a685490a8e3044644805f1a0210342078cf719da17fc9ea94750b524abc1d78bc719e6119462988a703661f7c3f3878910fa0f1c2928d070e1e200202fcc11265233b42058cf70bfe017c17f880d18a5017e9948ced1822102c67b805f2852193c683863b0fc21e342ce88a519ca1b0c133856b0bb20e8c2e448a58bfe15342a585470602003c3258651114a2534575842915b922962a4854728fe13942148aee871f1944325830f071d203617d82f505d233a46728cdf0602003c08e83031019017e9948ced0b3a3d5461488a704ba0bd41748c5319ca017c66f480d8c9619444bb43b983e60ee405a46cb8d962f041388cb88d97099c1328bf48773005c608812519120ee467b85ff0d96003c6768ce505ea103c680873727de22d48008d070d86343466c8cf28d9717fcaf3801701e24f542d49475100e2f1c9698cf30e5e1cdc393907f1a0e45b42a99291002613a481d8d028773102c2068ced265234020f9c0b5052a0a5c0f98cc3191233a41dc8107178e00b445287df0f1220b4ad28cf7110233cc934898119d90ee60f98c89016a0a5c67482fb052a330c1dc9269101a10ec6768d07185216843ef882d2b4a33dca07873b27dd07ce1dc82950a9607cc934800f087610d494988c526fa54c42dd86ca83e70ee414a8547020e263448381f308624a4c4bd41f3820e263448380cb052e0ee414a80b30a9a15240f98741085649a40078db114f2279c4c5873b14b24e2453e498d87720a542a685490a8e263459d8547052a0ee44c6829708621cec0f79070931b4a4c21581ef12f52356239847918ed0ee614a80b50c9e0ee46618d07101b49a414b8c8919da33a401d88a50fbe1e2441695a519ee2204679856587ba50121dcc295077210c494992690ca2193c325854b0a8e0a5c30a860f0c2e57044c58b51002e253438385c5013e02242b280cd1c56115c275899a8acb2034a9688ae877302d42a685490a9610a430b83b9171e13045cb43b98c2e183c30a829708520a54059854d03e61d042a5898b077215945138b2727122e4a2b2c017182a10a4328864f0c9612f4260894d0e0e30648988565204609ea2b2c3451b620fb452243b9818a14a40cc92bb139a047c1fb42a994ca0aa455440b5816a310c14a8cdb197e02d46218d0924d2365c1dc8bfb0b3e09842bb801d1b6a1f7c440882d2b4a370a05ac0b5197d0e4e218947f0aca1fe205ac98d1b8617fc1dc8bfb0462235466d8097280e366c6da898f1b2e0e4c05a907f1bc6193c400843b05261cea4c7c98d1b86235466d94071b6a0ee45fd859f131d23560498231131a370c1dc8bfb0726365c2cf95d313591e4623f8766872726346e183b917f600a48b792af28ea012c2328db50726014446a959b022a1e424c6c5490816365c8b792af0096119465f840d1bba55946e8959b020221646b98843052626321dcc9b304ee378c1dc8dc327aa365c65f803b052a336cad28d091d2221124d9cc430772370c9ea840b1b2d1b2e26095068773574c65f83b904ee378a1dccdb527aa365c1ee940510621e2442188230d960ee46e1840b2b4a310c14a8cda87734f546cb89b31bba103c1dc83a1188526ce9ea8d9708ca15242a585471b12158c3b3841f16fa2dfc6e8838108de133c025803f194926b66da898f8aee34224c6d5a519b526062a6854b00a20f7c1e248d784c208ea46ac4811ba115de01d854d0a96098402883df047615dc1e241898eae062418f488999ba235a40ac1e9219a) (q (ReplayFast.packedGroup 6 0x169c0568c01093615342a381f3189a197c257834b0e621c843948c3702ae10243ad8c2d1e262e2c1af856907a10d2e0568c0100be31342568c270936151c6aa93f3187a13041ee8b7483e7017c2d380ad1802126c0f98c2d0bfe09b41a587210e52468c20f87c28697017c2d380ad1802126c34d93ee84db017c2d3854d0a96151c73c85630e62192c328853917160ec45cd41f380be169c0568c01093615342a5854707d6102461b8e790ac61cc46b6864b0ca214e45c58379173502b6056846500be07cc003959b090630c20f9c7e5180e30440f98c210b3e09b461685ff00be02b4a2782631bf2200461e426d815a017c1368493186d09b60f98409184107ce056849700bd02b602f80ad187a3554371868a815b07cc61b80ad184e097c6108475027d097e810805e815b07cc61b805f015a11ac23a8c311842197c256923729ed02b60568bb303e630dc02f825f2042308212fc3e304bd02b60f98c3700be4f34610847500be4f34610854d0a8e10246168c6d083a02a405688271715097e2a68b6d0812107461641f380be07cc24e8c2083e707cc2378c31188e017a0f9c05f03e630840fb8c270e62355461e813f87ba0ee409f42558bfa0fba0fbc60500bd07ce24e805e824f15342a59598800712b420e83d51722049c2b4800282a336441f08bd48173103c6dd40b58fca568a02fc1f3017216a49dc81f727a64abc0098d030922120402f801725a605449f7405f816a07cc02f80b903ee09542d493b90bfe51d49e992af090209b407b80131a0612449c98da722de152c2a3825f0876185c4b884bf1e163374628845b128909b60d68be684bf10a425e93ef0e760a4c949937c84ab16a49dc8bb328ea309c02885ff0a9a152c9e9916f002630046038da7114e107c3ef8789279e0f2c61e85ad0c9e23bc40041f7817202d40f9916f255e11940fb8c01180e229c3ef88552b3e120461841f7817202d4957846522de07dc6378ca9114e1f7c42a959f090236e20fbc0b9016a017c95793d30b524ee420681f7035a2f9c2438bee83ef10342d4916f255e11940fb8481260a371a0fbc0950a9a1524acf885f10b21ee43f488432b4a0fe42b681f7189209847aa41f79bc2229c64b8293190902e605c80b504aa14940fb840b08ba097c6a0846d1ac5097e22e852504aa02d412f81f70816103c01a839b01720d2c1368d6f101a12ac6af434b9aa220341a5426d88ba02d412f82550a4a166c1cd82f104da1e446e5959f0caa217c42a87b9115a378433f8c7d0d7a4fb2136c45d016a097c292805f04da1b0c1c783910b921e446d145c9ab3e195442a88ad17c91176292825500be02d40fb840b081e0e6c05c81f31bae352c6dd826d0d860e3c6d49407053107de292839b04aa02e412f805f081e102c0fb8d4b192235046a884d907ba0d2e1c88d3c83ef149412a805f0816103c1cd825f016a07dc6eb8dbf197221043ef88552b3e1e446e541f78a4a095402f840b081e0a4c1b6825f016a09b4361838f03ee32a46598391194507de13686c3071e102c20780350e8e07dc3a082f510824cac3e787df0fca15e432a87eb112219f438d88c710220d2c9068cd519a6334422e8cca8a4b0e6c12a80b904be017c05a8d911a6e1b0c2928293193a331c019884126561f3c3ef85790caa34543f5920d1b0a0d1c8c84525816a017c12f8255017234dc6ac85251b1611b617885470b910e6e12a80b904be017c05a85470c9e0e6c69b846d1ab20bc42928d8b0b93158c56345258a92151c38981b7115621fc292446d8b42151464e8d8b108210343ef87e51afe215444893ef2b3e1c3c1be8d851992464468a439b80be097c32785a104aa02e405a840f081611b42a28d4b1b7632cc9f782f510821c3c393872f0fca1cf4448839a8a8b168439b89010c36136e36b86e9203511b632785490a96151c23689010ac61b5c374884f169212fc2958ba488db102c207864f0b42352c6dd93ef04ee1be44818bef0b72136c6d444698bfa1b3c5d7425584be095432784690b72541c236864f0b72541c2a4854b0a8e172425f8ba50a8a2e422e4c64f0a9a15242a38b9d1716151621185ec88d307cc12f82550c9e3084234815b08db152c26184c1168911a6613854b0a8e11b42a2846916f9151632785a1097e525a236c54716ea11a61ef88b484ab07cc05c8c1b1842017c61e826d04aa17fc3008c2d181a569442287e9003a301a12ac0b503e6097c61080b9183630f402f826d08d2095460386c305ea35843f288910c361c3c33e44698d860e3c613857d180e545c99583e30caa2ecca008c3084ab07cc6108c3d0172306c02f826d016a1b0c1c78c2704be1854307864b0ca235ec2348c370812095461644698a92152c2a385631b122eac1d88ba6871f0f74583940484ab153420e8255086212f45c640b984be017c0f980b5001e18ec00b838f0c9e02e46108c37187a102461684691766301c81c8545184d11a62a6902f2ba6309a05cc0170a9a151c2348d911b1616542068d7f017205e45ea80f707c235e420e825512de12f44b640b99b2218ec23680f701722f5464e826328b21f7c3f087890f1a50142ed8d790b5a4012236c0170a9a151c4b5842912cd11a6207840b1bae36ec20884d9196510461ee83e31b5215145f7438f801e183c52b830104be02d42a4854b0a8e) (ReplayFast.packedGroup 6 0x246dc8295015a334c6e595a50f261592004c003000e0014656825f1b0a33ec2cf857717ce041c96a803d076a017c2a585a70bfe38ac597400784be001c0048bd5024e20c4421825f00be197c0018295198e56946bf940f0bfe56a4275846d2b950026003825f0006041c96a803d00be120c32f80cf001215a4043844d29f2122a004c009000600f408392d5019e017c24185490a96151c5ba8b8516fa10c45bf851d0962115c6c590f703950026001803d020e4b54067805f090615242a5854700e22df45bf843b08ae0834297400780be120c0018007007a041c96a80cf0012079c6aa400980b2001c7eb8cb900be120c2a685490a96007430587df0f1220b41e283c3027e00242b8847507f200aa003c059000e017c241865f00061a6437386e31aa207cc5fa88370f421b2c2ba8c7d00864f0a02cc00700be120c32f85c70b2e16cc2b28789112a016434c86bd0dce17743658c9128962f3a02cc5650f1222542d9800700be120c32f83b5000600f40838fd7071a484431d86bd087610d49f980710eb6027c067402b800636fc2308dd6800f169c02f40058006001402294f700bd0016002805f000e318c24d80b8800f001c00280030a9a566c42b882f015a00ac6c88107078e2f52015c0ad000615346c883c7299a2f52003c0050006017c23280b9016a04542358d8b03be356413c805904da2f5441b883300561fa400381550ade08fc64e427985f23272136c5630006017c2a5805917aa4f3c6c886e326f102e6002800301720e3c42b882f04da0e845ea426d80be15342a58051279e0f2c6c885ad1a6102e60968d15023a000c74780b58006017c1d98c62800b0014233846f08ca02d41c78857105e02e205ac0b5130220dc3f4826d04f2454c62442798006010c0ed931f1a4909b6001826d03b6017c6eb8d250b464d62136c05f18fa348c63b40b584f2000c05a8003020e1134136427980062eec0ed8bee816b016463b4005800a208c3c488552b3602e2002c05f0a92152c05a959b08861104002810f0ade194c1d483dd07be09e45dd8dbd17e909e613680ad18f909b6344805e816b215c41780b50173159402f80b91ab604fe00183a118f902e64c080ad17ea0f740f940b590ae20bc4c0813f016a02b45fa40b5827e217c3f48003020e02b4aa78cb91aa200e42cf825d0c7902b66a2805e800709e42b180ad016a103c001826d016a31dc19680b91b5204fc13b8dd6817309e42b380b900be107402e8c331a264a1478487f90bee12f45c486ff0d250cb65f78cb304da31dc05a859f06ba0cb46a582650c790d761368c77000602e405a87df0f1221544c0959b1b5221f46e3432d80be1b9c8a98dd70b4654d2001c0b506ba11d42378dc7000636a41968dd707ba501441b87e9015a32cc6e68d00865b02d41ae847508de371c196805e86bb09b405a80ad081e31da001c00301710cb632f8465290d02e605c856304f302d42a4854707222dfc1d185490a8e0e445ce85490a8e0e445bf80b5015a103c1ae85490a8e15341c88b95083a02d402f84930a92151c2a58ba500be1f6c5858da907ba0f7c6eb8bef097e09e45d589d7065a352a1aec39106ba02e21c8c3b90722017c398881887730e4405a80ad0a8e0ee400b845b07f61044510445b815a005c05a854712d6104620780b90822193c6eb43fb817602b21dcc391016a017c2a384310772288405c83a307f628ac6fc9586877310c41dc80b5015a017c20780b91ad20fec8d843b984da02b40d881b718ed0e462a3826d0722017c0f4873307721e2c2d3854b18c21a5425f8b50877310ec5da927c8723017c398951900be169c21880b50a5a0ee473c86510f1618ac22d83b086bb02d402f85490a8e2dfc1d195c284db123c2188391091e09b405c805f016a1cc46bb8543093a0ee42d38c4709f60f341ae449d84da017c24e84a1017112762a48547091e2e7405a83a316fd02e605a80ad081602e2247c26d016a02b4205840f0ac636ea1afc071011d09b602f849b00be17fc23685a704da0d7c32f9225091e13ac276894d083e18a4aa2955b00260654739435f80be17fc1af846d8b4e1ca4328861a86bf02d402f826d093a107c1af83b90bfe169c236872112990ee62a5854707722df2236c05f0bfe169c236449d8bfe169c8d1846d8d36186a1afc5ff00be169c21495870efa1c840f5815684db158c02f84a11b12107c05a85ff04da0e8c1af43b98a96151c1d18b9a8723126c02f40b580be408402f80b51b22168c1dc864f07210ee6056846d0772362a05ac46d015a127425180b4895700a425c44a39b16001c02f849b0906318c2438d84893b017c2d3846d1b1602b424e915b0e661ca4390840d1afe17fc3e1841f1225127602f86170d35121e235959a88db017c2d3873108da1064a4c955b08b717f422d446d80be1e2c39885a718f111761c08c5a88b71cc424987692b890e4e20e805d0725100e29481990456078a1dcc40d1afd0e6e17c8cbc872317fc9f794990e421ca42a995e52b52468c20f87dc83e750140938bf4815b017c0568c0103e6128c610438f8cb2045c0aa435f80be15242a38b7f0d9213943b441f380be02b4600849b03e60d2e34d915a83e707cc02f85a7015a300424d87310e421ca461b840908ce30b461885ff2bca31344a68633080606545cc41f380be))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c30e85c7002e18bc20f863708461cd448f821b0b42025c30d921704f202f414086a109fa15143d98ec8850309e416386ef0c6e02f4140801704ee1a44329862f0b42186c38780e3083e4b4c04b80b10b6a2a9412e939d0e6a086c21186bd044218742e382bd1db6009c0928545121e3fec2238f1b081e278215ec0171fc909e600b862f0b42186c13b92d3012e485c071841f016218dc110885d0a8a316a086c08f04520432110c01717720b1c13c827725024b4c00b85a50b6a1d4430e875f260a45ac93e8eeb18b2406c04b861b05325354110921706da0af42e3801706ba0d8ca418a2f0ab622148e58017142e2d6c2c689c286c728545ac8b17138214348df881701010d762e38ac7002e3eca163c5b5058e0cb600b81ef15490b1e116842b0b6a09dc00b924f2a4d0a0600b8bb884f3107c218426d8ac636249fd83790a71097e3788d930d5e573202bc057084d09560ab8707109508fe40984ce809303340244037806e31d43f387b70fbe215417f9451116e143c8c94239a616246c1068c750fbe215411981150caa2c342224233a0e603dc792420d9d8603dc7e041f7924a1464291897883e712ec212841a83e30bcc32140a1848203340628247227e497405041e5838e07443e68b1e83bf29044f1836f14a9076e2b4822e8397004c5ee416b84f6016c746400380060e2207ac00301e90556001879682a3000c3e5413f995e2c42093c81d04f5043e3e6948f290a27e40548c0e81d331ec18789a6819f08cc60f40ad89124922015c02b0b4e4a0c01586e7015a193c015829520021f4414b8b5d019e00e4327837506fd033e01580ad0072183c05c878b0b261bcc2d39253052a2d7414b87d10c9e4004325866f0efe4e3463c869b03ca130c10d80c113de2a246d095fb159903063f68a5a81731f4405ac49b0d3502b6327802b002e1b9ca9840a5923a04a45678edf157a195c4ad8deb22b211e418291e6813f12fc724405f9b261dfc13d883a80b30ce4170402b8c2a183c3bf864f1af605e400b877f052a193c01584310982362414b86d9098615a45ec864b0c2e49a435e80590536028c94a80e9013e029402f9552814b0824a638ddf06c602946cc405f8412028c02f863505023664066931f1846531c05687ef08122822056cadb0a3a2b4204fc0b3013638c445782fb013e1c4c4d5894715c203e4576409f85f61bac4c485cb117a383c3f5804326064c7c3ef8c2903e101663bf86150c1e193c6bd802b086213046c482970db2130c2b492690c96185c35e80590672027c044809b1c6222bc17d9314813f37643d5803d00bf227c22f87231b32148202cc0170efe1854307864f1af600ac21884c11b120a5c36c84c30ad22f64325861724d21af419d830f00be37643d580590a421b546cc872280bf02246908b1a80b3376401ec35b165900ae3278295252600ac5e6803c80570a549498417002e1854307877f0c9e35ec32582970c2e027c02f820901d6021c056802b00b20222056cdd9112e2af4a638ddf06120d8c052c0cd195d017e325809f0c2a183c3bf864f1af6494c0ab84272baa017a015c2952526192c35686f324d20f4c14b805f0112026c01586ea80bf192c04f829508521ab400b86150c1e494c9348a570efe109c30184eb2376017c2638f0b1c564d2c021871c80bf49a465081a0805738c445782fb0852105c00b8a570d7a0c84104820108422c6c5668ac704ba0ce416387130e22156411c85871312220c3ef87e70fca00ac04e85f910e620b43db8891074e0e8c1fc961701ae06ac26e40598c961ab4379926907a60a5c14a8a570d7a02cc27e81db0ac6362420b8059013657ec71888af0dd6383c01b88a70fbe1f9c3f2882d0f6e224406b8acd158e1c442ac8883110a21cc42394cf082606ac04e85f909ba0fe202cc2951b124a4c01ec1f51c6500ae88585990c76483c2d685d911361fa48a9944f1cfe474c7ca40078b4617dc2c840058cbe2dc2001c0ad000a000c02f802b000e4e7c6bc4007800a00ac6518daf000e000c1f1805918d2010c0ed8da9260600f202cc059000a00ac6518daf000e017c05c8da3090602946d4847517860be461287331abd029602f84830cbe01643738bc480b300140158daf000e000c02f80591b52124c0ed80c080b300140158d3d1b5e001c1f18ca300b231a423a84d480b30014015805f00b2120c0018c4d016a10246ce80a500110166002802b1b5e001c1f18ca3007b368c233803c805700ac003806900060a5413d8b5c8057001c02f80590dce097c6c88c9d03ee397c6c58c63019e3614243802b10bd01660fb80591bae000c20488811b7d016602f8e5f03ee1b9c00380cf021e02e463b846700b1043e00383e318e632b46e3847509b233ea067c05f090612b42654007819e001c0028bdb03ee2fbc001840911022f82067c0050006017c06793c1179a35e2067c00300be4e7c5ea40c198d202e46238da2817311bc94788ca816b047c021927b038a073c06091d102d627e202cc05f0a92152c465882310aa110c1c7810f18ae0c3c8a8403d8b2e00bc1d4882b00571fa48a9401d803a3104015401d9a3a0072015c68b0e420fba00ecc410b46541c12a85908013047c1fb92c2800b02b4002800700120f741ef8bf48013097c0a840078006041ca66400584be001400180071b0a) (ReplayFast.packedGroup 6 0x2c8b7802327aa013c75484d31bce167432a912f255e119475088d70fbe2154026404f87d60e4a011d4750016003401190210b521ff40d6865522de4abc232840d1eb237343ef87e710aa1e941498f4b012612ac286804d8db2129c2204023822245bca3a840d1f45003600585a90ffa004c8b793d5225e4abc2328111013240840068023009a013c2ce82fb2b621c4c0ec88b328a21fa48148de704d23aba027c04b0892045417c81450dba1f94027806d02020e6c2688d03224901b670082691e5d013e17c93a2809b40848b7811127aa002c04c800d00464abc03e804d1e0e1034a3a90ea809b1194088803704ba39dc36c84bf0689008e02680231d721034a3a8fea809b3b1c20694752019008e89780231d3e1034a3a8f3c804707642ca8ec5081a51d4805400d8b521ff400992af08ca37f40068ec31fda3d0480b8de1022a19543d888550045003600689fd05f20bec025400da25e0ed4006807d270e43cc878811518ea514432a859d0fbe1f949e58855112222dc22280d70dea4e64360924d10d50036006804b225a3cb408a819a801b44bc1da859d009a04540068dad0dba3cac3f291a6809b19548978ead1f5640a4134932b0fca1f8ca28803b10361fdc387804d06ee0d1c14c860127360a3c31d8f5d12360a6c15b404da8a21c3c75690290fc61fdc3ef87eb0b3a0dcc6478f6b009a3d3413f829b1a2101369cd863b040a246c15d4023888a129c36c400d8caa0e5c08a91931bc206ac0a1849f035e30d475f8171234e1f7c42a93bf116e111426893991a0621c478f804d02a1002e95784650b521ff49ea811122de0264810809d2252403c8938dfd1f4e165417f95a10fce1edc00581e9001a43b2005c099013a3c948b78fa7204244a480782ff255e11949ea85a90ffa37f408891272b421f9c3db804f0f4a09a42ca8dc5225e51d41d08423223608cc8398395012a002c255817302e204bc011804d00da05540a885c50db2220c43d84f3096612f42ad8b7f0bbe4a345c2400d9e4a06c46d68141001a0cf403a89f6813b026481082eb1e523b049ea8dfb02223c9c8b78eab2b421f9c3db826905fe16542d487fd002a4abc23294750742108c04e81a703d23fbc29e8141022605d40ca8ee91dee0c0c18985010ace055a04ec3a1082e0bac04c94751e3a40847948ec127aa37ec0888f2722de3aacad087e511221f9c3db87df105a0bfc2ca85a90ffa00549578465036a0e4428685230d0233242bc86531dd20fe404e8d531d950e46134853d0282044c0ba82931dd23bdc9378d10836b3ca47608dfb1e4e3aacad087e511221f9c3db87df105a09a417f859508ca3c0438981b50d02332429e85790ca63ba400683f909a206d474284f905aa53a447342eba2de4f548978111013210341c894751f4206cc957846527aa45bc04c902128ea3a2c8038fa1223e319483582eb0b3203dc1d4c53d001a24121c8d47522390bae12e826904e2404c79f89611fc245648eb83051fa20bac225411187224a4204cc4ad09020442026c04d01321eba1d0cbf908610e4ea3a8ea8872316942dc916d1a52004425f93c6871f0bd46cf4389852e4b4a19bc5a104f50b0e38486ce857b4ecc161426b807e0af211ec2630b321b9201dc38900764ca47b9403b9ea23cd42cf823d1d4609ac70580f70076102c19b8f772ba63dd211ec26b1e6a0e3c7be823d0c763d4413d9039052a2d747ba423d9e6a09ac705838f1efa09a41f1859f1ea209ec14a82af01e20424081823d066e0484aef8f74871f193c1c484fd2a1610ec0f788d087130e247518f7b071e3cd41c48ea31ea20e4c7be8dcd0fbe1e247bd93d3002610341c88f7687270e247518f7b0c9e0e4c9e98013081a3ddc2ff8da7100e107c2dd88ee87270e24751838f1ef50e461358e0b28ea369ca0b8f74871f103c7b94389a4d23dcc7bd826b1c163d442048f7711022f647ba83df052a10021aac72902ad09ae9ea8f7304ee3df41358039020e3d4412e8ea3081e102c7bd8f7707263dd41ee8f350ba6182c35e84652a16133a135c08d04d609dc9ea843b1ee654c41aa8ea284d74f547b982770c2a183c96a808d2a623a8c207840b1ef63ddc328864b1b4e5754214876302ad098610484f0807709841358f34805f00d4017803b1bd10d761ae81f118b90d767118ce71c0504d61ae8135130906267498998819f033c1c483210312194430a864b22aa086e12488b08313193c1c4832104f6192c307861506420e2400b864f2a62086c214822b0f06033c96a91550482091c7ef89e5268e06242b18c5084371334067c0cf0642193c3bf85810b161e2c6bd40cf8efe193c0ca83210c96483c2be85850d5635ec0ab80cf092609b2067c32107121dfc327864b241e1aac0ab86f30afa16146bd866f032a4e341c7802b034e07a40f1836d019e086c12491990722327c5818325138d0e46582877107790e3e190864f0712005c093438986621dfc01c83210c9e005c0ca86150c1e35ec8108877054e2a244ad869b25c6126c1278e0f16360bcc718437f8b8229aa06ac161044601d406a437989d620221b1c7f30d9d0aa6929875c82770aa44af4135826a04ec4d1435d826a04e44fb432d8072393215ec11d23a90a0643c8c7f0dd2520213cc0bd0b6a0cb205ec5b5002e541c16384310dde09dc9ce92d30442)) (q (ReplayFast.packedGroup 6 0x16bc15c42179cbe02f2106c04712a907261068e2e82ef0b7c75a40bd807e02d413d8151007e02d413d864f002216ec12d804302ee4a4c21c80bd0a4d05de05a803f04f617a400885bb04b6085c327939a81c308f448740b58676004407082590b0e455c8ac9559054e00fc6d880170c2e011c02187ed125e290c05a814081c3011c007803f00220384afe82af04b20bac2be85870b8616fc0d88bfe81c300440bb80e1012e0b4a0bbc33b054e00fc0448043024a018402381c90fda477405e85a10dae05dc2ef93ee8393004cb088177811e010c02384950d41018601f80470086004c0088bf1032a05dc16a8125273a4b4c0868583123e08a40ee8089001e2304153832f20e21fb41ea8061095a0bc20bbc1c902ee011c0078013002200fc021801504f616ec12083372a0e1abc12b82818532316c3008197231e082c1b34257802600445f894e726c606542f0879d06da2edc9138781109d07260bb8195007e011c0218125273a0dec007833704f6525c93b88d882ef0654009801117e200fc023804302ee4e749698583123e08a404482ab001e56340e4885316c10726008825718c105de023800f002600445f8832f032a2384afe867711a60abc01f8047008600540bb81c90d2e35ac35e8d311b621fb47188df505da0b6c49688af00ea0dec9368e551cba174c72b41c9807e011c5b090cb0d7e084c176838f2af230e20bbc01300222fc4197819511c257f433b82af11a6231401f8047002a04b4ac6926f0db203b431b828502da46740e4926d10f20a0463f866b1a562de457a876b0ace0f8c4f7817708f90b560ca801300222fc401f804705aa0cec15782a711c257f4197867722b20bba178cd6b16f10bbe3f68c9321950b5616a8195007e011c0218299001e17ba16ac047001e0a4c16a42ebaab245645b042d5802200fc13d85bb269e096a10bc289042d050e35785e907e5038e20f8254806b00d4071802f004e0eb2071c035005e1264165402f805e329c71380291d7500d601a844d006a0bac16580e30c9e139c21d40e3824e00e201ad3d505d60b2c013801704ee038c08580390856020c16c80970f3e0864032819524ba2fc46c082990286281c20c83fd03ba0dec16a803505de140476e8f0f1e563c5c1ee816485df52ac767838f02ca0e9c75d4035806600d47fc8ffd1f963f6c16f850085d7474c16542e7811223e481a8ad285b3023c1148dc8859744bc19a93d5057b3a5c75d80311e71025600b800f01290aee6c390c4830306049c542b7a91e0222159d32903d1095e2c38256854b1dbc33982b3117e18fc3a182a4856719cc3a4874529361b1a152c8a10e2d084680d821084ff26d45929511164508e62ab855f139d06760ce850300ea29cc5388a74833b01cc03b89ca80af017402b4021833a0082119cd4504f508862d5848c840b0bd4361948883b31194931923506b506d637384972b8906c63908354835704040d591552c2a0254a1441ab8c32184404a86171c8a1cdc392872d1fbe187430b8101032a1cc495781ab19fe171c04787b500fa05c44d08ac915822af44fa94ad2a3a2b1a0d5c9010c0d0256080872d0e4a1cc408880950e4a1cb408880170202065439b873109fa184430c8a8503561d7430e926b22aa09040378a3715921e642b18b628223168413c811083571adc8aa416598aa0222080c7370e62040439681650ac61e3c24a83ed1579059639687250aa6168469481010e6e1b3c32482d882031cb439281650356168408041ab8c32185c0b28d89260a158c21d81ab012e1d7c16584230eb6133455b87ed02ce081ca158d81007106ae3ae843b02ca133c26684b70a56124425987ed07ca56bc1a4416582ca158c0d541658362079c0478164836314c439286cf035f09e431341ab8e5a1cc49798bad19fe53f4b098d570a5612440d586d90fd906aeb03843b07ca042c45d41a5a3ca0414083881f0349066e9498430830f1a5ca71804a82e70c841c7961e82e30bc4177804a828b0a943af824d063e07fc0a2401d803a5204342841882cb1ed401d41518c9e056a0a2c1651dfd050e15986d88283050418580f71dc60ba475b41419686388a097c64f2369044e0e381d113f1044636781018aa634a206bd58f1255027670f8e4f0f9e38f204cc0991882193c04e84692815027604c85bb259102662d283ab0c9e161ca4086a908320fcc11084c30c4d00de77c8ef71dfa00dc75b4095866233fc153406d9eba41ec83c8fc120e616546be404f861e305a011d4e713be4d8c9998674801b00342868a24801b287c5c0400ba4d24ca42d492af0ffa0044006804f004616a43fe8011204245bc95793d5001a002c08883a1013237f436c804f00da10a423284bf0966406c036801706da0f34315920f11fa153c0c386f3012a247411c836912b9025600b83690d0e2b32005c5a90ffa0044006800b009f1cbc39385bd096630cc2ef400b8db216a43fe8011009e01b40058013255e45bc81084b3097a02541e683a0812b0f5c907862b0a9e061c12a850109de1034864406d9a3a186c1ec84b32035013e2d487fd00224abc011c6511a3a0f6425e84bf0f09002e810916f0046012c006800b27aa4abc08884650db25634253804d04f60a4c94989bf1a220c1403d82e70579008e006800b255e1194011803704ba01361498b5c8047) (q (ReplayFast.packedGroup 6 0x10d2112c64f1cf908363b48e7c840f1944ae541e58bee56a20bbd4ab071e05dc76341df88e211520d7ccf9004220a206bc0d7127a290a0cdca310e3e28b20c6c0cd190e073c6e4410d85c252ea077c3e109a902e633c84fe808f005c33c8906807f00fc291851f169d00fe50d851d1421009e99a918708090086010805f007e011c0218015002600440078301002e009c1a2833f0c9e523c1248281038e074410f842903c9009e023805f001e295c1808021011e013402380430026125401384292a51009e24a848508ca013401f80470086004c26684310c9e105c013885d18165844203905c804f28fc4ad93972c220f3427940218172017c026803f008e010c01380130d7a295c37780ef24d6023c9938fe910a2130c0868ae5147e256c0d793971c5258443e78021269254941f19036821b214435e810d04ba0d6436c8c0b0cf504361908b57025237b4207902681df017c023800f002600445f880ef098210a46d393fb009a011c021885c81df004c0088bf1007e010c023805f0172003c377801714ae013400a84c7021a0634a3481c706f607440cd833b02da27e493980ee833718ec35e81f5086e256c76987ab0a2254942398b2c831b003c08684c70dde183c18092530efe0a6462d819b067208940fa818d23760f0440a419b898e0cec0cd89eb078256d4314419b90ba58446d388b919b90436007860f0602494c3bf8a570c5a47c4136819b0676093c086419b848a043612a885c8173397c02fc05f025e017c01f85a128a6525c38c80b9032a1de40889449087502e601f945300be1c642d094972ab61b3a02fc013004e010c023803f009a02e4008819b051a256c6199611035e077c82f9059092a158c6c48605084a418408682f50d8610ec02f8aca83bf011c026803f0026256cb088043051a077c2058e4683bf011c01f804d0026256cb08804307c641ba0d7cfb91c3e0f8c7e1419b8026009c0218047007e013405c937f04f6290c02680470086066c42e8fbd05ea0bb449a890b0e6612841a5419b808e013401f8043004e005400996110bfe369c6818417083e066c7598fb91c3e3eec7e1840f03da3f0407895d5092a158c2a8419b91e60bd416d823b05da1f7c44b87890336393c71e85a708da46544bb419b8336415c1e3905e8337182c232819b20fa1ccc23681a98bee31820cdc3c720d21ccc236836081734dfc71f8fb5208a51643ef888f0f1258446d39417207d02d6a2d838f16ca3f12030c4c7099601663c08e20809b02d432780170c76018402c803f008e009c008830f01721af419c804d011248e47198b1b0b5a38c411e8e5f1d3a3cec04d83df05d2426a026c06100b202e419c86bd061e02d4325860f06021adc3288157008e193c52b863b007e010c013801300220a6c1278e5f04aa0f4c0cd8bf104da1734487823d04c608ec2d989530fbe1f8c3f082c50fd61fdc3c68293009a51f415a856b01ee37d20cdc04700c202d432883010c96004c30780590d6e093c12a80b906ca397c19c830f0c9e295c01f80430706023c471926b058a130c91d8d33124102e6030898700c2016418a80b50c1e0c0435b86510c96011c52b80170086004c05c8249241e2e1c3688c5b0706071c0e8821f13f210a40a1c1f3099902e61a28060816b0184023800e80c302d401f80470086004c05c8331017a36c40a1861500c2296c3f68e712c2249ac85e4143807e011c05a80b9017a36c41988059008600440a1806103361fb415780892be640c48b184cc83370cc4ac68c33084a38cc5ae8527257e0a4c0ef8e611259050e05e83310ca2192c52d87ed2b1a1b641e688b0817b16842f940b9816a04bc02c86af0172018404784c300b21abc05e80b981722e8205ec0bd012e10ea05ec061007e36c405a804716ba460c52d8b61148102d601f827b0c9e16ec0309507289202d401f827b0b76193c26d9506816b016401f833704f616ec32795070022004c00a8043017a335c05a829900c20e0c0d78142816b090400a8011041602d49d740bd84820a4c3008c5b0e12082c1b380b5840e236202cc03f016a016405e815104f502f619f80598336083405e8781016a1af412e803f008e010c01380150026004411c800f0c1e18ec214958d1b4e397c26184c107a6023c0b7822b00b20a6c12281a90c5a483c1678563113e194c2e6890f047a08ec2d987e50fc61f8444887f70f1a0ad42b5809b1bea157433f80f713fd0166009801100b20a3c71b84c88473066c0238c44833702f405a803f04f6193c0309448817b066c19f80bc842f23ac5488ab3047209fa0cdc0bd0dde02f405a82170336016601f89bf0086011c007877f0c2e53ec31d82990d7a097401380150026004491c953b1d1a02242d680591c6237d43758e5f28d208f404983d30136173411d8d030fce46ec27587a5070615740d387cf0956397210bc03f016a02f435e80470086009c00a80130022089410b923919de07d42be85850b5a082c37686ad0e020d5c007863b01123854718823d0b9a12541364217816a004401f8225017a011c1228217011e003c00994fb0c2a1dfc21884bf04aa3b8210bc015050a0b3c01f80b5048a0a2414d8011044a02f4190825d008e010c009812d17e2065410b80610c7653ec30a877f23e2483c14986d104aa09b438182c521fa2dcc12bc9a50fc6) (ReplayFast.packedGroup 6 0x16cc790403d811a00f202ac08d032601540e383e700ee058c04e413b8eae192c14b86170f060e0c8dd85630d7a02340bf813b0986066a0bfc1f31f9e0c9a094c64f0252185c01c80350f06084432584290ac6443cac683452402130c957808f001a068c4ad8dde825300d41158563068a130c0158ce3004207a201ac035042210ea052c1b11015027e02e85bc806b194410886270c1e0c04617808d006a49a41d783ab0ffa005419d8fdf037a027c0f993050016408424082d314b652ec06b409f84220c0401a87fd002a49a431386510c1e0cec7ef81bd068a185c617809f0f1606d204fc6bd0ca2183c3138fdf07561194934808d075e44bc30b82d5260a035c09d809d0a022c6c1278706806b084404686510862189c3078301185e027c0a7875706760d140158129027600d48dd87070506093c2e2845c806b00ac1088431006a30bc18786170a7e14e40d38495092612fc05282d51d062c6a094c211068a00ac617809f06760c3c04681290c2e05fc4b98501033a48042078dee82ff08441a2802b086200d419d8627060219443078c2f013e053c3ab861723761c1c12785c504a20e0462d8383034e0cec1878345011a48040bf80a505aa2c6a0bfc02117e24c0c7e4413b922a409a04fc2110c2e07cc04f808d0ca210c4313860f060230bc190833b06d20d147ef802b0de604ec1b6837514b629940f4812d1322156c44387bf02fe01d4496413b827629ec9498a730526426209dca7b14e604ec51f409f8ca2084421886270c1e185c1808c2f013e0a4c0a79293050614fc1a2837b03ba07340eb866723ea1b847c9833b2b7e2094520883914b50a0e10883010c4e183c328814f09c6139421883b10c2e1a8c1cc409f8ca2084421886270c1e0c04154809f0a5a074e1d884c6813f0844154834500560a6419d84310c4e185c141853905ba0a2c0e99231013d074e01081d3029243dca3742dd86020844307833b0d6e185c3288627068a00ac14c86090a721b8424a879514810aa6108808d0c2e30bc1908b5706ea028a108c017001e14d41808039012e1ff400882a90db61bb410882dd0bbe4b5c78c42dd802e14d409242a9802e003c95782a906860ade266800b27ad0aa600b800f121a4aba151c03912b501e6328843127ca14ec309860d00f20ec426241878e1e061a140c6fd0df6335c6c940798c261834154407792d20a0403c807712310a0649880751329028e30a860f0c2e005c45786510c9610c4140802b264223f415180a321310a8e29f83b109990a0621888af083a192c3288d3f1502426429f83b10db1028e9cb85c50e0d003615184290f06028c015864b001a202c044905528da53c492a40a38c9610a43c1860f002e0a64489923b04fa242c6998089050a0d3412282412b1a483c3b082b70f163b9435e856322fa554a006c62d2af6005c0158c150146202c9618d89001a413c16e400d801a45f414083ed1a1e1e52151c429157506f63a683032c521d4a0d1c8e3037a0a8c50581a3052a21844a0433d80923d8a19ace4120a653241f0800b20950c56354866c8627130c3c0915b0de10c2e962806e85ff1d3c3ab875f0d72149c0b54233a78208ca17ed05b07b640ca0b4c01702d20ffc4ee42c1a55e005c26191dd200200e40f992692062005c26191dd0922002c19882c085f7025c5ae419b973e066a177c5b718090b06734808920850a969ea890684cb2ab413382651bfd03ee3d680fa84b3040439c42559296095417a8258843b0bbc56f41f381f206540ccc1990a3a29aa0ccca5f01b729ac28b8a6514d6036c2618199097a29a44c88a61125a088c3b68a410ce61b1403a8a5a8333130c19840db94d6036c28b8a6481b7005c0f9819901b6087428e82c0843b005c2544199833229a406dca6b085613040f980170a3a116406d8a82833307cc0cc851d14bd06660f984fd01f22a1c1bf8507151e066453a86bd0452005c1d191dd1b82509a0f9ca6b01f2130c27e80170a161ad453184c3033207cc00b8a6714d20cc41528a4083e70db4ae440f993c603e42918a6a81f3477c53289e30a1a147c27e80f90072005c0f98a8d1506057410e41f38856005c0f984c30982116406dca6d065e29dc4ca8a7f01b60bf20f9c0390856005c0f9832f02ba298c10ecdd52542120c1c4873a83e7296c53485cf0c82228c4368a5f097a3b344c840f993c6147c52f899113c6147c07c84c314b612f4530892d00ea299c0538a690d6a1dcc198918881f3297c4968a5b1f9e12f44c88a6101f210a452e41cf9e4221d41ef8e5a838b31ac6cd4043990e010c96e800f0056132a01ec95b0079014e6d5833e8087010c9818053008613040e781c5269607cc4fc4053818a014c25f821d2bea0cfa029c0cb00a6073c0e2934b13f2031402184cf0dde32949aa833903ea0a844df41f3867e4c0c1a286b9049207ca176c8af1c620bb43f642f98486009203fc05100fd01560fe805485e31d341dd42ef82e217c215ec335057909fe241827e8263198c098412b808a04aa175c58707e90ba6464885a85bf087c58842dda1322a5216ac94f26fd0b4e0208dfc85730264a3b42b5871e3a6a054c0a9122d0a3e30c8b68851b0f3c39142818b02274a10ac0b3042909fe107892284b30b7c17b8f3284ab012c03d82dd129508963078615044908e6949824f241e)))) (q (q (ReplayFast.packedGroup 6 0x183c00686510032256c013841d08520c043b18015066a0654190885d092a124c41e893b007e07d4266403f8c5612fc1e68acb170e22a44bf81811edd009e12086210db1009600c80250112059404d86d8804b00d41398015007a003430783010ca2193c214862b0022065400b8025007e48c401384270de623f201fc321006a00f400b864f001a0654008862b08521944180860f002a0064012812d147a397c24a8bf10ec6452461f9537084e18244bf8f6f03ea0b1460493911275009e01e862b0ca2003400a860f06020044918842711fa009c2e282f0804f00f4328862b00220c0400b860f002a0034918842711fa00640f484930c9e10a4013819506421b343868f9312fe3dbc25f865300a60b8c6048561159a220c4088299057a316c49d88ed15722b1413e809125c2063c11a834e804f00f400b8368804b0da401f4019802a00f4006860f0602194401a864f085218ac0088195002e18ec190869b003207a4866812d00424d1c9818f91263e497426784c71e160ce4b0884f510ba097401781f5121e0b1414d82370a22095a00cc1d30a71005601e800d0c1e0c043288035085218ac008819505260dec94980150032133c19c86ad098e09b46288e6504e653ec315864f03ea096c21384bb09d647d200cc03504e600f4315801105264a4c3288035062e00341bd84370602183c00a864f08520654012925d0ffa0064013833f290a4392013c339247247d4296845327b61292012c03d0c56004414992930ca200d418b86f3001a0dec21b860f002a0db43278429032a012401381f5092e01e404494bb004901e601a803d0c9e00340ca860f05264a4c0088651002a0dec21b862b062e07d491c804900f2399421391f509d6134489780170c762f8c7698c7b157a24ec4728a3300ea077a03cc30126090096563962b1599006618b87fd21ee00944ed95d307fa1c348fa881304b648e446f4015a5260dec214862b032a00840ee81c703a20c5c00a814917e243dc4ed808b07fa47d4326401582a63e449e18dc90c6a109438691f502ce2f2c12d4011807a0c0400a8067067e1dfca7d80a300f2004418087fd013a00646d38d8910b9028e325803c813b00f4325803d002a019c180833f29f61dfc04e807981d601e204ec01106021ff401a803d0c9e05e4033800d0032006c17c8089002a0cfc9ed8195064210c46c4822b0982130c0a98403008e49d42f54079803200d4213824b01c500fe69f897d12b900561238034801b00f430b8301002e193c00683af0042005401f808f045e33e40a686bd097e046421888990042005c11782b1086203b4212814d023e046c04784650fae517c9d0951b025a0c8472f84950c6a0b9c9cb8df5088e073c718871519f900fe00a800d004200f400b860f060200d4117814d067e0ac408c811f0d6e09240a14015806a00f4180860f001a00842148017011e130c2b4945f0fae053419f811b0d6e090416f400d806a00fc00a84c328ae003200ac03504e600f432580a30d5a1bcc30b80151bbe2ce4506960d1665005601e864b007e185c32780a300561b9c356801500f21c2c29f84a50156027203cc03d0c2e193c1c180788157005401e803501461b9c19c864f236e41b204ec6f31c522b34563962b06da238c38589f50a7e1dd200ac03d002e00d4051822f0dce00fc25f833929f600ac35e84310c96194430786170c9e4f4c99484810016004400a826102de04344fc8e2901da02743d540a3807e02e4013c2b7067d003601e80270852192c32880170ad2003418894a7061e0b82006c03d0c96194430783011272009c2b4803f097a158c01e86510c2e192c40580350c9e09cc0559269052e0a5425280a3001902ae0138563007a194430b864b101600fc06f84a5015600549e940df806a00f4328864b0da2037a055c03504e61d5c0138569007e158c01e864f0852194430b864b10160c0400b84a527a6004ca9f833f043e0924a42834101560a62070c93f1266250c1ce8910804f00f432886170c96202c01f860f0c9e005c21880b924d24f549e980110026005418b81bd0eae4ca4240800b056e13341308889038a009c10b810d1c521e6c1698cf501ee137a05cc03d0ca2185c325880b007e183c18080350ec602e406fd023241d02e60ab866905d6204a051ce7b11c5027600a801101123a3408686f3159a2b1c714957125160b4c2998ccc80f3238c051403f807e027401e86170d36192c95780350c9e56dc0df80b900f2132c2568273008d02e609a94ed0095027601f803d0c2e1a6c3258651255e193ca7d815727ca21444ea83e70da20de490785ad007a00ac35e863b0596038201fc03d002e02740158959007a185c9f287b5007e43a4508409d807a2b0430b869b169a02743da804a813b00f430b8673169d01e62b1807880ab07ac0d8403d80aa00f421d409b897e261a02aca1d006a3f9c7fb404793aa026c707847908ee4b4404d94091c1d00f6180803d0a6a003c09292af053232042aa403d806a003c9ea8099007a3fdc06f8733008d00f600787fd00220a4c21a89292526347491c80b8806b084401a92010aa900d66178129006a1e0c31d82110602183c14982970852192c0a78b5d011a0d1419d86bd09820c3c09d822b0986158c90092af039600bc6d3805504721b4401e85cd121e098c11e81f312a6) (q (ReplayFast.packedGroup 6 0x11ec04089490cde00d4011870106fa0ce43bc807d02e2096201fc5130cee530406e400f807a0c8c9b184c1149e008c01d8221001d00f601093c2806b2a7c4a88b188067004c080841480271a842ff8011005200cc009864f1002079c21a841f083a23bc71c86230b6e103c2ef8e631d9206dc28d889c802700cc00880131dea39c2019c0330052004435085ff113a0cdc01a843b086a186c20f84210efa02248b9824503ca3e3a01ac01128a600ce01480110d4222740198013055e18ecae980348067193c1574029913a1a842ff95e7012e005c00884e925ae107c20e80890fda168440085bb1205004635085ff0052005c04b810b020a09dc01c8083010a50e41a4803d083e10ac20e9293113a022401f8ef10066186c3b1819503622eb426784cd00224daa019c25d0afa16042d390c51fba381412d880f0066007c1fe8305233a42042318c95022e42fa01ec0290d4217fc01c808304ee0214a1c83490216574c0218ef104ee430c81e84311b9e369c2ff803901060214a1c834904ba04140858017007a012402786ff09d6561c68e90bf218a3f6c01994591db2203c3ef830521020ad43fd83f0809f159c47d8157063a40b2024c0170eb201bca9184f709860f4201ec03d1b9d010e6e787f5007e022401ec52704821d6407284b109ed00a635083bf0d4210740168277005200f401fc805081e583c863403d805a1a840148421083e00f43fa9337011100f635085ff25aa1014016843b212620741018a0c805b193c31d86a1083a00b401ac031081e3adc7688ef320723bea018d0431fc6431c81c90d2805b207401d86a10bfe4b5420284290ca2193c31d841d083e3bc485d903d218600c42d98fdb047a1af411f920f040e170c26780a5267d00a61df8421083e430421d85690ace4b542ff840500723bc481e881d0076100c0d98d2d22e60904966824505260b5c0f290af05761cec72840138d423bc47318029006a004c325903d2ba603dc3f6802d2af6022201acef11cc600a435085ff01e2579c274802d9cc6430c20b841d21761fb40f6826f2079004e73190c3086a004c41b87e922a63f6a009c417083a0f1c85d400ba652002c9ea9269001a026495793d309020b4c0098035035a3a5471682671ccd004e04c804e80174abc04c802d27aa45bc0059269001a1194240849127a6004c01e8fe317ee012201ed12f001a010c01e9017007e4062021c00d1e863d0401fc271009100f60ba82f7007a3b048088fff12c209c41f0807e807b0bdc0ba87a908aa405426884d31a06402a016c099001a2fdcad3802d255d00de006827a805b4f54006802d03e6026413d402d892200b4006803d007e00dc04c912c807f0264893403d8132434a01bc6550b3a1244232802d22de07c443381d50e1e1f94448867f0d7a00dc7d582b902ea4f2a01bc5a90c9e2a6a016c02d27aa45bc0059269001a171c134859900a2569c95784650922010c9e9803f007a195401b81f103aa4eec5f24037807600dc05b8d7c80a309a42e393d5009f0034024c27b03e5010e86a911701de012a01ec03f007a00ec7cd83e1040900f61188c75007a1f7a01fc12b219e0814889403d872e04543d4878700a2431a01ac265153900be56090ef14bd009e1558017163500964fa8983064a281200cc9f513060ccc50c4015870614b45f88e6480230084158400d806a00f432780150862006400693d5255e130ca47400d807a194401a80190cca192c00a860f2ada1a3c0068431045636240ca81a70c9e18ec12e8321004a010c01081791cbe4c0c0088fef048232645f8833f05261af42608f09005e0f4c01f8df50dd6024c013403f91e234ac7ec8d4728b10066006803d002a10c41158d89002e069c01a864f00320094021802102f2397c008925d007e0cfc26181cb05c900feac683d304ba0ce410f810f0122009c044885c804f00bc4ad8df51c623d543f387a5017e12ac2bf8215081632c2012c00d007a0054218822b002e00d4012802b01420cfa012c00d002a10c41158d89006a00449c0827300910066006803d002a10c41158d89002e0c040ca81a7006a193c12e926927aa45bc9e992af092e120400581c3203e100c93a843708ca130c25e836d030a0cfc00c94bb15960384566876d158a142c5f582d30392246c312930a80330224074806d15b6142c56a4015802a00f40158429099e00f400a802b0c5600340ca86511016010c06292690c1e0c0400c802503423f7c358402581d6006c3158057067a109a00cc03d002a00ac315800d032a19444058043019a49a4214819124ba006422784a4803311fc027833e802b00d4006819504ba004400a80530dce0a6401f8019004a11940138abd24aa0c24a63828b17e1009600a82990022003400c8025015e366c5f88eee804b014c00c84bf007a005414c860f001a3b840128e531dde14b427a80212605014e4c3803d0ca2005401a84290c56183c180829900a6133c3b184cd067e055c12482b70e0e33840124053802a0a6401e86510c5600340ca880b002200d432784290602005c0138abd06120ebc01093470d924c0ca4781c510b9009e006803d004e02cc14b82950056010c949803d085218ac0068195002e19444058309159622a4563893b152e034c2704027801a0054013803fa2de0aca013c03504e600d401e864f002e) (ReplayFast.packedGroup 6 0x1e0416387190ae5007600682c100ae012400e842b0006005c0138fcd13da0574028402780ae0034013842b002e130426182a70d5e018402987c50361015e006801d08560b0402b4049804e0224005804880a741c41894049803a000c0ae87d8801740840054027803a08b4001924e803b0034024842b000649a4013801d2002557a00ec02724d210ac5ec8049002e084c05e8aa520e2234400e82970982130c3418f5f149207645234027819649a40248017004e02f45529071003a1e0426084c30aa64364029402780920bec024900124d2000c0608049054e012414b80c9018649a4081822d0006019404482ed004d0196293824d16820512029c32f074a06fa027c00d000609ea024c00d000607bc13d403f8dae213a014c92d1956296a011c5a1017a00ac6e94003801a013c04b80230072020c0428107020a042c001803f04323724032879f232e12545f884bf034a276c816880f005100fe011827700720a9408280390216005c01f8195034a0dec0248419109901260368002807f013c01182770092000c01f8bad0d521aac964403f804609dc25f803f1b2600e40418085020a042c03681210d3a014c0548069094a01e48c8406988fe01a429f4053804609dc6c9805307060fb2034c35307fa10c2024c04f000600fc01182770f1e1de40348543098e355c04b8039010602140838105021647940d2842f0e5602c425a80490a7101b6011825480d301b401c8085020e020c13b810b2702013c001803f00461e3c3bc8097020a4bcc8b98d9301020e0a01fc105012e008c13b92f322e6364c01c8085020e042c00b842b1c76130c3c0856305b215cc461821d005301fc01440039342000c0378105012e008c13b804f25e645cc2bd4003809e01bc0828097004609dc97991731b2600e401f8039009e18e4037808b020a025c011827725e645cc0418085020e042c034801701260244955834902b22b1c96f856115fe222c5668ab9152e2ac437b80030d3e1a9c1838ac3121212fc25a8cbb220227d402481ca8127005c9ad8ac68123013c0458091158e00e40d2836d0c722b348f48ac4812318e44718ac5158e47a4566408b820a025c011827725e645cc6c98039010326c41b591e3069101be027806f00f300e413b80231b26025c4d8836b06320d22037c04f00da00e401182771b264bcc2b987810ed6042c08287a30d3a487404b8107070647944ed834902da31c41b684310702140456393f1110a224c58a8acc80a7025c01c8107020a042c4d8838b1b01013e01c827700de013c04b80230106021408381050216005c09287270e5e0a9404a86190c22572c2c880530d6609047ef842d11b901be011804f04ee00e408382a51cb2005c68e817901060974078806f00f210ac69a8d890102269c04594431dae48fc28281b30751022e0bc8023009e02044d38079085609dc01c825d020e025c152806f002e34740418d890216041404280530482022a040c079085609dc01c825d009e008c0838097054a05e403780171a3a020c69a8d8902160414042805304820c1420c80f104320b64174869d016a0244242808101173b546a6835912ca015c2068aa10d86051c5b74081a8863b5c91f89050a1a103c17e40798072025c0bc810b020a041c04280830046013c13b82a5002e3474029841901161332037c023007202140828277002e119416c8e430f0a1e3a029c25b05364a4c218805308b20b64721405380a61f62036c1070249013e01c8107012e008c13b82a500da01bc0418017024a013c12d8d1d0b86177a027c107024a00e404b802304ee0a94036806f009e186430886b70bbd013e08381250072013c18e8349026e067a027c0390106041c0858085020a005c20c82e900f2024c36c8097004609dc152806d001a020418f8159020e1334709842b00522afc027899c812700e40838085012e008c13b82a500da01bc0068083020a042c00b812505fe177c68e841904b6022e174919c81032b2c04b8023007202140838105021609dc00682a500da01bc03c8195012a186430882b1005205c450c91550d6e177c09e89c480f300e40418085020e0414085801708320ba401c827700460a9404b8107020a042c03c829900ff0e3c006825502ee1e7c0ee8173081e30ea03cc00d0052158c364825480db003429392930616015e6c4802880a712f407240519b121732027cabd10de2b0a024c039020a042c6c493fb07fa20d2011c049002e008c33c4049802e008c021c5a70c36556c2fe8768807f1de40b54023820e1ccc092400f8272003c527800d0075003e01185e1032a34b4462800f0dce08cca4a8088801f1194007800b07cd008e232870f027219dc0258d6b230a236c0c3400f8046489c0078042804710f4191936329ce1e7401f80230bc1010e22f937d087a4d8ca73879d009206540218d2d0d3e04c4284832103f5012601e832326c6539c46285e10cee061c0258d450dce0f24226827a8087539c462819521b21df4696815700de147c0119227032a029c01e843d06464d8ca73879d09824df422f8161008605f41908f5711b207fc13f82548087065469688c50f761ef443491cb10c652e4040847b129200d4337833906fa0872011c195014e34b4a7385150ab6539c0ca8d2d0a2a00f421e832326c61e744628887110a1efc43291cb1fe6))) (q (ReplayFast.packedGroup 6 0x26008800b0ca20034315802d008e109c07580e7041e10a432780170056021c26784cd0eaa2224004847f095e4dbc2278157283a4dfc13d899901b648ac0198191004d00c648780310b99006605d8018808f01240069453001a193c32880110852005c2ff804925aa101431586150ec654c48dd80e3048a011c008800b009217fc21486510c9e18ac20b802d002e18ec006861500021fb496a95310ec6004caea815680030974011903d208a40fc1c6889511361e243f4800128b23ed2024c039005a193c024800b001a1fb4067802d0c9e01240058011001a4dfc0f980330c2a1fb42ff84290ca218ac29f881909ca35ec7ef832a809317fc00884290c9e18ac00b800d0c2a01241068d930de619bc9bf892f14ea29cc1138da08093008c327802d0c7600345118e3f208a40fc5d88fb4806f173401b83dd1312102c78b40378b9a103c20483dd1e2900ce2c7911507c64b42008c0110066008c016863b001a193ca29937f03e636247e08e4b20f22ec48324033801600340089453005a18ec32784311c621fb406c856303e6163c88a83e3176243ea008d3d5002e003400880331b120efca66885c80233624a66801080671944325864f27aa00b400b863b001a00cc01b881d1b120af41df890f0b9a08f42d685b3241e153c3c589d9044a2b2a01bc017299900ce00b94cd27aa005c0198d89077e243a019c0390c2e1854307864b0ca21af40198037258a011e00b92d5019e323201bc6510c96183c30a86170cca2b340678abf003245544ce93b10d6e46ec562403380b60bd417982db1016012c03d887904d60474105402dab1a18ac01b865100921b6425980390c9e10a49ea85c5288e23fc12e801700ba4d1c023800d005a185401e920f05e21d842fb825507a60b24175804f034e00ec6a483291fb500b601b93d50072193c023805d002e4d1c2e286d909661944ae98bcd0c560124016860507a60af412e800d009e23a411d87df0fce1f943fd88550f6e2244907800d006e005c02e93470076194436c84a711fe00e431586530b02153ca6f821b0066095484190d1087e42ca027c6050ca21b6425984290c56011c02785810a9e033c175404f8b8a483a016d01b0c9e18ac00b800d005a217401183a3009e0144381920e80a31c3440985f71b2614da027c705241d01260ab84b3013d00de024864f006d0126315800d0db20f348ac86510c2a22c2023c6132b1a18ac03388030ffd00ce14989be8063166444640238006003401980230c2e2ce2011c0310066011c0118a23011a01240a58d45099e11944ab8a5b166e26e40398e6d1c46398c339919e809300cc023808d26fe296a011c03106d200cc023808d011218b43bf80230c2e2ce43078615041a35ec379866f26fe36845394023811200cc018862d0bc6179c367836305e22ce401180cf12ae2ccc0918a0c804700cc044862d0d9e179c2f1870706c600c40238023097e3a0c2184023a55e14e40118012806300cc02380890c5a1e0c02484c109862cb495780310bc6179c6a286cf0dae0d8c3838861009e158c5bc404f819e495c2a0824d07ce017c5cc813e80632a2401840498066011c51180bd006318ec214958d0ac6002c80081f300624302019c05115ee00cc59b86a5166a1dcc1c38957011226e4111815f00a62af4a998b2d00ae014401989b9157a2f4c0448195009e0124506405791ee23d44ab8b39053e2c3c9668b2b0c3e01ac25e8b2e80a7527c5994033801a014c587805115ee255c4dc815f00ae283455e8f030065015e0ca8b3900ae2ccc2618b2d00a2014c587851d04561e044dc8af7157a531c78181bb057e04e45fe908503ba00ea02bc053161e065459c86f712ae26e411193a72565014e1578089048a0144142805304ea17a438485f51e06070401d804d029a0474166405381120a141578243048a014400695311e06014c0e0803b009a4d1c0a6811d066e0b32029c28506f6065c8b48ae3245d014615782410111013e00685b106fa1c040fe82090c8e4bb44d482588093255c587803302be2bda023c089001a1aec30b8241008e02243288664808f2ce45878abd15ee0a7c59b403d801a183c30a8ae9284100ce099836f01e9009e6ef81c100f900764f181331481000e00e80030b4209e400b949703de04942f28049051e0b0c1c1401d8006168400b8dd280070034001827b2002007401e8a5a803b007406482970006003413d90010196040c08482b100162a2417d95fb14810076019800d0016000c9ce804f003a2a2419882a70ef6011c02481af05f6383c0b485272be6093c8d5401d812e000c96b804f007a003400e80170092009c533899314e647643bb803b0b12008467c945f14de467412940479b4a256a01ec00d0016000c029403380a2007400b8d57007a1ba44278051003a131c01e8017192609e43678527001a002c14086ff0e0210c42e88351073e0a9ca078032807b00746ab8051001a00f45d686190d0a06c43ad8430807b01440068047007a1d340d48d92808f014400680170bf6402201ec04f00a21da4293801d098e003400580032002015c2e88e3319ba00f46c193e514b6011c52f4057801a002c00182a714b6014e17d87ec80a300742674049845200740018e98804f0034800401d803a005c2b3871902210076001803700ae0a9c00b801d23ba) (q (ReplayFast.packedGroup 6 0xa60008ac915962af42e780311342191426b8075152e2ac4120805123ba0cb2011c00d0046065402080290002005c01992910ac600bc42889bc80671de402086f10d564bcc147402f8006009c01b4023804606540208779002e130426180690ac600bc50980d502c2283c508808f0f6a00fc06880d313e218dc14687d2805f005c261802300ea0654025803303f21ed401740338066005c26184c10046065456187b502c200fa019c017032a130c260802300ea0104099808f00660c9401a803f02c203a457d4035832a012c0fc802f805e05ea019c02300ea2abc017c0fb0f81008e000802f004601d40ca804b00060db41be8043008e00d40198133070a062c260803d02c205ec3dd87bd02aa472c07981b88087009c001402f832a000c30b805f004f0a4c94980108047155c00b4003801a000c02087790502010c39c4003800601040ca801709861cec260808f004e0c241d6935700da008a013c0170986000c020802700720654428800d005e019c71f40418da6004490c81b0801f011c007803680470104011404d801a0182022c001132d00863748020808700340d5403f844603fa016d1590311008e0228be2803f00348ce81830b8a4fac18d4009802e00b400f80011a3a301433c8009001a45549978241003a016c011402d803e000468e8c050016158c01680088077002c016c00d0057018400940098002106400f86790022002431b80ed005600348b992bf052637c45204009803e005c00091dd005629a400680090ac619e40f994668057007c000800d04ba00e48ee937e803f005c2608781098600ac0088001001a002c20c80210d22364c02c93fb0ad200b40768e83257e20fc68d874b1be2238c047801f158100b66c9816b04bd00ae00080428053130c00b402380d6269a010c001007d0016002827a803f02b4827401d959600044ce802525fa19144d0401b800200346e9937e8013000402740038002013c0068009000604bc36986df0ed21f54318917b25c60d2a004c009002300040154009a5260a2414280030cba006c386828701da04bc000801d00220004197805d00a61d3437980390cde01445f48139003e00248008370803f0db414891db004200ec20189ee8023130c008401da5260a1400d8039025e000402b83830011006e3ac8757000600040ca84330d1a460c02980510f6a093c2ea803a8007006c09792f30d5e093400f800100a200e48008002803704bc9798d9322b20074026802900363f1c8b9874f0f02499456b401b803a00a4153812f1b264bcc026802300360a840c68039000201448008141005900a60978d9325e600740268023003600040289167062a00a41498df08013319c00440299f8e1de41c18de4804717d41428cf91faa30ac08e836a803b04bc6c980230bea000402982a72002007401d40238002014412a801b859e0b4400d8db28007000c1ae4021809a044c0e880630f910056198834500721ad48ee80031cd500260048015052a008c1f1800b1e9e00b200fc02123aa007c09f4003800600a201ac0030069003e001800e80db000c06b406b8006049a034c00303b5019e001807680cb000c0534061800654c202fc0031a59017600188e080b7000c5274057800624da029c00311a5014600195fc809f000c462404b8006267a024c00329cd011e0019362807b000c9be403780061e72019c003244d00c6001893a805b000c496402b800610d2002c02b0b4e001400085630ace000c01695ab086a561c3908dd52b96107c0f2402d801a000ca6680010ac6159c9e0802b25aa340c01684cb1a0a1c84ae586a1001a4b24330946a805b00046fc867880571e046a286e70da600042d3901b076d009e0018001285100960018962802f000c000843a802b00540058e6e802b005400b800d1cee000401280091c8209ec53389ed00450096006802b002e000c0128d931cee50a473a8ff504f60662012c02b000610d421d84c31199005e00b80991cdd005e7208151000200540118003052a10d421d92930746130c2eb40158002000c6f9840f285239d2008c0030875002600080030876158c00490f10016437c2078f04801300040068003052a10d482992932a622312000c617002218ac0168047084e083c21486510c9e003430a860f0ec6000401090f7023e1f1c1f4849b1af50006008862b0ca2005c214860f0c2a1d8c004800b001a00b40238427040203ac073820f041244cc3278015007a00040f080271af620643508c5b0e7e3c0c012939719ea00dc3b28450804f109c1078ab71c690006008800d0c5600b40238427002a1944107803d0852183c30a87630012002c0008ab722aa004a000c0110016002400a800d0c9e00b402391330c56109c1078293002e03ac328803d04b618540738429082e18ec11286bd04f611342d6858704ba0804104915118f22fa40f18483070618d41a39397004e3c0c0004027857a33d44c4840b0b9a243c1868030802b004431586510852183c30a876302ae0024006802d008e109c10080eb01ce083c1049133018e2664013922b135e534400a8be8804f011c008800d13320024315802d084e080410491330852194432781e1004e206412f8e12804f0024008862b005a011c21382010412078401c800b226610a43278017004e0a8c01981f712ea03e2013c02310b9) (ReplayFast.packedGroup 4 0x2e00242b1800b000e0004002940f255e003400180130996001c00280012ba60034001800b1a4e4552002c019001e457c002400f8002004400a92c9079a000c00740058c32000400880150eb6001c00680030016109c10080051a4e132a002c77d00020014001800b00e2312c957800d22aa00aa00cc01525921df4ae54015800e002c000800d000a000c3be85870df6422c32d85f70cbe01142658d272ae612ea003c0010022186437f873b000e107ca9e875a800f000439d800b0c32184402a40058002002c002873b0c221864008863700a900163be80050c22186400886371d0600b4828801e800b003430880010efa004412286372116001c002400180161ccc00a8027001a00044d3802280030004014401580160d7a007c4cb001700540058041001e00748aa8241133a009400d82ad01a601c4032801901fa1e9c3f8829c803b002c0068041002a003c6a2853100550056810800b8a6201c400584c3097a003c01086d9001a005401d806b22aa006499782411d7a07c400e4021a8c60bbc2ef8020802b0a5c010804c801f14c400a8331068a004a000c001001d006e00092fc802b0a5c30c80390036000400180148053000402440218002056c0018020803300640124023805200c455e80230011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39455 : (runProg 6 (evenMask 217) (s39455,get4 s39455 0) p39455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6657 := (m.poolC false [40, 45] [30] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h83 h86 h88 h90 h96 h100 h102 h104 h108 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u22 := (R u86 Z1076 86)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have good : Claims4 f s39455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,(R Z7261 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z744 79),(R Z5112 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1919 u102 102),Z6031,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6730,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z167,Z3756,Z7568,Z167⟩,⟨(R Z1046 u22 22),Z5294,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2164 108),Z6166,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2990,Z6845,Z2990,Z2990⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4536 u32 32) u96 96),Z7745,(R Z379 u40 40)⟩,⟨Z1312,(R (R Z5606 u32 32) u96 96),Z1312,Z1312⟩,⟨(R u38 Z2350 38),(R Z6387 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3154 127),Z6986,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4907 u76 76) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u86 Z1546 86),(R Z5782 u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2527 113),Z6540,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),Z7118,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,Z7445,(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R Z5153 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2007 104),Z6063,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2815 63),(R Z6751 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3827,Z7601,(R u65 Z225 65)⟩,⟨(R u83 Z1167 83),(R (R (R Z5454 u32 32) u96 96) u100 100),(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨Z2181,(R Z6198 u82 82),Z2181,Z2181⟩,⟨(R u63 Z3023 63),(R Z6887 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4755,Z7812,(R u65 Z446 65)⟩,⟨Z1394,(R Z5668 u100 100),Z1394,Z1394⟩,⟨Z2367,Z6428,Z2367,Z2367⟩,⟨(R u118 Z3208 118),Z7013,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,Z5849,Z1712,Z1712⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6578,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3359,Z7146,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R Z7504 u88 88),(R u65 Z65 65)⟩,⟨(R u83 Z948 83),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u83 Z948 83),(R u83 Z948 83)⟩,⟨Z2104,Z6098,Z2104,Z2104⟩,⟨(R (R Z2882 u40 40) u54 54),(R Z6795 u88 88),(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩⟩,⟨⟨Z275,Z3863,Z7648,Z275⟩,⟨Z1257,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1257,Z1257⟩,⟨(R u108 Z2274 108),(R Z6232 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3082,(R Z6911 u82 82),Z3082,Z3082⟩⟩,⟨⟨Z482,(R Z4819 u90 90),Z482,Z482⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5730 u32 32) u96 96),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2399 u102 102),Z6463,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3235 63),(R Z7049 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z696,(R (R (R Z5008 u32 32) u76 76) u96 96),Z696,Z696⟩,⟨Z1785,(R Z5963 u82 82),Z1785,Z1785⟩,⟨(R u113 Z2634 113),Z6620,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3436,(R (R Z7211 u82 82) u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R Z7530 u88 88),(R u65 Z127 65)⟩,⟨Z982,(R (R Z5262 u32 32) u96 96),Z982,Z982⟩,⟨Z2134,Z6130,Z2134,Z2134⟩,⟨(R u113 Z2947 113),Z6818,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4080 u32 32) u76 76) u96 96),Z7696,(R u79 Z334 79)⟩,⟨Z1293,(R Z5565 u90 90),Z1293,Z1293⟩,⟨Z2326,(R Z6352 u88 88),Z2326,Z2326⟩,⟨Z3110,(R Z6958 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4856 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1493,(R (R Z5747 u32 32) u96 96),Z1493,Z1493⟩,⟨(R (R Z2479 u40 40) u44 44),Z6500,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3258 127),(R Z7094 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z718,(R Z5059 u90 90),Z718,Z718⟩,⟨Z1828,Z5999,Z1828,Z1828⟩,⟨Z2673,Z6706,Z2673,Z2673⟩,⟨Z3489,(R Z7232 u82 82),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R Z7268 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R (R Z5127 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1929 38),(R Z6036 u82 82),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2744 113),Z6735,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3761,Z7577,(R Z190 u100 100)⟩,⟨(R u86 Z1053 86),Z5299,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2168,(R (R Z6179 u82 82) u88 88),Z2168,Z2168⟩,⟨Z2997,Z6855,Z2997,Z2997⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4544 u32 32) u96 96),Z7758,(R u104 Z394 104)⟩,⟨(R Z1362 u19 19),(R Z5616 u100 100),(R Z1362 u19 19),(R Z1362 u19 19)⟩,⟨Z2355,(R Z6399 u88 88),Z2355,Z2355⟩,⟨(R u127 Z3165 127),Z6992,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4917 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5818,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z6554,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,Z7124,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,Z7458,(R u1 Z36 1)⟩,⟨(R u79 Z786 79),Z5173,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2064 104),Z6068,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2837 127),(R Z6755 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,Z7611,(R u65 Z233 65)⟩,⟨Z1188,(R (R Z5460 u32 32) u96 96),Z1188,Z1188⟩,⟨(R Z2212 u44 44),(R Z6203 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3045 127),Z6893,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4767,Z7839,(R u65 Z452 65)⟩,⟨Z1402,Z5683,Z1402,Z1402⟩,⟨Z2378,Z6438,Z2378,Z2378⟩,⟨(R u118 Z3214 118),Z7026,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z676,(R (R Z4976 u76 76) u90 90),Z676,Z676⟩,⟨Z1736,Z5863,Z1736,Z1736⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6587,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3393,Z7162,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3675,(R Z7512 u88 88),(R Z87 u82 82)⟩,⟨(R u83 Z952 83),(R Z5229 u90 90),(R u83 Z952 83),(R u83 Z952 83)⟩,⟨Z2109,(R Z6103 u82 82),Z2109,Z2109⟩,⟨(R u118 Z2886 118),(R Z6800 u88 88),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u86 Z285 86),Z3874,Z7657,(R u86 Z285 86)⟩,⟨Z1274,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1274,Z1274⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6314,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R Z3094 u44 44),Z6936,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z492,(R (R Z4827 u32 32) u96 96),Z492,Z492⟩,⟨Z1452,(R (R Z5734 u32 32) u96 96),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6478,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),Z7072,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z704,(R (R Z5014 u76 76) u100 100),Z704,Z704⟩,⟨Z1789,(R Z5976 u88 88),Z1789,Z1789⟩,⟨Z2655,Z6660,Z2655,Z2655⟩,⟨Z3451,(R Z7216 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3716,(R Z7538 u88 88),Z141⟩,⟨Z986,(R (R Z5266 u32 32) u96 96),Z986,Z986⟩,⟨Z2142,Z6135,Z2142,Z2142⟩,⟨(R u113 Z2956 113),Z6825,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4212 u32 32) u96 96),Z7708,(R u79 Z343 79)⟩,⟨Z1297,(R Z5571 u90 90),Z1297,Z1297⟩,⟨Z2331,(R Z6359 u88 88),Z2331,Z2331⟩,⟨(R u108 Z3114 108),Z6965,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4861 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1497,(R (R Z5751 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6519,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3263 127),Z7098,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z722,Z5066,Z722,Z722⟩,⟨(R (R Z1844 u40 40) u44 44),Z6008,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2688,(R Z6714 u82 82),Z2688,Z2688⟩,⟨Z3496,(R Z7238 u82 82),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R Z7280 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z752 79),(R (R Z5141 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u54 54),(R Z6047 u88 88),(R (R (R u38 Z1945 38) u40 40) u54 54),(R (R (R u38 Z1945 38) u40 40) u54 54)⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6739,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨Z194,Z3765,Z7587,Z194⟩,⟨(R u86 Z1110 86),Z5309,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 Z2173 108),(R Z6187 u82 82),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3008,Z6862,Z3008,Z3008⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4737 u76 76) u90 90),Z7772,(R u1 Z411 1)⟩,⟨Z1370,(R (R Z5655 u32 32) u96 96),Z1370,Z1370⟩,⟨(R u38 Z2359 38),Z6408,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3190,Z6998,Z3190,Z3190⟩⟩,⟨⟨Z643,(R (R (R Z4926 u32 32) u76 76) u96 96),Z643,Z643⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5824,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6559,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3323,Z7129,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R Z7490 u88 88),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5186,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z6079,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u127 Z2847 127),(R Z6761 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z244,Z3848,Z7634,Z244⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R (R Z5510 u32 32) u90 90) u96 96),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u108 Z2219 108),(R Z6218 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3056 127),Z6900,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z465,Z4777,Z465,Z465⟩,⟨Z1409,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1409,Z1409⟩,⟨Z2386,Z6450,Z2386,Z2386⟩,⟨(R u118 Z3220 118),(R (R Z7039 u82 82) u88 88),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z688,(R Z4988 u76 76),Z688,Z688⟩,⟨(R Z1762 u100 100),Z5954,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2596 49),Z6592,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3412,(R (R Z7188 u82 82) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,(R Z7518 u88 88),(R u1 Z92 1)⟩,⟨(R u83 Z963 83),(R (R Z5236 u32 32) u96 96),(R u83 Z963 83),(R u83 Z963 83)⟩,⟨Z2115,(R Z6114 u88 88),Z2115,Z2115⟩,⟨(R u118 (R u104 Z2899 104) 118),Z6806,(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩⟩,⟨⟨Z300,Z3878,Z7677,Z300⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5544 u90 90) u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2295,Z6319,Z2295,Z2295⟩,⟨Z3099,(R Z6947 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4838 u32 32) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1478,(R (R Z5739 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6483,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7083 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z709,(R Z5029 u76 76),Z709,Z709⟩,⟨Z1810,Z5984,Z1810,Z1810⟩,⟨Z2665,Z6671,Z2665,Z2665⟩,⟨Z3456,(R Z7221 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z156,Z3724,(R Z7545 u88 88),Z156⟩,⟨Z990,(R Z5272 u100 100),Z990,Z990⟩,⟨Z2146,Z6140,Z2146,Z2146⟩,⟨Z2977,Z6830,Z2977,Z2977⟩⟩,⟨⟨Z353,(R (R Z4428 u32 32) u96 96),Z7727,Z353⟩,⟨Z1301,(R Z5580 u90 90),Z1301,Z1301⟩,⟨Z2341,(R Z6366 u88 88),Z2341,Z2341⟩,⟨Z3119,Z6972,Z3119,Z3119⟩⟩,⟨⟨Z567,Z4890,Z567,Z567⟩,⟨Z1507,(R Z5768 u100 100),Z1507,Z1507⟩,⟨(R u49 Z2514 49),Z6530,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),Z7107,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5091 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1875 38),Z6016,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R Z2696 u100 100),Z6719,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3536,(R Z7247 u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R Z7291 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z757 79),(R (R Z5146 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2001 u40 40),Z6054,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6745,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨(R u1 Z207 1),Z3799,Z7593,(R u1 Z207 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5424 u90 90),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u108 Z2177 108),(R Z6192 u82 82),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3015 u90 90),Z6878,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4744 u76 76),Z7795,(R u65 Z434 65)⟩,⟨(R u83 Z1381 83),(R (R Z5660 u32 32) u96 96),(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨(R u38 Z2363 38),Z6414,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3200,Z7006,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R Z4933 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5831,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2545 49),Z6568,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3335,Z7136,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,(R Z7500 u88 88),(R u1 Z44 1)⟩,⟨(R Z886 u22 22),Z5218,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6088,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2855,Z6790,Z2855,Z2855⟩⟩,⟨⟨(R u38 Z260 38),Z3859,Z7642,(R u38 Z260 38)⟩,⟨(R Z1207 u32 32),(R (R (R Z5521 u32 32) u90 90) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2231,(R Z6223 u82 82),Z2231,Z2231⟩,⟨(R u127 Z3063 127),(R Z6906 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z475,(R Z4814 u90 90),Z475,Z475⟩,⟨Z1429,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1429,Z1429⟩,⟨(R Z2395 u102 102),Z6456,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3226,(R Z7043 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z692,(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),Z692,Z692⟩,⟨Z1773,Z5958,Z1773,Z1773⟩,⟨(R u113 Z2623 113),Z6607,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,(R (R Z7205 u82 82) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3701,(R Z7523 u88 88),(R u65 Z116 65)⟩,⟨(R u83 (R Z967 u81 81) 83),Z5250,(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨Z2125,Z6120,Z2125,Z2125⟩,⟨(R u49 Z2932 49),Z6812,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3882,Z7688,(R u15 Z318 15)⟩,⟨Z1289,(R (R Z5548 u90 90) u100 100),Z1289,Z1289⟩,⟨Z2304,Z6338,Z2304,Z2304⟩,⟨Z3106,(R Z6951 u88 88),Z3106,Z3106⟩⟩,⟨⟨Z512,(R (R Z4852 u32 32) u96 96),Z512,Z512⟩,⟨Z1483,(R (R Z5743 u32 32) u96 96),Z1483,Z1483⟩,⟨(R (R Z2475 u40 40) u44 44),Z6495,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),(R Z7087 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z714,(R Z5050 u76 76),Z714,Z714⟩,⟨(R Z1815 u100 100),Z5994,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2669,Z6692,Z2669,Z2669⟩,⟨Z3463,(R Z7227 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z161,Z3739,(R Z7561 u88 88),Z161⟩,⟨Z1016,Z5287,Z1016,Z1016⟩,⟨Z2156,Z6156,Z2156,Z2156⟩,⟨Z2986,Z6838,Z2986,Z2986⟩⟩,⟨⟨(R Z375 u40 40),(R (R (R Z4516 u32 32) u96 96) u100 100),Z7735,(R Z375 u40 40)⟩,⟨Z1305,(R (R Z5601 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2345,(R Z6372 u88 88),Z2345,Z2345⟩,⟨(R u63 Z3140 63),Z6978,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z586,Z4900,Z586,Z586⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z5772 u100 100),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u49 Z2518 49),Z6535,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),Z7112,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5107 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1897,Z6026,Z1897,Z1897⟩,⟨(R u49 Z2719 49),Z6723,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3550,(R Z7253 u82 82),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3561,(R Z7262 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z745 79),(R Z5114 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1920 u102 102),Z6032,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2738 113),(R Z6731 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z173,Z3758,Z7572,Z173⟩,⟨(R Z1048 u22 22),Z5295,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2165 108),Z6168,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2991,Z6847,Z2991,Z2991⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4540 u32 32) u96 96),Z7747,(R u104 Z383 104)⟩,⟨Z1314,(R (R Z5607 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2351,(R Z6388 u88 88),Z2351,Z2351⟩,⟨(R u127 Z3162 127),Z6988,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4910 u32 32) u76 76) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5784 u100 100),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2528 113),Z6546,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),Z7119,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,Z7449,(R u65 Z32 65)⟩,⟨(R u15 Z763 15),(R Z5155 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2009 104),Z6064,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2824 63),(R Z6752 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3828,Z7602,(R u65 Z226 65)⟩,⟨(R u83 Z1168 83),(R (R Z5457 u32 32) u96 96),(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨Z2182,(R Z6199 u82 82),Z2182,Z2182⟩,⟨(R u63 Z3024 63),Z6889,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4757 u32 32) u96 96),Z7814,(R u65 Z447 65)⟩,⟨Z1396,(R Z5670 u100 100),Z1396,Z1396⟩,⟨(R u38 Z2368 38),Z6434,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3209,Z7015,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1723 38),Z5850,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2569 113),Z6579,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3375,Z7149,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R Z7508 u88 88),(R u65 Z66 65)⟩,⟨(R u83 Z949 83),(R (R Z5225 u90 90) u100 100),(R u83 Z949 83),(R u83 Z949 83)⟩,⟨Z2105,Z6099,Z2105,Z2105⟩,⟨(R (R Z2883 u40 40) u54 54),(R Z6796 u88 88),(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩⟩,⟨⟨(R u86 Z276 86),Z3866,Z7649,(R u86 Z276 86)⟩,⟨Z1259,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1259,Z1259⟩,⟨(R u108 Z2280 108),(R Z6295 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3086,(R Z6913 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z483,(R Z4820 u90 90),Z483,Z483⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5731 u32 32) u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2400 u102 102),Z6464,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3237 63),(R Z7050 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z697,(R (R (R Z5009 u32 32) u76 76) u96 96),Z697,Z697⟩,⟨Z1786,(R Z5964 u82 82),Z1786,Z1786⟩,⟨(R u113 (R u83 Z2635 83) 113),Z6627,(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,⟨Z3437,(R (R Z7212 u82 82) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3708,(R Z7533 u88 88),(R u83 (R u65 Z128 65) 83)⟩,⟨Z983,(R (R Z5263 u32 32) u96 96),Z983,Z983⟩,⟨Z2135,Z6131,Z2135,Z2135⟩,⟨(R u113 Z2952 113),Z6819,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4148 u32 32) u96 96),Z7701,(R u79 Z335 79)⟩,⟨Z1294,(R Z5567 u90 90),Z1294,Z1294⟩,⟨Z2327,(R Z6354 u88 88),Z2327,Z2327⟩,⟨(R u108 Z3111 108),Z6959,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4857 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1494,(R (R Z5748 u32 32) u96 96),Z1494,Z1494⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6503,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3259 127),Z7095,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z719,(R (R Z5062 u32 32) u96 96),Z719,Z719⟩,⟨Z1834,Z6000,Z1834,Z1834⟩,⟨Z2678,Z6707,Z2678,Z2678⟩,⟨Z3491,(R Z7234 u82 82),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R Z7269 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R Z5128 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1931 38),Z6042,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2745 113),Z6736,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3762,Z7578,(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1057 86),Z5303,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2169,(R Z6182 u82 82),Z2169,Z2169⟩,⟨Z3002,Z6857,Z3002,Z3002⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4548 u32 32) u96 96),Z7763,(R u104 Z397 104)⟩,⟨Z1364,Z5643,Z1364,Z1364⟩,⟨(R u38 Z2356 38),(R Z6400 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3166 127),Z6993,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4920 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5819,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6555,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,Z7125,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,Z7467,(R u1 Z37 1)⟩,⟨(R u79 Z788 79),Z5174,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2065 104),Z6070,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2840 127),(R Z6756 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3832,Z7629,(R u65 Z237 65)⟩,⟨Z1189,(R (R Z5461 u32 32) u96 96),Z1189,Z1189⟩,⟨(R Z2214 u44 44),(R Z6204 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),Z6895,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z455,(R Z4770 u90 90),Z7841,Z455⟩,⟨Z1403,(R (R (R Z5709 u32 32) u96 96) u100 100),Z1403,Z1403⟩,⟨Z2380,Z6440,Z2380,Z2380⟩,⟨Z3215,Z7031,Z3215,Z3215⟩⟩,⟨⟨Z677,(R (R Z4978 u76 76) u90 90),Z677,Z677⟩,⟨(R (R Z1759 u100 100) u102 102),Z5864,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2575 113),Z6588,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3394,Z7167,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z88,Z3680,(R Z7513 u88 88),Z88⟩,⟨(R u83 Z953 83),(R Z5231 u90 90),(R u83 Z953 83),(R u83 Z953 83)⟩,⟨Z2110,(R Z6104 u82 82),Z2110,Z2110⟩,⟨(R u118 (R u104 Z2888 104) 118),(R Z6802 u88 88),(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩⟩,⟨⟨(R u86 Z287 86),Z3875,Z7659,(R u86 Z287 86)⟩,⟨Z1277,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1277,Z1277⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6315,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R Z3095 u44 44),Z6940,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z503,Z4834,Z503,Z503⟩,⟨Z1470,(R (R Z5735 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6479,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),Z7074,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z706,(R (R Z5016 u76 76) u100 100),Z706,Z706⟩,⟨Z1791,Z5978,Z1791,Z1791⟩,⟨Z2656,Z6663,Z2656,Z2656⟩,⟨Z3452,(R Z7217 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z146,Z3718,(R Z7540 u88 88),Z146⟩,⟨Z987,(R (R Z5267 u32 32) u96 96),Z987,Z987⟩,⟨Z2143,Z6136,Z2143,Z2143⟩,⟨(R u113 Z2958 113),Z6826,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4328 u32 32) u96 96),Z7711,(R u79 Z344 79)⟩,⟨Z1298,(R Z5573 u90 90),Z1298,Z1298⟩,⟨Z2338,(R Z6362 u88 88),Z2338,Z2338⟩,⟨Z3115,Z6967,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z556 79),(R Z4864 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,(R (R Z5752 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u49 Z2509 49),Z6520,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,Z7103,Z3264,Z3264⟩⟩,⟨⟨Z723,Z5068,Z723,Z723⟩,⟨Z1871,Z6013,Z1871,Z1871⟩,⟨Z2691,Z6716,Z2691,Z2691⟩,⟨Z3517,(R Z7240 u82 82),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R Z7282 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),(R (R Z5142 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u54 54),(R Z6048 u88 88),(R (R (R u38 Z1948 38) u40 40) u54 54),(R (R (R u38 Z1948 38) u40 40) u54 54)⟩,⟨(R u118 Z2790 118),Z6740,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u1 Z200 1),Z3774,Z7588,(R u1 Z200 1)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z5311,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R u108 Z2174 108),(R Z6188 u82 82),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3012,Z6870,Z3012,Z3012⟩⟩,⟨⟨(R u1 Z414 1),(R Z4738 u76 76),Z7783,(R u1 Z414 1)⟩,⟨Z1371,(R (R Z5656 u32 32) u96 96),Z1371,Z1371⟩,⟨Z2360,Z6410,Z2360,Z2360⟩,⟨Z3196,Z7000,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4927 u76 76) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5827,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,Z6560,Z2541,Z2541⟩,⟨Z3324,Z7131,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R Z7491 u88 88),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5187,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6080,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u127 Z2849 127),(R Z6763 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z247,Z3849,Z7637,Z247⟩,⟨(R (R Z1204 u22 22) u32 32),(R (R Z5511 u90 90) u100 100),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R u108 Z2223 108),(R Z6219 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3057 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z471,(R Z4799 u90 90),Z471,Z471⟩,⟨Z1410,(R (R (R Z5713 u32 32) u96 96) u100 100),Z1410,Z1410⟩,⟨Z2387,Z6452,Z2387,Z2387⟩,⟨(R u118 Z3221 118),(R Z7040 u82 82),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z689,(R (R (R Z4991 u32 32) u76 76) u96 96),Z689,Z689⟩,⟨(R Z1763 u102 102),Z5955,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2597 49),Z6598,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3413,(R (R Z7202 u82 82) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3686,(R Z7519 u88 88),(R u1 Z101 1)⟩,⟨(R u83 (R Z964 u81 81) 83),Z5243,(R u83 (R Z964 u81 81) 83),(R u83 (R Z964 u81 81) 83)⟩,⟨Z2116,(R Z6115 u88 88),Z2116,Z2116⟩,⟨Z2912,Z6807,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),Z3879,Z7682,(R u15 Z308 15)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5545 u90 90) u100 100),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2300,Z6327,Z2300,Z2300⟩,⟨(R u108 Z3100 108),(R Z6948 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4845,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1479,(R (R Z5740 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6490,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7084 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z710,(R Z5037 u76 76),Z710,Z710⟩,⟨(R Z1812 u100 100),Z5990,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2666,Z6672,Z2666,Z2666⟩,⟨Z3458,(R Z7223 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z158,Z3733,(R Z7553 u88 88),Z158⟩,⟨(R u83 Z1004 83),(R Z5273 u100 100),(R u83 Z1004 83),(R u83 Z1004 83)⟩,⟨Z2153,Z6147,Z2153,Z2153⟩,⟨Z2978,Z6831,Z2978,Z2978⟩⟩,⟨⟨Z356,(R (R Z4472 u32 32) u96 96),Z7729,Z356⟩,⟨Z1302,(R Z5583 u90 90),Z1302,Z1302⟩,⟨Z2342,(R Z6367 u88 88),Z2342,Z2342⟩,⟨Z3124,Z6973,Z3124,Z3124⟩⟩,⟨⟨Z576,Z4894,Z576,Z576⟩,⟨Z1510,(R Z5769 u100 100),Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z6531,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),Z7108,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5102 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1879 38),Z6018,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2697 u100 100),Z6720,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3542,(R Z7248 u82 82),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,Z7413,(R u65 Z25 65)⟩,⟨Z758,(R (R Z5147 u32 32) u96 96),Z758,Z758⟩,⟨(R Z2002 u40 40),Z6055,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6747,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u1 Z212 1),Z3800,Z7594,(R u1 Z212 1)⟩,⟨Z1129,(R Z5430 u90 90),Z1129,Z1129⟩,⟨(R u108 Z2178 108),(R Z6194 u82 82),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3016 u90 90),Z6880,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4749 u76 76),Z7804,(R u65 Z437 65)⟩,⟨(R u83 Z1382 83),(R (R Z5661 u32 32) u96 96),(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨Z2364,Z6416,Z2364,Z2364⟩,⟨(R Z3201 u54 54),Z7008,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4936 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5839,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),Z6570,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,Z7141,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,(R Z7501 u88 88),(R u1 Z45 1)⟩,⟨(R Z887 u22 22),Z5221,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6090,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨Z2859,Z6792,Z2859,Z2859⟩⟩,⟨⟨(R u38 Z262 38),Z3860,Z7643,(R u38 Z262 38)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5522 u90 90) u100 100),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2241,(R Z6224 u82 82),Z2241,Z2241⟩,⟨Z3068,(R Z6907 u82 82),Z3068,Z3068⟩⟩,⟨⟨Z478,(R (R (R Z4815 u32 32) u90 90) u96 96),Z478,Z478⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5727 u32 32) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2396 u102 102),Z6458,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3232 63),(R Z7044 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z693,(R (R (R Z5004 u32 32) u76 76) u96 96),Z693,Z693⟩,⟨Z1774,Z5959,Z1774,Z1774⟩,⟨(R u113 (R u83 Z2624 83) 113),Z6615,(R u113 (R u83 Z2624 83) 113),(R u113 (R u83 Z2624 83) 113)⟩,⟨Z3432,(R (R Z7206 u82 82) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3703,(R Z7525 u88 88),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u83 (R Z969 u81 81) 83),(R (R (R Z5258 u32 32) u96 96) u100 100),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨Z2130,Z6122,Z2130,Z2130⟩,⟨(R u113 Z2940 113),Z6814,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3883,Z7689,(R u15 Z320 15)⟩,⟨Z1290,(R (R Z5550 u90 90) u100 100),Z1290,Z1290⟩,⟨Z2312,Z6347,Z2312,Z2312⟩,⟨(R u108 Z3107 108),(R Z6953 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4853 u32 32) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1490,(R (R Z5744 u32 32) u96 96),Z1490,Z1490⟩,⟨(R (R Z2476 u40 40) u44 44),Z6496,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3255 127),(R Z7089 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z715,(R Z5052 u76 76),Z715,Z715⟩,⟨Z1817,Z5995,Z1817,Z1817⟩,⟨Z2670,Z6698,Z2670,Z2670⟩,⟨Z3465,(R Z7228 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z162,Z3741,(R Z7563 u88 88),Z162⟩,⟨(R (R Z1022 u82 82) u88 88),Z5288,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2159 u44 44),Z6158,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2987,Z6840,Z2987,Z2987⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4524 u32 32) u96 96),Z7737,(R Z376 u40 40)⟩,⟨Z1306,(R (R Z5602 u32 32) u96 96),Z1306,Z1306⟩,⟨Z2347,(R Z6379 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3151 127),Z6979,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4901,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u86 Z1534 86),(R Z5773 u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2524 49),Z6536,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),Z7114,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5108 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1911,Z6027,Z1911,Z1911⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6725,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3553,(R Z7254 u82 82),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R Z7264 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R (R Z5116 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1922 u102 102),(R Z6034 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2739 113),Z6733,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z179,Z3759,Z7574,Z179⟩,⟨(R u86 Z1051 86),Z5296,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 Z2166 108),(R Z6175 u82 82),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2992,Z6848,Z2992,Z2992⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4541 u32 32) u96 96),Z7755,(R u104 Z386 104)⟩,⟨Z1341,(R Z5610 u100 100),Z1341,Z1341⟩,⟨Z2352,(R Z6390 u88 88),Z2352,Z2352⟩,⟨(R u127 Z3163 127),Z6989,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,(R (R Z4911 u76 76) u100 100),Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5785 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z6547,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3316 u96 96),Z7120,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3633,Z7450,(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z765 15),(R Z5156 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2010 104),Z6066,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2826 63),(R Z6753 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,Z7604,(R u65 Z227 65)⟩,⟨(R u83 Z1174 83),(R (R Z5458 u32 32) u96 96),(R u83 Z1174 83),(R u83 Z1174 83)⟩,⟨Z2187,(R Z6200 u82 82),Z2187,Z2187⟩,⟨(R u63 Z3025 63),Z6890,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4764,Z7816,(R u65 Z449 65)⟩,⟨Z1397,(R Z5671 u100 100),Z1397,Z1397⟩,⟨Z2371,Z6435,Z2371,Z2371⟩,⟨(R u118 Z3211 118),Z7023,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z669,(R (R Z4972 u76 76) u90 90),Z669,Z669⟩,⟨(R u38 Z1724 38),Z5853,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2570 113),Z6580,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3378,Z7151,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R Z7509 u88 88),(R u65 Z68 65)⟩,⟨(R u83 Z950 83),(R Z5227 u90 90),(R u83 Z950 83),(R u83 Z950 83)⟩,⟨Z2107,Z6100,Z2107,Z2107⟩,⟨(R Z2884 u40 40),(R Z6797 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u86 Z281 86),Z3868,Z7651,(R u86 Z281 86)⟩,⟨Z1260,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1260,Z1260⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6310,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3092 u44 44),(R Z6914 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z484,(R Z4822 u90 90),Z484,Z484⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5732 u32 32) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2401,Z6470,Z2401,Z2401⟩,⟨(R u63 Z3238 63),(R Z7052 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z702,(R (R (R Z5010 u32 32) u76 76) u96 96),Z702,Z702⟩,⟨Z1787,(R Z5974 u88 88),Z1787,Z1787⟩,⟨(R u113 (R u83 Z2636 83) 113),Z6657,(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,⟨Z3439,(R (R Z7214 u82 82) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,(R Z7535 u88 88),(R u65 Z129 65)⟩,⟨Z984,(R (R Z5264 u32 32) u96 96),Z984,Z984⟩,⟨Z2136,Z6132,Z2136,Z2136⟩,⟨(R u113 Z2953 113),Z6820,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4209 u32 32) u96 96),Z7702,(R u79 Z340 79)⟩,⟨Z1295,(R Z5568 u90 90),Z1295,Z1295⟩,⟨Z2329,(R Z6355 u88 88),Z2329,Z2329⟩,⟨Z3112,Z6960,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4858 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1495,(R (R Z5749 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u104 Z2494 104),Z6511,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3260 127),Z7096,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z720,(R Z5063 u100 100),Z720,Z720⟩,⟨(R (R Z1840 u40 40) u44 44),Z6006,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2682,Z6708,Z2682,Z2682⟩,⟨Z3493,(R Z7235 u82 82),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R Z7271 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1933 38),Z6043,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u118 Z2781 118),Z6737,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3763,Z7580,(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1058 86),Z5304,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2170,(R Z6184 u82 82),Z2170,Z2170⟩,⟨Z3003,Z6859,Z3003,Z3003⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4552 u32 32) u96 96),Z7765,(R Z400 u88 88)⟩,⟨(R Z1366 u19 19),Z5650,(R Z1366 u19 19),(R Z1366 u19 19)⟩,⟨(R u38 Z2357 38),Z6402,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3175,Z6995,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4923 u76 76) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5821,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),Z6556,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,Z7127,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,Z7485,(R u1 Z38 1)⟩,⟨(R u79 Z793 79),Z5177,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2066 104),Z6071,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2841 127),(R Z6758 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3842,Z7631,(R u65 Z238 65)⟩,⟨Z1192,(R (R Z5462 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u108 Z2217 108),(R Z6211 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3050 127),Z6897,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,(R (R Z4773 u32 32) u96 96),Z7850,Z459⟩,⟨Z1404,(R (R (R Z5710 u32 32) u96 96) u100 100),Z1404,Z1404⟩,⟨Z2381,Z6446,Z2381,Z2381⟩,⟨(R u118 Z3217 118),Z7033,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z682,(R (R (R Z4980 u32 32) u76 76) u96 96),Z682,Z682⟩,⟨(R (R Z1760 u100 100) u102 102),Z5918,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2594,Z6590,Z2594,Z2594⟩,⟨Z3395,Z7169,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,(R Z7514 u88 88),(R u1 Z89 1)⟩,⟨(R u83 Z960 83),(R Z5232 u90 90),(R u83 Z960 83),(R u83 Z960 83)⟩,⟨Z2112,Z6110,Z2112,Z2112⟩,⟨(R u118 Z2896 118),(R Z6803 u88 88),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u86 Z290 86),Z3876,Z7663,(R u86 Z290 86)⟩,⟨Z1280,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1280,Z1280⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6316,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R Z3096 u44 44),Z6943,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4836,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1471,(R (R Z5736 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6480,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),Z7078,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z707,(R (R Z5017 u76 76) u100 100),Z707,Z707⟩,⟨Z1808,Z5982,Z1808,Z1808⟩,⟨Z2657,Z6664,Z2657,Z2657⟩,⟨Z3454,(R Z7218 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z150,Z3719,(R Z7542 u88 88),Z150⟩,⟨Z988,(R Z5270 u100 100),Z988,Z988⟩,⟨Z2144,Z6138,Z2144,Z2144⟩,⟨Z2961,Z6828,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4379 u32 32) u90 90) u96 96),Z7719,(R u79 Z346 79)⟩,⟨Z1299,(R Z5576 u90 90),Z1299,Z1299⟩,⟨Z2339,(R Z6363 u88 88),Z2339,Z2339⟩,⟨(R u108 Z3116 108),Z6970,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4876,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,(R Z5761 u100 100),Z1500,Z1500⟩,⟨(R u49 Z2510 49),Z6522,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),Z7104,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z726 15),Z5069,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1873 38),Z6014,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2694 u100 100),(R Z6717 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3521,(R Z7244 u82 82),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R Z7287 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z754 79),(R (R Z5144 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u54 54),Z6050,(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R (R u38 Z1950 38) u40 40) u54 54)⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6742,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R u1 Z201 1),Z3793,Z7589,(R u1 Z201 1)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z5312,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u108 Z2175 108),(R Z6190 u82 82),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3013 u90 90),Z6871,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4739 u76 76),Z7791,(R u1 Z415 1)⟩,⟨(R u83 Z1375 83),(R (R Z5658 u32 32) u96 96),(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨Z2361,Z6411,Z2361,Z2361⟩,⟨(R Z3198 u54 54),Z7001,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4930 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5828,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),Z6566,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,Z7133,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z7497 u88 88),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5189,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6085,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u127 Z2850 127),Z6783,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u38 Z251 38),Z3854,Z7639,(R u38 Z251 38)⟩,⟨(R Z1205 u22 22),(R Z5514 u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u108 Z2224 108),(R Z6220 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3061 127),(R Z6904 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z472,(R (R Z4802 u32 32) u96 96),Z472,Z472⟩,⟨Z1414,(R (R (R Z5714 u32 32) u96 96) u100 100),Z1414,Z1414⟩,⟨Z2390,Z6454,Z2390,Z2390⟩,⟨Z3222,(R Z7041 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z690,(R (R Z4992 u76 76) u100 100),Z690,Z690⟩,⟨Z1765,Z5956,Z1765,Z1765⟩,⟨(R u113 Z2621 113),Z6599,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,(R (R Z7203 u82 82) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3697,(R Z7521 u88 88),(R u1 Z103 1)⟩,⟨(R u83 (R Z965 u81 81) 83),(R (R Z5247 u32 32) u96 96),(R u83 (R Z965 u81 81) 83),(R u83 (R Z965 u81 81) 83)⟩,⟨Z2121,(R Z6116 u88 88),Z2121,Z2121⟩,⟨(R u49 Z2920 49),Z6808,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3880,Z7684,(R u15 Z309 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5546 u90 90) u100 100),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2302,Z6335,Z2302,Z2302⟩,⟨Z3101,(R Z6949 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R Z510 u90 90),Z4847,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1480,(R (R Z5741 u32 32) u96 96),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6492,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7085 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z712,(R Z5038 u76 76),Z712,Z712⟩,⟨(R Z1813 u100 100),Z5991,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2667,Z6690,Z2667,Z2667⟩,⟨Z3460,(R Z7224 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z159,Z3735,(R Z7554 u88 88),Z159⟩,⟨(R u83 Z1005 83),(R Z5276 u100 100),(R u83 Z1005 83),(R u83 Z1005 83)⟩,⟨Z2154,Z6148,Z2154,Z2154⟩,⟨Z2981,Z6835,Z2981,Z2981⟩⟩,⟨⟨Z359,(R (R (R Z4513 u32 32) u96 96) u100 100),Z7731,Z359⟩,⟨Z1303,(R (R Z5587 u32 32) u96 96),Z1303,Z1303⟩,⟨Z2343,(R Z6368 u88 88),Z2343,Z2343⟩,⟨(R u63 Z3127 63),Z6974,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z579,Z4897,Z579,Z579⟩,⟨Z1519,(R Z5770 u100 100),Z1519,Z1519⟩,⟨(R u49 Z2516 49),Z6532,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3270 63),Z7109,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1880 38),Z6019,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z2699 u100 100),Z6721,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3546,(R Z7249 u82 82),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3604,Z7422,(R u65 Z27 65)⟩,⟨(R u15 Z759 15),(R Z5150 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2004 104),Z6060,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2806,(R Z6749 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z213 1),Z3823,Z7596,(R u1 Z213 1)⟩,⟨(R Z1154 u19 19),(R (R Z5432 u32 32) u96 96),(R Z1154 u19 19),(R Z1154 u19 19)⟩,⟨Z2179,(R Z6195 u82 82),Z2179,Z2179⟩,⟨(R Z3017 u90 90),Z6882,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4750 u76 76),Z7805,(R u65 Z440 65)⟩,⟨(R u83 Z1387 83),(R (R Z5662 u32 32) u96 96),(R u83 Z1387 83),(R u83 Z1387 83)⟩,⟨(R u38 Z2365 38),Z6418,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3202 u54 54),Z7010,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5843,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),Z6571,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3353,Z7142,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3658,(R Z7502 u88 88),(R u65 Z62 65)⟩,⟨Z888,(R Z5222 u90 90),Z888,Z888⟩,⟨Z2083,Z6091,Z2083,Z2083⟩,⟨Z2866,(R Z6793 u88 88),Z2866,Z2866⟩⟩,⟨⟨(R u38 Z265 38),Z3861,Z7644,(R u38 Z265 38)⟩,⟨Z1235,(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),Z1235,Z1235⟩,⟨(R u108 Z2269 108),(R Z6230 u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3071,(R Z6908 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z480,(R (R Z4816 u90 90) u100 100),Z480,Z480⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5728 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2397,Z6459,Z2397,Z2397⟩,⟨(R u63 Z3233 63),(R Z7045 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z694,(R (R (R Z5005 u32 32) u76 76) u96 96),Z694,Z694⟩,⟨Z1782,Z5960,Z1782,Z1782⟩,⟨(R u113 Z2632 113),Z6616,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3433,(R (R Z7207 u82 82) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3704,(R Z7527 u88 88),(R u65 Z118 65)⟩,⟨Z970,(R (R Z5260 u32 32) u96 96),Z970,Z970⟩,⟨Z2131,Z6124,Z2131,Z2131⟩,⟨(R u113 Z2943 113),Z6815,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3885,Z7693,(R u79 Z328 79)⟩,⟨Z1291,(R Z5560 u90 90),Z1291,Z1291⟩,⟨Z2318,(R Z6350 u88 88),Z2318,Z2318⟩,⟨Z3108,(R Z6955 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4854 u32 32) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1491,(R (R Z5745 u32 32) u96 96),Z1491,Z1491⟩,⟨(R Z2477 u44 44),Z6498,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3256 127),(R Z7091 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z716,(R Z5053 u76 76),Z716,Z716⟩,⟨Z1821,Z5996,Z1821,Z1821⟩,⟨Z2671,Z6699,Z2671,Z2671⟩,⟨Z3467,(R Z7229 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z164,Z3747,(R Z7565 u88 88),Z164⟩,⟨Z1023,Z5291,Z1023,Z1023⟩,⟨(R Z2162 u44 44),Z6159,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2988,Z6842,Z2988,Z2988⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4528 u32 32) u96 96),Z7740,(R Z377 u40 40)⟩,⟨Z1307,(R (R Z5604 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2348,(R Z6380 u88 88),Z2348,Z2348⟩,⟨(R u127 Z3152 127),Z6981,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4903,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u86 Z1535 86),(R Z5775 u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2525 113),Z6538,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),Z7115,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5110 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1912,Z6028,Z1912,Z1912⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6727,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3557,(R Z7256 u82 82),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R Z7266 u82 82),(R u1 Z7 1)⟩,⟨(R u79 Z747 79),(R Z5117 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R Z6035 u82 82),Z1923,Z1923⟩,⟨(R u113 Z2743 113),(R Z6734 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3760,Z7575,(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1052 86),Z5297,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2167,(R (R Z6178 u82 82) u88 88),Z2167,Z2167⟩,⟨Z2994,Z6852,Z2994,Z2994⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4543 u32 32) u96 96),Z7756,(R u104 Z392 104)⟩,⟨Z1345,(R Z5613 u100 100),Z1345,Z1345⟩,⟨(R u38 Z2353 38),(R Z6391 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3164 127),Z6991,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4916 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5788 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z6548,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,Z7122,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3637,Z7452,Z35⟩,⟨(R u15 Z767 15),Z5166,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2029,Z6067,Z2029,Z2029⟩,⟨(R u127 Z2834 127),(R Z6754 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,Z7606,(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),(R (R Z5459 u32 32) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2189,(R Z6202 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z6891,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4766,Z7837,(R u65 Z450 65)⟩,⟨Z1398,Z5681,Z1398,Z1398⟩,⟨Z2377,Z6436,Z2377,Z2377⟩,⟨(R u118 Z3212 118),Z7024,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z671,(R (R Z4975 u76 76) u90 90),Z671,Z671⟩,⟨(R u38 Z1725 38),Z5858,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6586,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3392,Z7159,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R Z7511 u88 88),(R u65 Z70 65)⟩,⟨(R u83 Z951 83),(R Z5228 u90 90),(R u83 Z951 83),(R u83 Z951 83)⟩,⟨Z2108,(R Z6102 u82 82),Z2108,Z2108⟩,⟨(R (R Z2885 u40 40) u54 54),(R Z6798 u88 88),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨Z284,Z3873,Z7656,Z284⟩,⟨Z1273,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1273,Z1273⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6311,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3093,(R Z6916 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z485,(R Z4825 u90 90),Z485,Z485⟩,⟨Z1447,(R (R Z5733 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6472,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),Z7071,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z703,(R (R (R Z5011 u32 32) u76 76) u96 96),Z703,Z703⟩,⟨Z1788,(R Z5975 u88 88),Z1788,Z1788⟩,⟨Z2647,Z6659,Z2647,Z2647⟩,⟨Z3445,(R Z7215 u82 82),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3713,(R Z7536 u88 88),(R u83 (R u65 Z130 65) 83)⟩,⟨Z985,(R (R Z5265 u32 32) u96 96),Z985,Z985⟩,⟨Z2141,Z6134,Z2141,Z2141⟩,⟨(R u113 Z2955 113),Z6823,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4211 u32 32) u96 96),Z7704,(R u79 Z341 79)⟩,⟨Z1296,(R Z5569 u90 90),Z1296,Z1296⟩,⟨Z2330,(R Z6356 u88 88),Z2330,Z2330⟩,⟨(R u108 Z3113 108),Z6961,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4860 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1496,(R (R Z5750 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6512,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3261 127),Z7097,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z721,Z5065,Z721,Z721⟩,⟨(R (R Z1843 u40 40) u44 44),Z6007,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2684,Z6713,Z2684,Z2684⟩,⟨Z3495,(R Z7237 u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,(R Z7279 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R (R Z5140 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1942 38),(R Z6046 u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6738,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3764,Z7584,(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1075 u81 81),Z5306,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2172,(R Z6186 u82 82),Z2172,Z2172⟩,⟨Z3005,Z6860,Z3005,Z3005⟩⟩,⟨⟨Z406,Z4684,Z7767,Z406⟩,⟨(R u83 Z1369 83),(R (R (R Z5653 u32 32) u96 96) u100 100),(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨Z2358,Z6406,Z2358,Z2358⟩,⟨Z3177,Z6997,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),(R Z4925 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5823,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6558,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3321,Z7128,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R Z7489 u88 88),(R u1 Z39 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z5184,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u104 Z2076 104),Z6072,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2846 127),(R Z6760 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,Z7633,(R u65 Z239 65)⟩,⟨Z1201,(R (R Z5463 u32 32) u96 96),Z1201,Z1201⟩,⟨(R u108 Z2218 108),(R Z6212 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3051 127),Z6898,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z460,(R Z4774 u100 100),Z460,Z460⟩,⟨Z1408,(R (R (R Z5711 u32 32) u96 96) u100 100),Z1408,Z1408⟩,⟨Z2384,Z6448,Z2384,Z2384⟩,⟨(R u118 Z3218 118),Z7035,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z683,(R Z4987 u76 76),Z683,Z683⟩,⟨(R (R Z1761 u100 100) u102 102),Z5938,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2595 49),Z6591,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3399,Z7171,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3683,(R Z7516 u88 88),(R u1 Z90 1)⟩,⟨(R u83 Z961 83),(R Z5234 u90 90),(R u83 Z961 83),(R u83 Z961 83)⟩,⟨Z2113,Z6112,Z2113,Z2113⟩,⟨(R u118 (R u104 Z2897 104) 118),(R Z6805 u88 88),(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩⟩,⟨⟨(R Z295 u102 102),Z3877,Z7674,(R Z295 u102 102)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5543 u90 90) u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6318,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R Z3097 u44 44),(R Z6946 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z507 u76 76),Z4837,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1473,(R (R Z5737 u32 32) u96 96),Z1473,Z1473⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6482,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7082 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z708,(R (R Z5020 u76 76) u100 100),Z708,Z708⟩,⟨Z1809,Z5983,Z1809,Z1809⟩,⟨Z2664,Z6670,Z2664,Z2664⟩,⟨Z3455,(R Z7219 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z152,Z3721,(R Z7543 u88 88),Z152⟩,⟨Z989,(R Z5271 u100 100),Z989,Z989⟩,⟨Z2145,Z6139,Z2145,Z2145⟩,⟨Z2965,Z6829,Z2965,Z2965⟩⟩,⟨⟨Z349,(R (R (R Z4380 u32 32) u90 90) u96 96),Z7720,Z349⟩,⟨Z1300,(R Z5577 u90 90),Z1300,Z1300⟩,⟨Z2340,(R Z6364 u88 88),Z2340,Z2340⟩,⟨(R u108 Z3117 108),Z6971,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z562 u76 76),Z4879,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1506,(R Z5766 u100 100),Z1506,Z1506⟩,⟨(R u49 Z2511 49),Z6523,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),Z7106,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5088 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1874 38),Z6015,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2695,Z6718,Z2695,Z2695⟩,⟨Z3525,(R Z7245 u82 82),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R Z7289 u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z755 79),(R (R Z5145 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,Z6052,Z1977,Z1977⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6744,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,Z7591,(R u1 Z206 1)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R (R (R Z5420 u32 32) u90 90) u96 96),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R u108 Z2176 108),(R Z6191 u82 82),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3014 u90 90),Z6873,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4740 u32 32) u76 76) u96 96),Z7793,(R u1 Z426 1)⟩,⟨(R u83 Z1376 83),(R (R Z5659 u32 32) u96 96),(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨(R u38 Z2362 38),Z6412,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3199 u54 54),Z7005,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4932 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5830,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),Z6567,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,Z7134,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R Z7498 u88 88),(R u1 Z43 1)⟩,⟨(R Z885 u22 22),(R (R Z5211 u32 32) u96 96),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6087,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2852 127),Z6784,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u38 Z256 38),Z3858,Z7640,(R u38 Z256 38)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5518 u90 90),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u108 Z2225 108),(R Z6222 u82 82),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3062 127),(R Z6905 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z473,(R Z4813 u90 90),Z473,Z473⟩,⟨(R Z1420 u32 32),(R (R (R Z5715 u32 32) u96 96) u100 100),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2393,Z6455,Z2393,Z2393⟩,⟨(R u118 Z3223 118),(R Z7042 u82 82),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z691,(R Z4998 u76 76),Z691,Z691⟩,⟨Z1770,Z5957,Z1770,Z1770⟩,⟨(R u113 Z2622 113),Z6600,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,(R (R Z7204 u82 82) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3699,(R Z7522 u88 88),(R u65 Z115 65)⟩,⟨(R u83 (R Z966 u81 81) 83),(R Z5248 u100 100),(R u83 (R Z966 u81 81) 83),(R u83 (R Z966 u81 81) 83)⟩,⟨Z2122,Z6119,Z2122,Z2122⟩,⟨(R u49 Z2921 49),Z6809,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3881,Z7686,(R u15 Z315 15)⟩,⟨(R Z1287 u81 81),(R (R Z5547 u90 90) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2303,Z6336,Z2303,Z2303⟩,⟨(R u108 Z3105 108),(R Z6950 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4849 u32 32) u96 96) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1482,(R (R Z5742 u32 32) u96 96),Z1482,Z1482⟩,⟨Z2454,Z6494,Z2454,Z2454⟩,⟨(R u127 Z3253 127),(R Z7086 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z713,(R Z5047 u76 76),Z713,Z713⟩,⟨(R Z1814 u100 100),Z5992,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2668,Z6691,Z2668,Z2668⟩,⟨Z3462,(R Z7226 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z160,Z3738,(R Z7556 u88 88),Z160⟩,⟨(R u83 Z1006 83),Z5285,(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨Z2155,Z6155,Z2155,Z2155⟩,⟨Z2984,Z6836,Z2984,Z2984⟩⟩,⟨⟨Z365,(R (R (R Z4515 u32 32) u96 96) u100 100),Z7733,Z365⟩,⟨Z1304,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1304,Z1304⟩,⟨Z2344,(R Z6371 u88 88),Z2344,Z2344⟩,⟨(R u63 Z3128 63),Z6976,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z582,Z4899,Z582,Z582⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z5771 u100 100),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u49 Z2517 49),Z6534,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3272 63),Z7110,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5105 u90 90) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1891,Z6020,Z1891,Z1891⟩,⟨Z2700,Z6722,Z2700,Z2700⟩,⟨Z3547,(R Z7251 u82 82),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,Z7444,(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R Z5152 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2006 104),Z6062,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2814 63),(R (R Z6750 u82 82) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3826,Z7597,(R u65 Z221 65)⟩,⟨(R Z1155 u19 19),(R (R Z5443 u32 32) u96 96),(R Z1155 u19 19),(R Z1155 u19 19)⟩,⟨Z2180,(R Z6196 u82 82),Z2180,Z2180⟩,⟨Z3018,(R Z6884 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),(R Z4754 u90 90),Z7807,(R u65 Z441 65)⟩,⟨Z1390,(R Z5665 u100 100),Z1390,Z1390⟩,⟨(R u38 Z2366 38),Z6426,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3203 u54 54),Z7012,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4964 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5846,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2551 49),Z6572,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,Z7144,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R Z7503 u88 88),(R u65 Z63 65)⟩,⟨(R Z889 u22 22),(R Z5223 u90 90),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2084,Z6092,Z2084,Z2084⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z6794 u88 88),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R Z268 u22 22),Z3862,Z7646,(R Z268 u22 22)⟩,⟨Z1236,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1236,Z1236⟩,⟨(R u108 Z2271 108),(R Z6231 u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3073,(R Z6909 u82 82),Z3073,Z3073⟩⟩,⟨⟨Z481,(R Z4818 u90 90),Z481,Z481⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5729 u32 32) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2398 u102 102),Z6460,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3234 63),(R Z7047 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z695,(R (R (R Z5006 u32 32) u76 76) u96 96),Z695,Z695⟩,⟨Z1783,(R Z5962 u82 82),Z1783,Z1783⟩,⟨(R u113 (R u83 Z2633 83) 113),Z6619,(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,⟨Z3434,(R (R Z7209 u82 82) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3706,(R Z7528 u88 88),(R u83 (R u65 Z126 65) 83)⟩,⟨Z981,(R (R Z5261 u32 32) u96 96),Z981,Z981⟩,⟨Z2133,Z6128,Z2133,Z2133⟩,⟨(R u113 Z2946 113),Z6817,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4008 u32 32) u96 96),Z7694,(R u79 Z331 79)⟩,⟨Z1292,(R Z5561 u90 90),Z1292,Z1292⟩,⟨Z2319,(R Z6351 u88 88),Z2319,Z2319⟩,⟨(R u108 Z3109 108),(R Z6956 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4855 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1492,(R (R Z5746 u32 32) u96 96),Z1492,Z1492⟩,⟨(R Z2478 u40 40),Z6499,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3257 127),(R Z7092 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z717,(R Z5054 u76 76),Z717,Z717⟩,⟨Z1822,Z5998,Z1822,Z1822⟩,⟨Z2672,Z6700,Z2672,Z2672⟩,⟨Z3488,(R Z7230 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z165,Z3749,Z7567,Z165⟩,⟨(R Z1044 u22 22),Z5292,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u108 Z2163 108),Z6160,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2989,Z6844,Z2989,Z2989⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4532 u32 32) u96 96),Z7744,(R Z378 u40 40)⟩,⟨Z1308,(R (R Z5605 u32 32) u96 96),Z1308,Z1308⟩,⟨Z2349,(R Z6386 u88 88),Z2349,Z2349⟩,⟨(R u127 Z3153 127),Z6982,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4904 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1536,(R Z5779 u100 100),Z1536,Z1536⟩,⟨(R u113 Z2526 113),Z6539,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),Z7117,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5111 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1918 u102 102),Z6030,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6728,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3559,(R Z7259 u82 82),Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39455 ok39455)
