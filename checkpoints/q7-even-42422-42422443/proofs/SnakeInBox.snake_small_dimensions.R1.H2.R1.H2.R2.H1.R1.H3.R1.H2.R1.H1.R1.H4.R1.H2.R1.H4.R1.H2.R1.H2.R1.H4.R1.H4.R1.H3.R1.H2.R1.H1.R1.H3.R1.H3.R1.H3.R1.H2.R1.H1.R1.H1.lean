import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s35202 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522845) (lf 90117) (lf 90117)) (node (lf 1564815) (lf 981897981551394894) (lf 1564815) (lf 1564815)) (node (lf 59929625501773) (lf 136347495694412) (lf 59929625501773) (lf 59929625501773)) (node (lf 13429788193594314408012) (lf 7674584201973245181964) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 11476770955) (lf 3424585) (lf 11476770955) (lf 11476770955)) (node (lf 1053944579064422562) (lf 1116971880478933008) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410953375891) (lf 1004418175020449804) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 107763145768996) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570453523) (lf 3277173) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 927827291588378652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398229021) (lf 114355585286192) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615675) (lf 990906273405468720) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 12885426211) (lf 10537361555) (lf 10537361555)) (node (lf 35737953509409) (lf 786516) (lf 35737953509409) (lf 35737953509409)) (node (lf 7852564517) (lf 1004418179583852624) (lf 7852564517) (lf 7852564517)) (node (lf 2056415) (lf 990902981850005578) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1335431) (lf 3326247) (lf 1335431) (lf 1335431)) (node (lf 12953329821) (lf 1080983770423492698) (lf 12953329821) (lf 12953329821)) (node (lf 113813078204559) (lf 136347495694420) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 7305757406889440149516) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720907) (lf 3293521) (lf 86321394720907) (lf 86321394720907)) (node (lf 855780147877691534) (lf 117657945423896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248672326) (lf 1004406080929234964) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712114419) (lf 1098986072224727076) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182728842672787832836) (lf 3441021) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 67624059232307) (lf 119858445107246) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103053766813) (lf 120952655151160) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366109) (lf 9002902918560800620594) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127537679366701088780) (lf 16107044899) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 138554572243056) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 1062977062656868447) (lf 16577798375) (lf 16577798375)) (node (lf 8657969249) (lf 1062977068562481256) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11074117765) (lf 3162419) (lf 11074117765) (lf 11074117765)) (node (lf 1315106069256880132) (lf 9297861653864642740240) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 53331750412305) (lf 12818571320) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722499121) (lf 8117504218126684389388) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11745239183) (lf 3473755) (lf 11745239183) (lf 11745239183)) (node (lf 12550856883) (lf 9298086838244058185752) (lf 12550856883) (lf 12550856883)) (node (lf 16644751512) (lf 860278799299035172) (lf 16644751512) (lf 16644751512)) (node (lf 7986667575) (lf 990899681570291754) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 927848735286345744) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 105565599039546) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738600452128) (lf 111063829307466) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 141304224719037) (lf 129755526299704) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914386137229) (lf 963877534318641198) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035941177349128326) (lf 1080963973644025910) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175145191) (lf 107763279904776) (lf 16175145191) (lf 16175145191)) (lf 3293443))) (node (node (node (lf 13356032135) (lf 3178813) (lf 13356032135) (lf 13356032135)) (node (lf 15637733541) (lf 819734303461523472) (lf 15637733541) (lf 15637733541)) (node (lf 131955422773392) (lf 129749620613128) (lf 131955422773392) (lf 131955422773392)) (node (lf 1085498367919587536) (lf 882808890990231572) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 82209907429028706310520840) (lf 3309923) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 16443220117) (lf 113260167282716) (lf 16443220117) (lf 16443220117)) (node (lf 120410684874907) (lf 891817740720455718) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950943288) (lf 891816085010481200) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 31337759301653) (lf 878297595318222876) (lf 31337759301653) (lf 31337759301653)) (node (lf 139100906021021) (lf 136352327729216) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 129755526299743) (lf 1925351) (lf 1925351)) (node (lf 1056879) (lf 990899682778251324) (lf 1056879) (lf 1056879))) (node (node (lf 778267) (lf 981891933633462330) (lf 778267) (lf 778267)) (node (lf 99740291233316286277107722) (lf 1080969471202164800) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726059) (lf 108864805060616) (lf 15906726059) (lf 15906726059)) (lf 3440913)))) (node (node (node (node (lf 90119) (lf 3473695) (lf 90119) (lf 90119)) (node (lf 2214830105) (lf 119859854393428) (lf 2214830105) (lf 2214830105)) (node (lf 12249124504285802504266) (lf 113256140800078) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104396091621) (lf 76969572433932) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476885643) (lf 3244363) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 702645109854011416) (lf 1433647) (lf 1433647)) (node (lf 981902380672499858) (lf 1044957718492545036) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867123) (lf 846766893926121508) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 963856088607408156) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555767837) (lf 134155384815664) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599019) (lf 1098999263142838320) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627475) (lf 622627) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288176160) (lf 14362083414) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15638241445) (lf 1044957723055947856) (lf 15638241445) (lf 15638241445)) (node (lf 2023615) (lf 945870284111102032) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597579) (lf 3309867) (lf 1597579) (lf 1597579)) (node (lf 864779649611399312) (lf 136352529055840) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 8781650092566125297806) (lf 1117010363385905238) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943823) (lf 891820487754694668) (lf 16040943823) (lf 16040943823))) (node (node (lf 79174300680324) (lf 3277139) (lf 79174300680324) (lf 79174300680324)) (node (lf 8781505959233624260750) (lf 136349643374616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134471) (lf 891794096455729172) (lf 14430134471) (lf 14430134471)) (node (lf 16712114405) (lf 107763279986726) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182981046451145187332) (lf 3408255) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 94905178124558541550665754) (lf 138550143057966) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297944732) (lf 107764958855228) (lf 138553297944732) (lf 138553297944732)) (node (lf 114852675792889672658419804) (lf 9003056040948131495986) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736230924) (lf 16643981347) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125357547602052) (lf 95663149383726) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911015) (lf 1099008059235991647) (lf 16040911015) (lf 16040911015)) (node (lf 17249050865) (lf 8707800060372300988486) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221798021) (lf 3309875) (lf 13221798021) (lf 13221798021)) (node (lf 1876133) (lf 105562780467216) (lf 1876133) (lf 1876133)) (node (lf 5436448785) (lf 81370235961352) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991998988336) (lf 8707809035685718540300) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 11745222791) (lf 3342685) (lf 11745222791) (lf 11745222791)) (node (lf 16308986035) (lf 1134990677303263256) (lf 16308986035) (lf 16308986035)) (node (lf 1794139) (lf 107763146154020) (lf 1794139) (lf 1794139)) (node (lf 16712130743) (lf 8560226092389193351210) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 107212048171024) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 119859250413626) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 114362363404368) (lf 843877) (lf 843877)) (node (lf 139104664527069) (lf 945870276460675128) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6936696433977169445004) (lf 1116999921649516590) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5436399625) (lf 963872581281824826) (lf 5436399625) (lf 5436399625)) (node (lf 16712016101) (lf 13153730568) (lf 16712016101) (lf 16712016101)) (lf 3482023))) (node (node (node (lf 1677795333) (lf 3375425) (lf 1677795333) (lf 1677795333)) (node (lf 15570616484) (lf 9298023783451228373008) (lf 15570616484) (lf 15570616484)) (node (lf 1728595) (lf 1004384090159480844) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 8560136008302017871892) (lf 1990771) (lf 1990771))) (node (node (lf 114908697059469) (lf 3244397) (lf 114908697059469) (lf 114908697059469)) (node (lf 134153036513428) (lf 10469769244) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956933029675162) (lf 1044940128051331110) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710125199416) (lf 1098981670956531760) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330428900450345598996) (lf 107212853477404) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16980091037) (lf 14362001484) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 134155385471092) (lf 1990891) (lf 1990891)) (node (lf 1007711) (lf 8707800054874742849596) (lf 1007711) (lf 1007711))) (node (node (lf 1319067) (lf 113262784528460) (lf 1319067) (lf 1319067)) (node (lf 129206509461643) (lf 113256140750924) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 127556503011336) (lf 16846250155) (lf 16846250155)) (lf 3178773)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 138551552344148) (lf 2214797329) (lf 2214797329)) (node (lf 100949364644900102929465358) (lf 1080977167783559246) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554573168874) (lf 7674647252368028483596) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 9297861658262689251352) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327672045651) (lf 1099000914021089292) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306045013) (lf 7674692301558441803812) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14161240211) (lf 3506553) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220062870) (lf 1134992876326617116) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725718556749) (lf 1004423675128807474) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846315707) (lf 882808893003497522) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698373275) (lf 13826023502) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231151776) (lf 14630518874) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443547845) (lf 1004423677276291154) (lf 16443547845) (lf 16443547845)) (node (lf 2105473) (lf 1098992671441977424) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1089541) (lf 3457327) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 83572547584016) (lf 417827) (lf 417827)) (node (lf 5436465229) (lf 1135026961187078234) (lf 5436465229) (lf 5436465229)) (node (lf 16040714415) (lf 990899679557025804) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 3490133) (lf 1171471) (lf 1171471)) (node (lf 62126769446929) (lf 8043618169236979400728) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430036119) (lf 1004417076045676564) (lf 14430036119) (lf 14430036119)) (node (lf 8121147507) (lf 8117504232420335550502) (lf 8121147507) (lf 8121147507))) (node (node (lf 86321931657349) (lf 878285499884830736) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916399648923) (lf 113261912113206) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 1004423675799896124) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 1062952873400696888) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914386186381) (lf 16912449571) (lf 103914386186381) (lf 103914386186381)) (node (lf 5839118407) (lf 981880382721572910) (lf 5839118407) (lf 5839118407)) (node (lf 9076870068535266164902) (lf 107761534861320) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17248952513) (lf 8707854109065387671632) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617319431) (lf 3473719) (lf 2617319431) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 117657408552976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7584096337) (lf 13153853448) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107217) (lf 882795696850501652) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 26939175854093) (lf 3440993) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685041829) (lf 1080947480969609240) (lf 12685041829) (lf 12685041829)) (node (lf 104576584825608357357961242) (lf 1004423674189283364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 1062947375842476080) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429659287) (lf 878297595049787416) (lf 14429659287) (lf 14429659287)) (node (lf 1423172670715281436) (lf 138550948364346) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 942183) (lf 120959433957468) (lf 942183) (lf 942183)) (node (lf 9445872513900345131228) (lf 1098992666072973368) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414155484147122316) (lf 927848737836482614) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 180325276237832) (lf 1135009369001033786) (lf 180325276237832) (lf 180325276237832)) (node (lf 8255283307) (lf 1098976173398310920) (lf 8255283307) (lf 8255283307)) (lf 3227913))) (node (node (node (lf 1812045835) (lf 3506497) (lf 1812045835) (lf 1812045835)) (node (lf 58827831894059) (lf 79171280273424) (lf 58827831894059) (lf 58827831894059)) (node (lf 63228026216531) (lf 107764958461964) (lf 63228026216531) (lf 63228026216531)) (node (lf 7718199347) (lf 945863683820109844) (lf 7718199347) (lf 7718199347))) (node (node (lf 114358941237388) (lf 3375473) (lf 114358941237388) (lf 114358941237388)) (node (lf 1499191) (lf 837755299040804892) (lf 1499191) (lf 1499191)) (node (lf 53332555817045) (lf 107763548807210) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956283625) (lf 115461874925616) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 87971199107220) (lf 11677491246) (lf 87971199107220) (lf 87971199107220)) (node (lf 516151) (lf 16643981388) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 1098987168514957382) (lf 1990819) (lf 1990819)) (node (lf 115457138689183988937637950) (lf 909835989533933638) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826977) (lf 10939531340) (lf 1826977) (lf 1826977)) (node (lf 1053962173196812426) (lf 136347495596108) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930667) (lf 1044949469739221000) (lf 68727060930667) (lf 68727060930667)) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 1335429) (lf 1335429)) (node (lf 6509830161) (lf 1080981571400237142) (lf 6509830161) (lf 6509830161)) (node (lf 114912858300559) (lf 1080981565829988436) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 909804095509299212) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797105876965343236) (lf 3440975) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91277957943849737030778894) (lf 105563317338136) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1531274456545771540) (lf 1004396185324437524) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 13724918087124272316500) (lf 936856485639094308) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 46730922074131) (lf 3342715) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524816023577) (lf 11677564974) (lf 66524816023577) (lf 66524816023577)) (node (lf 105181121531399715726983244) (lf 13154115640) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2072701) (lf 945863685833375794) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 14362894422) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 16107044960) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1044957723861254236) (lf 7047274567) (lf 7047274567)) (node (lf 8658067521) (lf 1098993770953605202) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409392645) (lf 3211569) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 85771570872336) (lf 1466531) (lf 1466531)) (node (lf 6510223439) (lf 1135043453861691488) (lf 6510223439) (lf 6510223439)) (node (lf 62129856913457) (lf 7674737324360576057356) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3154239499) (lf 3473751) (lf 3154239499) (lf 3154239499)) (node (lf 1369155863667154960) (lf 981868287690899480) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 9076798001593970114710) (lf 1044916484390510612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896983) (lf 882803394908405802) (lf 7986896983) (lf 7986896983))) (node (node (lf 702645114753925252) (lf 13087408144) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 138001260109979) (lf 12214599734) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 108864805060671) (lf 1827035) (lf 1827035)) (node (lf 139105067180221) (lf 114362363281464) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506840682645) (lf 878301994572759086) (lf 121506840682645) (lf 121506840682645)) (node (lf 127008023109831) (lf 100062001266742) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032805) (lf 846758097832804360) (lf 8121032805) (lf 8121032805)) (node (lf 3219847) (lf 9003074078436385194076) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 11208351879) (lf 11208351879)) (node (lf 12282290311) (lf 136349106503696) (lf 12282290311) (lf 12282290311)) (node (lf 101553901350691461298487312) (lf 122609640030216) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 141303419347153) (lf 1062930883168043028) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 44533509398541) (lf 3539297) (lf 44533509398541) (lf 44533509398541)) (node (lf 16443138213) (lf 100066027552796) (lf 16443138213) (lf 16443138213)) (node (lf 121510733439131) (lf 105014500982822) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528440393785) (lf 114354578456624) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14429642887) (lf 10469269532) (lf 14429642887) (lf 14429642887)) (node (lf 12953559227) (lf 117660629778496) (lf 12953559227) (lf 12953559227)) (node (lf 1925349) (lf 127556503011423) (lf 1925349) (lf 1925349)) (node (lf 9335178535360133824700) (lf 1099008059235991608) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 270351) (lf 107214598307894) (lf 270351) (lf 270351)) (node (lf 50033081294923) (lf 105559559405632) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181262891) (lf 909830483788398600) (lf 7181262891) (lf 7181262891)) (lf 3260685))) (node (node (node (lf 5033385995) (lf 3211591) (lf 5033385995) (lf 5033385995)) (node (lf 102816082649227) (lf 79171280338960) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438002440724053245970) (lf 1004413776973873164) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 1098986071150985236) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 3506545) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 981870486714155036) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398294605) (lf 122608163455024) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153058410315284712) (lf 134153572876336) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6107144219) (lf 12214362166) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 13825212494) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 1044957722653294666) (lf 7852597349) (lf 7852597349)) (node (lf 2105567) (lf 1062958376864809030) (lf 2105567) (lf 2105567))) (node (node (lf 1826971) (lf 138546787221539) (lf 1826971) (lf 1826971)) (node (lf 44535388921869) (lf 119853210615884) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727060930637) (lf 6936642381429482881036) (lf 68727060930637) (lf 68727060930637)) (lf 3375389))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 155653) (lf 155653)) (node (lf 1826959) (lf 113260637192270) (lf 1826959) (lf 1826959)) (node (lf 51132727140365) (lf 138546787385420) (lf 51132727140365) (lf 51132727140365)) (node (lf 13429788191944845590604) (lf 8560027917512914272268) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13624254603) (lf 3457353) (lf 13624254603) (lf 13624254603)) (node (lf 1053937981793255562) (lf 1134986279256850448) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605092909203) (lf 990868890211549196) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 936838887815643172) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 3309941) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 981870486714220572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 122609640030256) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255135803) (lf 1098992666072973360) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 12886237248) (lf 10537361547) (lf 10537361547)) (node (lf 70922862534705) (lf 16107044948) (lf 70922862534705) (lf 70922862534705)) (node (lf 15906709733) (lf 990906280049344592) (lf 15906709733) (lf 15906709733)) (node (lf 2056383) (lf 1044946177378549834) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597575) (lf 3162411) (lf 1597575) (lf 1597575)) (node (lf 10805780625) (lf 1135026965952036954) (lf 10805780625) (lf 10805780625)) (node (lf 131405532684431) (lf 138546787385428) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194343) (lf 7674692288364302270476) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720901) (lf 3162451) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260774) (lf 119856968712216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12617996332616565440534) (lf 107764958527508) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980549875) (lf 8117504231320823922724) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182981046451145187346) (lf 3539325) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 33539064422427) (lf 11677728814) (lf 33539064422427) (lf 33539064422427)) (node (lf 16913244378) (lf 122610311200824) (lf 16913244378) (lf 16913244378)) (node (lf 68727329366077) (lf 9002920932959310135346) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280084) (lf 16107462768) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 138555109113976) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 1062977070374420584) (lf 15638257863) (lf 15638257863)) (node (lf 8657969217) (lf 1099005865581510760) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221601413) (lf 3195187) (lf 13221601413) (lf 13221601413)) (node (lf 1315106069256880132) (lf 95667175669776) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 62127843434513) (lf 13154902111) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 8560226075896518934540) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13892722831) (lf 3178845) (lf 13892722831) (lf 13892722831)) (node (lf 12282388627) (lf 981868287690965016) (lf 12282388627) (lf 12282388627)) (node (lf 16644751512) (lf 1004393987374891044) (lf 16644751512) (lf 16644751512)) (node (lf 16712130803) (lf 1044942877098836010) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838675991) (lf 963877532305375248) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 12482871354) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450695200) (lf 111063828521034) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224653533) (lf 134153572876344) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572181645) (lf 981891932828155950) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035945575395639430) (lf 864793389479493690) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712016103) (lf 107763548373000) (lf 16712016103) (lf 16712016103)) (lf 3318163))) (node (node (node (lf 891803995751956615) (lf 3277117) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1360036) (lf 7084387473004291375120) (lf 1360036) (lf 1360036)) (node (lf 131955422773392) (lf 129757338238984) (lf 131955422773392) (lf 131955422773392)) (node (lf 1153054011731837136) (lf 7305757411287486660628) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 82209907429036952849072140) (lf 3342691) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16443023509) (lf 10469670940) (lf 16443023509) (lf 16443023509)) (node (lf 138003407855771) (lf 945860936248999974) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872528070710259515448) (lf 990895278289027120) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 18143619751945) (lf 878304192388087836) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559197) (lf 138551351017536) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 129757338959980) (lf 1990887) (lf 1990887)) (node (lf 1056863) (lf 1044942878306795580) (lf 1056863) (lf 1056863))) (node (node (lf 188431) (lf 107214866743354) (lf 188431) (lf 188431)) (node (lf 99740291233317385788735498) (lf 1135012667535917120) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 111063828348936) (lf 16040943819) (lf 16040943819)) (lf 3457297)))) (node (node (node (node (lf 155655) (lf 3490079) (lf 155655) (lf 155655)) (node (lf 2214830097) (lf 10939531348) (lf 2214830097) (lf 2214830097)) (node (lf 12249052440094493458444) (lf 963883576398102606) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1135039063399416036) (lf 107761535156236) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624369291) (lf 3260747) (lf 13624369291) (lf 13624369291)) (node (lf 26941189349415) (lf 7600761203478323494936) (lf 26941189349415) (lf 26941189349415)) (node (lf 1089988771729391762) (lf 1062926485121916940) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329415253) (lf 107763145834532) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013723795) (lf 3408249) (lf 12013723795) (lf 12013723795)) (node (lf 855784546461073558) (lf 981870487116922908) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725987057741) (lf 107764958773298) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599003) (lf 1099008059235991600) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111123) (lf 622659) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268019740704) (lf 131955757547606) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443613413) (lf 1062972121565462608) (lf 16443613413) (lf 16443613413)) (node (lf 1958111) (lf 990906280384888912) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335443) (lf 3326251) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 138549404860512) (lf 303139) (lf 303139)) (node (lf 8781650092566125265038) (lf 1135024762163822678) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943791) (lf 909834886264209420) (lf 16040943791) (lf 16040943791))) (node (node (lf 85771571798154) (lf 3293523) (lf 85771571798154) (lf 85771571798154)) (node (lf 35737416622097) (lf 138548666662936) (lf 35737416622097) (lf 35737416622097)) (node (lf 16577650899) (lf 1004411578487455764) (lf 16577650899) (lf 16577650899)) (node (lf 16980549861) (lf 882803394639970342) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321931657363) (lf 3473791) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550600218) (lf 102266795671606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553297944732) (lf 107764756766780) (lf 138553297944732) (lf 138553297944732)) (node (lf 114852675792889672658419772) (lf 9003074055346641010738) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86322065875085) (lf 16644333688) (lf 86322065875085) (lf 86322065875085)) (node (lf 125357547602052) (lf 95663954690094) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781959) (lf 1099008066416705644) (lf 16577781959) (lf 16577781959)) (node (lf 17249050817) (lf 8707854103567829532742) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 882795696851353733) (lf 3326259) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1368103) (lf 9664299024) (lf 1368103) (lf 1368103)) (node (lf 62128917192781) (lf 122605478772744) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225898279995991730552880) (lf 8707908114877520871436) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13892706439) (lf 3318163) (lf 13892706439) (lf 13892706439)) (node (lf 133603213631667) (lf 963853889584152600) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 122608701177892) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880279) (lf 97860293378096) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893331) (lf 1080971122617221136) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311931) (lf 12483035194) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 122609506746448) (lf 876645) (lf 876645)) (node (lf 139104664527037) (lf 990906273405468728) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117288054694580748428) (lf 1135014320159031342) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7047012361) (lf 981886979791339578) (lf 7047012361) (lf 7047012361)) (node (lf 16712081641) (lf 120952453464072) (lf 16712081641) (lf 16712081641)) (lf 3383707))) (node (node (node (lf 1677860873) (lf 3408193) (lf 1677860873) (lf 1677860873)) (node (lf 1900710) (lf 927820693310636048) (lf 1900710) (lf 1900710)) (node (lf 50033618231379) (lf 738667311078342668) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 8707709960891962720276) (lf 7852679251) (lf 7852679251))) (node (node (lf 114909770817677) (lf 3309933) (lf 114909770817677) (lf 114909770817677)) (node (lf 134152365310100) (lf 131951865233436) (lf 134152365310100) (lf 134152365310100)) (node (lf 9224371956933029609626) (lf 1044926379995160614) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554793) (lf 108864805060656) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330428900450345598984) (lf 1135014318951071772) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1135012671898730652) (lf 14630469708) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925315) (lf 990900776048754758) (lf 1925315) (lf 1925315)) (node (lf 974959) (lf 9002947960054632546364) (lf 974959) (lf 974959))) (node (node (lf 1319063) (lf 13086916684) (lf 1319063) (lf 1319063)) (node (lf 1053962173398212802) (lf 119852807913548) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15772246187) (lf 129755526299656) (lf 15772246187) (lf 15772246187)) (lf 3277077)))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 1106053) (lf 1106053)) (node (lf 4362346521) (lf 981902379597906006) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644900102929432590) (lf 1117005965339394126) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554371817700) (lf 9002812825677532119052) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 15944059559947) (lf 3457357) (lf 15944059559947) (lf 15944059559947)) (node (lf 91276186993368266130636814) (lf 95667712540696) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 51132995624981) (lf 1004392886789505044) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329300565) (lf 8560136017098110894116) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14161436819) (lf 3539321) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558553) (lf 100067235512366) (lf 35737953558553) (lf 35737953558553)) (node (lf 51132995575837) (lf 1044932977064927282) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846250203) (lf 891820490304831538) (lf 16846250203) (lf 16846250203))) (node (node (lf 8043618171440365453450) (lf 1335380) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231151776) (lf 131956025983066) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443547813) (lf 1044950569250971730) (lf 16443547813) (lf 16443547813)) (node (lf 8658067577) (lf 990907379896516690) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 872488965) (lf 3506479) (lf 872488965) (lf 872488965)) (node (lf 1351843) (lf 7084234350616960499728) (lf 1351843) (lf 1351843)) (node (lf 53331750412365) (lf 9298239996915272777818) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855513644349823500462) (lf 1044942875085570060) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973575) (lf 3359063) (lf 1140973575) (lf 1140973575)) (node (lf 1369129474381430800) (lf 8043645190834743672856) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16577650839) (lf 945837291984273428) (lf 16577650839) (lf 16577650839)) (node (lf 8121147495) (lf 93462246850602) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537345173) (lf 9663963152) (lf 10537345173) (lf 10537345173)) (node (lf 103916399583387) (lf 12214501430) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 1044957721713770556) (lf 778331) (lf 778331)) (node (lf 139105067245789) (lf 1098981670956531768) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572230797) (lf 16912769148) (lf 121506572230797) (lf 121506572230797)) (node (lf 6912860231) (lf 864791189650931766) (lf 6912860231) (lf 6912860231)) (node (lf 1908841) (lf 936825693675814920) (lf 1908841) (lf 1908841)) (node (lf 1157563659344281792) (lf 9003002014245277368400) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 4764803079) (lf 4764803079)) (node (lf 12282355879) (lf 119856431841296) (lf 12282355879) (lf 12282355879)) (node (lf 6510223377) (lf 13154902024) (lf 6510223377) (lf 6510223377)) (node (lf 132507192074449) (lf 846758097833033748) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 26939175854089) (lf 3473761) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685041813) (lf 1134990677303361560) (lf 12685041813) (lf 12685041813)) (node (lf 104576584825608357357895706) (lf 1062972118612672548) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 1098976173398310960) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 981891931351760920) (lf 12282159251) (lf 12282159251)) (node (lf 1423205656265465914) (lf 12885524544) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 942187) (lf 120959433171036) (lf 942187) (lf 942187)) (node (lf 9445872513900345131196) (lf 1062970465587003448) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8117414157133615890572) (lf 107214598209590) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1477237857751449608) (lf 9298276008120105762874) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 7315742795) (lf 13153796104) (lf 7315742795) (lf 7315742795)) (lf 3293449))) (node (node (node (lf 2885787659) (lf 3522881) (lf 2885787659) (lf 2885787659)) (node (lf 10994736881380318601250) (lf 1080943082922934288) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 63228026183699) (lf 107761535541260) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577896691) (lf 990899680093896724) (lf 16577896691) (lf 16577896691))) (node (node (lf 936836693155233932) (lf 3441009) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339772796967) (lf 9297996768450533867548) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555817037) (lf 122608701227050) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249018101) (lf 120959433146416) (lf 17249018101) (lf 17249018101))) (node (node (lf 1269787) (lf 13087653934) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 16912449612) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 1004417079669555274) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105595) (lf 936857587298205766) (lf 2105595) (lf 2105595))) (node (node (lf 1269911) (lf 13087014988) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 138546787287116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722712141) (lf 1062963868517138440) (lf 62129722712141) (lf 62129722712141)) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1597573) (lf 1597573)) (node (lf 6510092321) (lf 1135024766928781398) (lf 6510092321) (lf 6510092321)) (node (lf 131405666967751) (lf 119853210615892) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584210991) (lf 936825693676175372) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887797112474236461066) (lf 3457359) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 96218744414351) (lf 10201169944) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509879316) (lf 122605479002132) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13724936101522781798484) (lf 990899681167638564) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15944596496389) (lf 3375485) (lf 15944596496389) (lf 15944596496389)) (node (lf 1405158271937331224) (lf 113261375242286) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 105180088500219139439820828) (lf 14966882360) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 68727732084845) (lf 990899682107162674) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51129237020685) (lf 14631329882) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 16643981408) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 1062970465587028060) (lf 7047274535) (lf 7047274535)) (node (lf 8658034801) (lf 1044956072983199836) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483134469) (lf 3244337) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 6862891436130552741904) (lf 1351717) (lf 1351717)) (node (lf 7583965263) (lf 9298276037806919712880) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 7674755338759085572108) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301985295) (lf 3490135) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 83569326784536) (lf 1466419) (lf 1466419)) (node (lf 16711868569) (lf 1044957719029415956) (lf 16711868569) (lf 16711868569)) (node (lf 7986896951) (lf 107763548487722) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237015) (lf 878301992559493136) (lf 1237015) (lf 1237015)) (node (lf 138001260044443) (lf 131953610063926) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 108864806051910) (lf 1827031) (lf 1827031)) (node (lf 139105067049149) (lf 115461874925624) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914654638221) (lf 878304193596047406) (lf 103914654638221) (lf 103914654638221)) (node (lf 118211393151111) (lf 1116992771199762486) (lf 118211393151111) (lf 118211393151111)) (node (lf 8121098345) (lf 107762071797768) (lf 8121098345) (lf 8121098345)) (lf 3227907))) (node (node (node (lf 13355835527) (lf 3391803) (lf 13355835527) (lf 13355835527)) (node (lf 15503646887) (lf 138548129792016) (lf 15503646887) (lf 15503646887)) (node (lf 132505178595473) (lf 120952655151112) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419314385) (lf 882803393432010772) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 26940249612297) (lf 3162467) (lf 26940249612297) (lf 26940249612297)) (node (lf 16443138197) (lf 102265050841116) (lf 16443138197) (lf 16443138197)) (node (lf 138003542139083) (lf 107764958674982) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528440295481) (lf 127550328602672) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429905047) (lf 10940022812) (lf 14429905047) (lf 14429905047)) (node (lf 106115557187741) (lf 119859653066816) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990885) (lf 127558315704424) (lf 1990885) (lf 1990885)) (node (lf 9445872510601273245884) (lf 891820490975920188) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 778273) (lf 1080971125167358006) (lf 778273) (lf 778273)) (node (lf 99740291233317385855918146) (lf 1116998268757901376) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040960235) (lf 936852081955274760) (lf 16040960235) (lf 16040960235)) (lf 3293453))) (node (node (node (lf 5033517067) (lf 3293511) (lf 5033517067) (lf 5033517067)) (node (lf 129205167055019) (lf 963849491537641488) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020455122562727954) (lf 936825694683004940) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 8560226080294565445652) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 3539313) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258007) (lf 85768350040092) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725718605909) (lf 13154902064) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056315) (lf 936859778536783920) (lf 2056315) (lf 2056315))) (node (node (lf 3959644179) (lf 13087719478) (lf 3959644179) (lf 3959644179)) (node (lf 1564847) (lf 131955220676686) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 1062972121162809418) (lf 7047258149) (lf 7047258149)) (node (lf 2105535) (lf 1098987173883838534) (lf 2105535) (lf 2105535))) (node (node (lf 1237135) (lf 138551552344140) (lf 1237135) (lf 1237135)) (node (lf 59929625469003) (lf 1080983764853276748) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623630630988) (lf 882786900220477452) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3391773))))) (node (node (node (node (node (lf 286725) (lf 3408159) (lf 286725) (lf 286725)) (node (lf 8191210140627507527822) (lf 113262784675918) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928820162573) (lf 1135039055815114828) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788193594314358860) (lf 7674593209172499939340) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 11476787339) (lf 3162443) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578863022218) (lf 85772107743256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361344659) (lf 1004423672578670604) (lf 133605361344659) (lf 133605361344659)) (node (lf 9224480056519836713138) (lf 882803394505752612) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094675) (lf 3342709) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 85768350105628) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332555767885) (lf 122610311200816) (lf 53332555767885) (lf 53332555767885)) (node (lf 114248065300118170422165562) (lf 1062964968028782640) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 12550643867) (lf 12885450816) (lf 12550643867) (lf 12550643867)) (node (lf 96716463925156082222497824) (lf 16643981396) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443580645) (lf 1004423677142073424) (lf 16443580645) (lf 16443580645)) (node (lf 2023663) (lf 1062960575888064586) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1204363) (lf 3195179) (lf 1204363) (lf 1204363)) (node (lf 12953329817) (lf 131952334995552) (lf 12953329817) (lf 12953329817)) (node (lf 8781650092566125297862) (lf 981902372954128470) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194319) (lf 8560136003903971360780) (lf 16175194319) (lf 16175194319))) (node (node (lf 702640716170477700) (lf 3195219) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 10201333784) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248672278) (lf 107762072412180) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028069) (lf 8560280132286187012132) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182981044251920580612) (lf 3359103) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 67624059232299) (lf 131953073193006) (lf 67624059232299) (lf 67624059232299)) (node (lf 14832844956) (lf 127550328922168) (lf 14832844956) (lf 14832844956)) (node (lf 68727329235005) (lf 8117504239017405317170) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280076) (lf 16107044931) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15302435010) (lf 8855256906177794457646) (lf 15302435010) (lf 15302435010)) (node (lf 15638257831) (lf 1099005860212703327) (lf 15638257831) (lf 15638257831)) (node (lf 8657838145) (lf 1099008064604766316) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11074183301) (lf 3227955) (lf 11074183301) (lf 11074183301)) (node (lf 1315106069256880132) (lf 100065222246416) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6510223437) (lf 120959097626716) (lf 6510223437) (lf 6510223437)) (node (lf 111225898279995991999184976) (lf 8707800028486463782924) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745222795) (lf 3277149) (lf 11745222795) (lf 11745222795)) (node (lf 16308953267) (lf 83569326850072) (lf 16308953267) (lf 16308953267)) (node (lf 16644751512) (lf 122606552743972) (lf 16644751512) (lf 16644751512)) (node (lf 16712130791) (lf 1062957275608350762) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691175955) (lf 981891930814890000) (lf 3691175955) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 113262180548666) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095471648) (lf 122609104093258) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 141304224653501) (lf 936859778536783928) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121508719730837) (lf 107214061436974) (lf 121508719730837) (lf 121508719730837)) (node (lf 8486466157489704943750) (lf 8855301948771138011194) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803301) (lf 3758489608) (lf 136905372803301) (lf 136905372803301)) (lf 3326211))) (node (node (node (lf 1677795335) (lf 3309885) (lf 1677795335) (lf 1677795335)) (node (lf 15570616484) (lf 9297996761853464100880) (lf 15570616484) (lf 15570616484)) (node (lf 131955422773392) (lf 134148203995144) (lf 131955422773392) (lf 131955422773392)) (node (lf 1153054011731804368) (lf 7453331363877431509012) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 82209907429036952849072136) (lf 3211625) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 103366039732372) (lf 117658213859356) (lf 103366039732372) (lf 103366039732372)) (node (lf 9224371956933029675210) (lf 990883183862710310) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872496543863466164280) (lf 1044938474622779440) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31337759285257) (lf 927848736091652124) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980123837) (lf 13825065036) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 134153573490804) (lf 1892547) (lf 1892547)) (node (lf 1007735) (lf 1062957276816310332) (lf 1007735) (lf 1007735))) (node (node (lf 778263) (lf 1116999922454822970) (lf 778263) (lf 778263)) (node (lf 129207314800843) (lf 9298239982621621616704) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 114362363281416) (lf 16040943787) (lf 16040943787)) (lf 3490065)))) (node (node (node (node (lf 155659) (lf 3522847) (lf 155659) (lf 155659)) (node (lf 4362346525) (lf 13087014996) (lf 4362346525) (lf 4362346525)) (node (lf 12249124504285802504204) (lf 8855401038958056620110) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1135039063399416036) (lf 936825693676109836) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624500363) (lf 3293515) (lf 13624500363) (lf 13624500363)) (node (lf 26941189349391) (lf 8043483061248158040088) (lf 26941189349391) (lf 26941189349391)) (node (lf 1089990970752647314) (lf 1062972117002059788) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867109) (lf 1044925280483213348) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161207443) (lf 3424633) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161190) (lf 9298140883638609985564) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332555702301) (lf 107764085678130) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980598971) (lf 107764085358642) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627467) (lf 1597516) (lf 12550627467) (lf 12550627467)) (node (lf 106115624304800) (lf 136353804124246) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906676933) (lf 1098992666073096272) (lf 15906676933) (lf 15906676933)) (node (lf 1958079) (lf 1044949475913433168) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597587) (lf 3359023) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 138551552344160) (lf 319523) (lf 319523)) (node (lf 8781650092016033906830) (lf 1080983764853325914) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 936856484028481548) (lf 16040911055) (lf 16040911055))) (node (node (lf 85771370446980) (lf 3342675) (lf 85771370446980) (lf 85771370446980)) (node (lf 62126769446959) (lf 8855220865286147522584) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134423) (lf 909808494965243924) (lf 14430134423) (lf 14430134423)) (node (lf 1135043461982863588) (lf 107763280052262) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10268876947) (lf 3506559) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124557991190806554) (lf 105565330604086) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16913244316) (lf 122608701374524) (lf 16913244316) (lf 16913244316)) (node (lf 114852675792889672658288700) (lf 107764756480056) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186389) (lf 16643981379) (lf 103914386186389) (lf 103914386186389)) (node (lf 125357547602052) (lf 1080959575597350958) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781927) (lf 76969572139016) (lf 16577781927) (lf 16577781927)) (node (lf 17249018097) (lf 8707800062571324244042) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1105927) (lf 3359031) (lf 1105927) (lf 1105927)) (node (lf 10847144912193109418018) (lf 113259361976336) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 53331750395921) (lf 122606552645640) (lf 53331750395921) (lf 53331750395921)) (node (lf 111225898279994892218925104) (lf 738671706507608084) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 13892968591) (lf 3375457) (lf 13892968591) (lf 13892968591)) (node (lf 133603213598867) (lf 981868288093667352) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357961290) (lf 1004411579561197604) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577880247) (lf 107764085309488) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893319) (lf 10939990040) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860061) (lf 131953878499386) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 115461875032146) (lf 942181) (lf 942181)) (node (lf 139104664395965) (lf 1044949469739221048) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414157133615939732) (lf 878304194132918326) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7047094281) (lf 9298140900131284402234) (lf 7047094281) (lf 7047094281)) (node (lf 1117024664621465828) (lf 129749620228104) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3178761))) (node (node (node (lf 9739988966106397196292) (lf 3440961) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1900708) (lf 79170474967056) (lf 1900708) (lf 1900708)) (node (lf 47834460741651) (lf 122604942196748) (lf 47834460741651) (lf 47834460741651)) (node (lf 7852679219) (lf 909834886801080340) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170764) (lf 3342701) (lf 87970662170764) (lf 87970662170764)) (node (lf 1098981675118133396) (lf 136349911810076) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9224371956382669815962) (lf 1098983323579875366) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130805) (lf 111063828348976) (lf 16712130805) (lf 16712130805))) (node (node (lf 10268893333) (lf 11677319203) (lf 10268893333) (lf 10268893333)) (node (lf 532543) (lf 786508) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 1004423676470984774) (lf 1925283) (lf 1925283)) (node (lf 974943) (lf 8707854098070271393852) (lf 974943) (lf 974943))) (node (node (lf 1319055) (lf 117660831105100) (lf 1319055) (lf 1319055)) (node (lf 981897982089117834) (lf 6443139148) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224444023324234301610) (lf 134153572876296) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293461)))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1138821) (lf 1138821)) (node (lf 6509830169) (lf 117658683703382) (lf 6509830169) (lf 6509830169)) (node (lf 114912858300615) (lf 1135020364117311566) (lf 114912858300615) (lf 114912858300615)) (node (lf 138554573168868) (lf 846753699786588172) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 42333143965709) (lf 3359055) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122169870) (lf 100065759117336) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135158293) (lf 860278798225293332) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582389332) (lf 9002857874867945439268) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 102266258800686) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 1098983324385181746) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 909834888814346290) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 1597524) (lf 1286173) (lf 1286173)) (node (lf 140750441922720) (lf 136354072559706) (lf 140750441922720) (lf 140750441922720)) (node (lf 15369543845) (lf 1044957723190165586) (lf 15369543845) (lf 15369543845)) (node (lf 8658067569) (lf 1044950575425060946) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409359877) (lf 3522863) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 684626314640162832) (lf 1368227) (lf 1368227)) (node (lf 62127843434573) (lf 9298276025712291807322) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 1062957273595084812) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 3408215) (lf 3154255887) (lf 3154255887)) (node (lf 1369155863667154990) (lf 864774697781821464) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 135804116164807) (lf 1004418175557320724) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 107763548422186) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268876933) (lf 10939924496) (lf 10268876933) (lf 10268876933)) (node (lf 138001394393259) (lf 117659958689846) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 1062972120223285308) (lf 778327) (lf 778327)) (node (lf 139105067245757) (lf 108864805060664) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121508719730843) (lf 16912449603) (lf 121508719730843) (lf 121508719730843)) (node (lf 5302181895) (lf 100061195894838) (lf 5302181895) (lf 5302181895)) (node (lf 7584161895) (lf 990868890009567240) (lf 7584161895) (lf 7584161895)) (node (lf 3162371) (lf 8707908152260916215888) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617434119) (lf 3522871) (lf 2617434119) (lf 2617434119)) (node (lf 11745419399) (lf 9664462864) (lf 11745419399) (lf 11745419399)) (node (lf 7583965201) (lf 13154115592) (lf 7583965201) (lf 7583965201)) (node (lf 141303419347177) (lf 107762072027156) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 26939175837705) (lf 3490145) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443220147) (lf 9298239960631389061144) (lf 16443220147) (lf 16443220147)) (node (lf 121510733439179) (lf 1098968476817285156) (lf 121510733439179) (lf 121510733439179)) (node (lf 9150697582724241866934) (lf 103358120001584) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 107212585041944) (lf 14429642899) (lf 14429642899)) (node (lf 1423205656064114716) (lf 113262583201856) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 106994141370981130044981282) (lf 122610312052828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345000124) (lf 1098999263142838328) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270363) (lf 963877534855512118) (lf 270363) (lf 270363)) (node (lf 180326886932488) (lf 105558754033728) (lf 180326886932488) (lf 180326886932488)) (node (lf 7315742763) (lf 114354578456584) (lf 7315742763) (lf 7315742763)) (lf 3178765))) (node (node (node (lf 5033271307) (lf 3547567) (lf 5033271307) (lf 5033271307)) (node (lf 10994736874783047434250) (lf 7896134284241535614992) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020456222141603906) (lf 122608700981260) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 1044942875622440980) (lf 16846332147) (lf 16846332147))) (node (node (lf 114359947894926) (lf 3457393) (lf 114359947894926) (lf 114359947894926)) (node (lf 65424767508531) (lf 864776896805077020) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725987057755) (lf 1044928579018416170) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114409) (lf 127556503011376) (lf 16712114409) (lf 16712114409))) (node (node (lf 1946378259) (lf 12214255651) (lf 1946378259) (lf 1946378259)) (node (lf 1581247) (lf 13825114190) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 1004423676739420234) (lf 1876069) (lf 1876069)) (node (lf 2105591) (lf 990900782826750022) (lf 2105591) (lf 2105591))) (node (node (lf 1269903) (lf 131952334995532) (lf 1269903) (lf 1269903)) (node (lf 51132727140427) (lf 117654187327564) (lf 51132727140427) (lf 51132727140427)) (node (lf 68726792478797) (lf 1062970465587003400) (lf 68726792478797) (lf 68726792478797)) (lf 3490073)))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1138823) (lf 1138823)) (node (lf 10805813401) (lf 119857706958938) (lf 10805813401) (lf 10805813401)) (node (lf 114912858267791) (lf 1135026961187029076) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927727) (lf 1062926485121597452) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797112474035109892) (lf 3490127) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 131403384971431) (lf 113259898847256) (lf 131403384971431) (lf 131403384971431)) (node (lf 1531287651155091476) (lf 1004400583371014164) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 13724936103172250566740) (lf 1044942876696182820) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 11677630510) (lf 1531963) (lf 1531963)) (node (lf 105181121531399715726983196) (lf 122609103093816) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 68727732084797) (lf 1044942877635706930) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51131384569877) (lf 1335392) (lf 51131384569877) (lf 51131384569877)) (node (lf 1614019) (lf 16912449632) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 1062972122370768988) (lf 6912794663) (lf 6912794663)) (node (lf 8658034785) (lf 1062970471492714588) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483200005) (lf 3309873) (lf 2483200005) (lf 2483200005)) (node (lf 160531180961796) (lf 7084252365015470014480) (lf 160531180961796) (lf 160531180961796)) (node (lf 5436465169) (lf 105012756471820) (lf 5436465169) (lf 5436465169)) (node (lf 62129722695729) (lf 8560199054298754662412) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9731956875) (lf 3359067) (lf 9731956875) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 1134990677303197720) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2031830) (lf 1062972117538930708) (lf 2031830) (lf 2031830)) (node (lf 7986798679) (lf 891820489767960618) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677910035) (lf 878304191582781456) (lf 1677910035) (lf 1677910035)) (node (lf 7010609527555859234970) (lf 136351656640566) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 108864805265478) (lf 1827023) (lf 1827023)) (node (lf 141304224719085) (lf 120959433146424) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506840682637) (lf 107214061273134) (lf 121506840682637) (lf 121506840682637)) (node (lf 1035945575865442498) (lf 963870382258569270) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282196226605860044900) (lf 846766893925957640) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260675))) (node (node (node (lf 11208417415) (lf 3506491) (lf 11208417415) (lf 11208417415)) (node (lf 15503515783) (lf 783705506442493968) (lf 15503515783) (lf 15503515783)) (node (lf 16107839694) (lf 122610311200776) (lf 16107839694) (lf 16107839694)) (node (lf 9445818464107210014928) (lf 9002812830075578630164) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 44533509398537) (lf 3195235) (lf 44533509398537) (lf 44533509398537)) (node (lf 12684927125) (lf 105563585773596) (lf 12684927125) (lf 12684927125)) (node (lf 121510733373595) (lf 107763280371750) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528306077753) (lf 129749620293680) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7896026202252887867526) (lf 10469531676) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685107357) (lf 12885688384) (lf 12685107357) (lf 12685107357)) (node (lf 1876163) (lf 129755526299711) (lf 1876163) (lf 1876163)) (node (lf 1056891) (lf 909834889485434940) (lf 1056891) (lf 1056891))) (node (node (lf 221207) (lf 1135014320695902262) (lf 221207) (lf 221207)) (node (lf 99739700883462732043010058) (lf 963875879816708160) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846266603) (lf 990895278289027080) (lf 16846266603) (lf 16846266603)) (lf 3326221))) (node (node (node (lf 9597722763) (lf 3342663) (lf 9597722763) (lf 9597722763)) (node (lf 129205167022219) (lf 981863890047156240) (lf 129205167022219) (lf 129205167022219)) (node (lf 102158438020456222074355730) (lf 1004417075508805644) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 8707800032884510294036) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 3178869) (lf 3422724115) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 1116978477548535836) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398294557) (lf 13154115632) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615731) (lf 990902974870536240) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107389979) (lf 12483584058) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 136353267253326) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1098989367538212938) (lf 7852630117) (lf 7852630117)) (node (lf 2056439) (lf 936859786321461322) (lf 2056439) (lf 2056439))) (node (node (lf 1564823) (lf 113262784577614) (lf 1564823) (lf 1564823)) (node (lf 51132458688525) (lf 1135026961187029068) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314408036) (lf 7674512144379207122956) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3440925))))) (node (node (node (node (node (lf 548869) (lf 3440927) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 1080977173353726030) (lf 1318945) (lf 1318945)) (node (lf 59929625468941) (lf 1135043453861691468) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091627) (lf 801717702841729036) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624270987) (lf 3195211) (lf 13624270987) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 7084252369413516525592) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970954113218) (lf 1044912086343999500) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2007157) (lf 9002812838871671652388) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 1134992876326518812) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 129749620613168) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599027) (lf 1062970465587003440) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698127515) (lf 13087801408) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268288241696) (lf 16912449620) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638241477) (lf 1044949469739221055) (lf 15638241477) (lf 15638241477)) (node (lf 2023647) (lf 1098989372907094090) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335435) (lf 3244331) (lf 1335435) (lf 1335435)) (node (lf 12953329809) (lf 131954482479200) (lf 12953329809) (lf 12953329809)) (node (lf 8191291231262545068174) (lf 1080981565830070358) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194287) (lf 9002857861673805905932) (lf 16175194287) (lf 16175194287))) (node (node (lf 702640716170477700) (lf 3227987) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664227982) (lf 131951596797976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248573974) (lf 122608701046804) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980582645) (lf 8707908128071660404772) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182981046450943836164) (lf 3383707) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558541550665770) (lf 136351119769646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138553297944732) (lf 129757338239032) (lf 138553297944732) (lf 138553297944732)) (node (lf 68726792364093) (lf 9002947954557074407474) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663780156267462668) (lf 16107724912) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13222035588) (lf 8855301942174068244526) (lf 13222035588) (lf 13222035588)) (node (lf 16040911047) (lf 1099005867393450088) (lf 16040911047) (lf 16040911047)) (node (lf 17249050873) (lf 8117504250012521594950) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 13221666949) (lf 13221666949)) (node (lf 1351813) (lf 102264245534736) (lf 1351813) (lf 1351813)) (node (lf 7583965261) (lf 76972189384712) (lf 7583965261) (lf 7583965261)) (node (lf 111225344864161882050265136) (lf 9002947933666353479692) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13892706443) (lf 3293533) (lf 13892706443) (lf 13892706443)) (node (lf 12550824083) (lf 1116976278525345816) (lf 12550824083) (lf 12550824083)) (node (lf 2031768) (lf 107764958658596) (lf 2031768) (lf 2031768)) (node (lf 16712130775) (lf 8117504234619358806058) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838659603) (lf 89619862126608) (lf 5838659603) (lf 5838659603)) (node (lf 1548349) (lf 12482936890) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450596896) (lf 114362364190800) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304224522429) (lf 1062960569982206008) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121508719730829) (lf 1080971124630487086) (lf 121508719730829) (lf 121508719730829)) (node (lf 7047094343) (lf 927843784262795322) (lf 7047094343) (lf 7047094343)) (node (lf 16175145189) (lf 103358119936008) (lf 16175145189) (lf 16175145189)) (lf 3350935))) (node (node (node (lf 1140924421) (lf 3350935) (lf 1140924421) (lf 1140924421)) (node (lf 15570616484) (lf 864770299735310352) (lf 15570616484) (lf 15570616484)) (node (lf 16107839632) (lf 666609717040283660) (lf 16107839632) (lf 16107839632)) (node (lf 1153054011597586640) (lf 7674692292762348781588) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 82209907429036952849055752) (lf 3178861) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134153036513444) (lf 119857237147676) (lf 134153036513444) (lf 134153036513444)) (node (lf 8191345281055680184474) (lf 1004423674323501094) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710259417144) (lf 1062952873400696880) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330320810210796666888) (lf 981891931620196380) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 139101174472861) (lf 688204) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892515) (lf 134153572876383) (lf 1892515) (lf 1892515)) (node (lf 1007727) (lf 8117504244514963456060) (lf 1007727) (lf 1007727))) (node (node (lf 86441664369572614215221262) (lf 1135014320964337722) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410416439435) (lf 963883575726948428) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 120959433146376) (lf 16846250187) (lf 16846250187)) (lf 3522833)))) (node (node (node (node (lf 548875) (lf 3178789) (lf 548875) (lf 548875)) (node (lf 6509830173) (lf 131954482479188) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 981897974907617358) (lf 1695823) (lf 1695823)) (node (lf 131957302051044) (lf 990868890009862156) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 7453250302387237781643) (lf 3342667) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060971) (lf 702645111196188696) (lf 61026184060971) (lf 61026184060971)) (node (lf 8929206034056095482002) (lf 1098955282677751820) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 1098968476816965668) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013756563) (lf 3449251) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220161174) (lf 1116978477548699676) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725987057693) (lf 122608701292594) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315739) (lf 1098976173398360114) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 13825761358) (lf 14698111115) (lf 14698111115)) (node (lf 140750441922748) (lf 138552827412566) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676901) (lf 990907373118521426) (lf 15906676901) (lf 15906676901)) (node (lf 9445859000902036996286) (lf 1062963874422947920) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352291) (lf 1117024662070427760) (lf 352291) (lf 352291)) (node (lf 1712209) (lf 1117012562409160794) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 945863683283238924) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771571798148) (lf 3424597) (lf 85771571798148) (lf 85771571798148)) (node (lf 62125695688721) (lf 9297942723055982067736) (lf 62125695688721) (lf 62125695688721)) (node (lf 16577650887) (lf 1004413777510744084) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 936856485773312038) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 13087014947) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648939) (lf 12214435894) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 1004413780195098684) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672121417788) (lf 990895278289027128) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230805) (lf 16644595832) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 1116988373153251374) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 846753699786227720) (lf 15503777959) (lf 15503777959)) (node (lf 17249018049) (lf 8560280156475442823248) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 1006706695) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 9664364560) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62127843418129) (lf 105014500835336) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107241) (lf 6936714443421567451156) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187857) (lf 3408225) (lf 1187857) (lf 1187857)) (node (lf 8929061901273685835922) (lf 9298140881439586730008) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104575551798932480008470554) (lf 1004413778584485924) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577781975) (lf 990889780730806320) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282175639) (lf 13087473688) (lf 12282175639) (lf 12282175639)) (node (lf 68723839311901) (lf 136351925076026) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 122609640964178) (lf 876647) (lf 876647)) (node (lf 139104127525053) (lf 1062963868517138488) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8117414157133615939724) (lf 107214598144054) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 180326886932550) (lf 1080966172667281466) (lf 180326886932550) (lf 180326886932550)) (node (lf 1925227) (lf 107764085309448) (lf 1925227) (lf 1925227)) (lf 3211529))) (node (node (node (lf 1138699) (lf 3473729) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 963849490866470928) (lf 1400875) (lf 1400875)) (node (lf 63228026200147) (lf 1004406080392364044) (lf 63228026200147) (lf 63228026200147)) (node (lf 8255332435) (lf 936856484565352468) (lf 8255332435) (lf 8255332435))) (node (node (lf 936836693155233932) (lf 3285391) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 134153036398740) (lf 138548935098396) (lf 134153036398740) (lf 134153036398740)) (node (lf 1810525) (lf 107764958707754) (lf 1810525) (lf 1810525)) (node (lf 16712130793) (lf 114362363281456) (lf 16712130793) (lf 16712130793))) (node (node (lf 10805780629) (lf 11678277678) (lf 10805780629) (lf 10805780629)) (node (lf 516155) (lf 16107044940) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 1062972120894373958) (lf 1990851) (lf 1990851)) (node (lf 909407) (lf 8707908141265799938108) (lf 909407) (lf 909407))) (node (node (lf 1564833) (lf 119859854393420) (lf 1564833) (lf 1564833)) (node (lf 1053955576127045770) (lf 131948912214092) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 990906273405468680) (lf 1941613) (lf 1941613)) (lf 3326229)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 4362346513) (lf 117660831187030) (lf 4362346513) (lf 4362346513)) (node (lf 131405666967755) (lf 117654187327572) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 107761535221772) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 3408207) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 91277957943850287122137102) (lf 102264782405656) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672045589) (lf 1004393986301149204) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250681428) (lf 909834887874822180) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 15944596496403) (lf 3219847) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279136281) (lf 105564793733166) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718491165) (lf 13154902072) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846119099) (lf 936856486578618418) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944730714125) (lf 14362632278) (lf 15944730714125) (lf 15944730714125)) (node (lf 581699) (lf 138553095848026) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1044956066809110620) (lf 1892455) (lf 1892455)) (node (lf 8658067553) (lf 1062964973934575698) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 9297843639466133225488) (lf 1400995) (lf 1400995)) (node (lf 44535523155985) (lf 1135039055815114848) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946225) (lf 1098986070614114316) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5301739535) (lf 3424599) (lf 5301739535) (lf 5301739535)) (node (lf 1369155862660497424) (lf 83568521478168) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 118211661586583) (lf 1004423673115541524) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 990885382684278826) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 9664225296) (lf 10537312389) (lf 10537312389)) (node (lf 138001260109995) (lf 119858981978166) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 1099000917242314812) (lf 778319) (lf 778319)) (node (lf 139105067180253) (lf 111063828348984) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521223348365) (lf 16913031292) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768159698950) (lf 927841585239539766) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161893) (lf 81367618715656) (lf 7584161893) (lf 7584161893)) (node (lf 3187075) (lf 9003074071839315427408) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3277113) (lf 4765048839) (lf 4765048839)) (node (lf 15503581351) (lf 131951059927056) (lf 15503581351) (lf 15503581351)) (node (lf 62128917192721) (lf 14966882312) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856721) (lf 936830091722620948) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44531361882121) (lf 3514795) (lf 44531361882121) (lf 44531361882121)) (node (lf 12013838485) (lf 95667980976156) (lf 12013838485) (lf 12013838485)) (node (lf 138003542139091) (lf 860285396503117862) (lf 138003542139091) (lf 138003542139091)) (node (lf 2039929) (lf 13153796144) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 1080971123154092056) (lf 12282159239) (lf 12282159239)) (node (lf 1423205656265465884) (lf 12885590080) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1892581) (lf 127556503724136) (lf 1892581) (lf 1892581)) (node (lf 9445872513899808129212) (lf 1062977062656868408) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270359) (lf 981891933365026870) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 927847082797678656) (lf 1663051) (lf 1663051)) (node (lf 8255266859) (lf 107764756480008) (lf 8255266859) (lf 8255266859)) (lf 3244301))) (node (node (node (lf 2885804043) (lf 3162439) (lf 2885804043) (lf 2885804043)) (node (lf 10994736881380117200906) (lf 927820694518611984) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102157552558725185994768402) (lf 891789698409218060) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662547) (lf 1062957274131955732) (lf 16443662547) (lf 16443662547))) (node (node (lf 114359947894924) (lf 3482023) (lf 114359947894924) (lf 114359947894924)) (node (lf 31339772698647) (lf 85767544733724) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555816989) (lf 14965735472) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018089) (lf 129755526299696) (lf 17249018089) (lf 17249018089))) (node (node (lf 3959660571) (lf 12215148598) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 117661569302606) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 1044946171204460618) (lf 7315726437) (lf 7315726437)) (node (lf 2105583) (lf 1044943978355294278) (lf 2105583) (lf 2105583))) (node (node (lf 1564827) (lf 131954482479180) (lf 1564827) (lf 1564827)) (node (lf 59928820162635) (lf 1080981565829988428) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930661) (lf 1062977062656868360) (lf 68727060930661) (lf 68727060930661)) (lf 3244315)))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 119859854442586) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717255) (lf 131948912312404) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 882808890453360652) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797112474236461060) (lf 3539279) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 131403384971407) (lf 10201235480) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 122605479067668) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 1062957275205697572) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46730922074117) (lf 3416479) (lf 46730922074117) (lf 46730922074117)) (node (lf 33539064487979) (lf 117659421818926) (lf 33539064487979) (lf 33539064487979)) (node (lf 105181121531399715726917660) (lf 114355585286200) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 68727732019261) (lf 1098986073164251186) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51131384569869) (lf 1597536) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630403) (lf 136355548954736) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1099000919389798492) (lf 16040927463) (lf 16040927463)) (node (lf 8658034753) (lf 1098999268511744092) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000375941) (lf 3326257) (lf 10000375941) (lf 10000375941)) (node (lf 160535408844834) (lf 702640713149677584) (lf 160535408844834) (lf 160535408844834)) (node (lf 62128917192783) (lf 105015306608690) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084186161) (lf 7748569336651822268428) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 9731956871) (lf 3391835) (lf 9731956871) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 927825092565123096) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1753240) (lf 1099000914557960212) (lf 1753240) (lf 1753240)) (node (lf 7986798647) (lf 936856486041747498) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910023) (lf 107212048007184) (lf 1677910023) (lf 1677910023)) (node (lf 9224227824150620029098) (lf 138550679928886) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450695248) (lf 122608835657798) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141304224719069) (lf 127556503011384) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121508719763613) (lf 927848737299611694) (lf 121508719763613) (lf 121508719763613)) (node (lf 963883583311200390) (lf 981884780768084022) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803303) (lf 107763145670664) (lf 136905372803303) (lf 136905372803303)) (lf 3285391))) (node (node (node (lf 13355901063) (lf 3522875) (lf 13355901063) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 7896026197850478526480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027440272) (lf 127558314950664) (lf 14027440272) (lf 14027440272)) (node (lf 1153054011731837160) (lf 107762072092692) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 82209907356971112272592904) (lf 3228003) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16443220133) (lf 10469605404) (lf 16443220133) (lf 16443220133)) (node (lf 138003407855819) (lf 122608701194278) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259515496) (lf 107764756480048) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1253401) (lf 13087506460) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 131954281152576) (lf 16980091067) (lf 16980091067)) (node (lf 1876131) (lf 129755526979692) (lf 1876131) (lf 1876131)) (node (lf 1056887) (lf 936856487249707068) (lf 1056887) (lf 1056887))) (node (node (lf 221199) (lf 963877535123947578) (lf 221199) (lf 221199)) (node (lf 99740291179273090748661770) (lf 981890278326222912) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 1062952873400696840) (lf 15906726091) (lf 15906726091)) (lf 3375377))) (node (node (node (lf 10403029131) (lf 3375433) (lf 10403029131) (lf 10403029131)) (node (lf 837765199679471754) (lf 1080943082923098128) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605361377491) (lf 945832893937762316) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 8707908119275567382548) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 3228021) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 1134992876326453276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605901) (lf 14966882352) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615707) (lf 945870276460675120) (lf 8389615707) (lf 8389615707))) (node (node (lf 85232590957988797898440714) (lf 13087752250) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222010417) (lf 138552290541646) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693605) (lf 1099000918181838922) (lf 7315693605) (lf 7315693605)) (node (lf 2056431) (lf 945866985576218698) (lf 2056431) (lf 2056431))) (node (node (lf 1826967) (lf 963883583041880142) (lf 1826967) (lf 1826967)) (node (lf 59928551710733) (lf 131948912312396) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429734148749317144652) (lf 882795696313630732) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3490077))))))
set_option maxRecDepth 524288 in
private def p35202 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xba871c3790d92053c18750e18a621e942a150df8f4a142408e90b720be435a86dc34921b5437638585210ea9122e1d1848aa1b7142485950d986f603047fe50d7841a0d2486ac1770345434e24a8f92a1a312547ca50cf831e02f410248b58f3a14d4864846b117a22fc493891f119a22d42a181d7094943363ce8509216e432e10788d90346200643a8800a167086c85950c982fa1c0c23584d0a18f088c0b850c58e1a0cfa2a3c5310a8d430e29d84bca183188c3108572a17f0de40a7830aa17b083c28485310f3a150c85dc6df21732344486c90f121942de298820f0a12150a245c683091542be8578aec8917044c24550b5a16a2c3c2828afca16b14242898c00a16714c43d2854320860e22267c17908d6133a858c3a10bd615ca857cb6106922d3a1a0c377068142b60f481f302e120ae433882a83ff07c40ff8170a157428c10e81f3039942a6084848ca14f0b3c0178279031a0d0a243c5390a76121a852c5ad0b521e3a15ec2310579428e10e8170a1430e8c084848aa13f1c341a050398f5240e284ec3a309151f4e46587d2a13715cc2ed8752a1330e7c2d183c087230dd4112836507211f1e05a829684a3155412887c711c50d0e1bb8342a12f0ddc3868342a12b17ac0468284854f0dec153509386ea08841c650918546423e317862b0ae53826117807304ed37167188e3507f638aa6d6c40307f23e02602cc051b8a035c7044c0581b203746d64bfb97f6301427a8bfea11b1e54396508b87fa3e72844c22f00f609da454c0ff007a1254808882da01a04923f6c8cb0fd9090e11588a911de205412147ef90ce1fba413c5830b4a416a3f1c535112a226c49388f70fbe22e407181d7094d051622b82190f4214c430d8373016a0c7446688d3124e23dc401882d124a1f8c47a9087052e038c07286490c9609bc2cd805100e600cc2ea857704ee20a441388cb120e1f0446f881f0022155412881450d76079c3b881730df60d0a843c61b06e60abc05a8294a10b0304079436786ce420e3d58392a1031e641c3507f8a621e8422b8544a0fb15f483dc037048141e62be87230c0541de2bf90758baa08bc039824504ea208c40750739d02190474c47e990821fa2838d05b0f4e1e3a837c39f0a7a14ec1e2506d80f609d2420c915108103de5b685f9173903c607b81ed01e141ae11180c301dd41a683485810afe3e92834ce9f0afa3a82247c113091d0c061b88300a0830db4820506781060fb2832c53b0c2a00bc0c08204a0c7249c41650618a6215140d0905f919e417648f87faa0b71c243838572815f2b7c27b8b6a815702ac00a80aea0b3020c1f7439586ea1ebc1ca50579f1e41347be50558bce0fbc1f580270e1e15ca829c375072941460ef80e2a09f05e4269504d87fe38b2214c53d019a10a2825c08307e141267c784071c59411e2c185df0c1d4116298821b20821514821c87111ab235c46a504184360e2a81fc03f1fde00ba81ec70302fa0ca281dc3770e2a40e6310878ea06f14e41bb87170f1d0ea602383a883a7030411380ec83a307440f481d2a04b155481286028f9f204448b87cea06b189c3315033832a14aa818c22b101e090a817c70d0f1d40b63d48750a05723a440950298e9e1842813c555204b239c48a88daa0471c8424b869a848b08ac01d8244a0430714295501f8ba617fa80ec0a5035606dc10248e9920e23a23dfc7bf12021a6a80dc6d302b60c3a80cc63508c122164428915101d405e01480150751405632a864f0f1d404e24a80ff024d40462c08244a01f083c0f385431006249c466500d902a1fae47787eaa0171bac378878ea013050c35a900782d6401637390038fea235c48850018c4a198a7ffc1ed03d60a9c3c283109ffb189c1534ffb86e2050435b83030dce3fe6426892712113fde04080a49feb17347f8c6ef0ccf1bdc3c7460587423fc2300c6050a961802330c6610eee199a7f9c5d307f6180a7f8c5eb011a0fba7f7c10502060812753c5870b1a3a9a214c63108513fb61bd8631054d0a961bd82a48eb714f4318842c8eb31d643b9875a9fd7053c0b848218a7a10a23e3c7c7104121ee465887a9fd31dc43258925124e23c243bc91511091ede3db8876912723dc44943ab873a0eaa411c91510453f9e1fd8ef29fcb054410248e58f7e22a23dcc7b911c9211e3df884690f31ee443c43a7873a0e9a7f1c39d0b2a0ea2421c889120e229a40ec81d122e210a7f0c603110a24544734fdf922e20721d5c591075522361ce858707510a861bd82a08f871f0c4464fdb903a245c4124e039fb637fc2c38e029037245440d4fdd873a0ea2422c845120e209a7edc5890b2a38ca7ecc8d31faf23dc3f1461582aa056401746118c2a15643084fd582ae054c0174fd3829a052c017439386ea0e4a7e8c70b030e13a27e7c0b5055603923e5c6630b0619921c4c36d07111f2630d844b0f4214cc05a82190a8a233446987cb0f9222f43f188f509a6038c1ff86489eaf190c3208f569f9b07ac0f981ce9f973cdc1ff8f408d2b15e436e86949f9308d4011856504bd3f1e0f681f5039d090611582409f8b1dec3b9818506813dbe7b786410c763b927b7cee70c863dba7e0cfc11f87111c228843b17d13f0653b8bff08a629ca53bc445089210c453b4fbf80b201741024fbd80860eb27ddc21b070d) (ReplayFast.packedGroup 6 0x45ae82e88cf0a8145a67ec8546a2cf088c8ab916583f605c28b1c70307b2134a8b0c0bb0825457e38b84eca2bb14b4275515b876245663608149094d1876380817706de143c3cb820f0a622334467885920ba23bc195832903460694397872d203a01cc2ea866d01fa02542ff88e7104621044068275057a1afc30e88dca2af088c0765155829e0c3a8a9c03f014d0b363888189059a0d128a8c19109d5453e82e8804a29b1cbc400c8011245452e06180f4a29305f4381832aa28f053c188514585060d12882d1050a89450e2c683a4a283050c0b5513f830e13aa89ec5af078544ee0bc85030dfe134a89cc57f21fe44de8158602a2334464324513583221c5c275464d823a068a323c64d0ec2191a898c20d226144ae895913390e223542a351318f460e22897c7e510e144b606082a4a2571e941c45129a0be0692893c0c1221944963d283892247410c2a2512191ea192a88fc083015944760d2905f0a89446e30c83b1082523ee43988faa23344442a351178fea21c288ac3b107a5444e0bc86ff08d61342888c8d511f1443e83680e4a21b189c152510b8c620a9214bc61f052d44262c383a4a20f0394836864aa20b1cbc881c8ef119d433e43888d521c14326415880aa14f02d407250918442414a845c22520a542060f388dea0db1f9c47d50618c4a10aa82ac6250cb9245637f8914a09f02dc072504d8f2e41262879100a08b23d432450398c4e0a8a42fc85f11b1408e42c8328a03b1cb42be872e8ff7083c3fd414586ee0512808c239214d403e01f901c9fff14c480747c989e61f2245ac6b511693fee1bd90909f9f083c83044cf8a66133a2a1c79d0a853eee2be9022925b0db4822492b862e3fea494d0491f15249e29c90ce924b14cc864491f87fe422a48ec70920711f1e1b987c6904f08d4413491986da4202454c22b1151245e2ec906c922b14cc827490f83de3ffa483c03d202124062c0824091ef0fdc82648d787424152465c57b048108f6115823c87170db41c5429586e60a52139c22f04e509de117827684eb08bc13a43e387320f8a458c2171f9d1516298854486070dc4181424d845a0932127c22d049d0a5e1b9829685270dcc14943df87320f7a182c37106090bfe1b882fe85fb0dc417e432786de0c9a14cc373053108fe115823e857f08c415f487586da3eea1c3c36d070d0e161b6838488f30e6c23c43b7872e0eda23ac39b08e911f61cd847c88ef0e6c23b44d38a66134a208c5370821133629984cc900721d4401487390ea21ca42fc87510bd215643a8854906b21d441a47e790ea1f9a0f3c8d703cd227646b88b08fff235c3ff486791ae22723f2c8d70fc91fd646b87f48023219c008483f90ce20fa40cc86710311f7643387dc9097219c42547c191961f02463c8cb118d228646588a08fb7232c3ed48ab919622aa47ac8f711e9226e47b889a910723dc441483191ee20c2457c90f115d22de48788b69103243c44048ef923e247245fc91f117d224648f889090b7247c42d48dd924e23723e2c9270f8922f649388bc9167249c4594895924e225242cc92710b12136493884c91c723bc48048c591de2312431c8ef10c5215e477885682ff241c0bf4889920e222241dc90710751f5e48387d69073245c41c480d922a20323dac9150f69228e48a88a28ee324ac3b848e192521dc246fc92d0ee1237649287708e0b2464382455591be155246dc8dd0aa9203646d85549017238c2aa480991c215520f3c80b03cd201e40481e6900720340f347f7900e079a3e2c80303cd05fe3fb817e80231f1400847c18f8200423dec7bd00211eee3dd80108f6b1ed4008432d86de0cb2194c36f06510cae1b7832a89a314cc26844a18a6a1282252c5350949128e29a84a2894f14d425344138a6e104a1eec39907b90f861cc83e087b70e641ed447b873611ea880c5310a8514fe298853e8a8314c42a043ad873a0eb2870c21b21c143161bb90c4a16308dc858509f86ee427a854c3a3215141fe10c907ea0831e9482050898bb24222833c3a120cd123e341848ea0970e8482550ff8afe091281ec36f207941661d0905887530e741d44ffd86f63ff2753c0431fb916562ca8ea69fa314847e850fd808e0e9a151c37b05450aa61bd82a8885b14f4216427f846e09fa141c23705050a0611b82809f7b0e847de44e58a7213921d2c39d07490fce1d083f287db0e841f643eb87420faa213c53d084d109629e8424885714f4215430d86f20c32188c37906210d161bb8344867f0ddc19f433d86ee0cf212fc23504bd0a1611b828489130e8c24443c3873e0f0a25cc53b09710c2e1bc830a861f0de418742cf84720b3a143c237050d0f061cf83c0877b0e7c1de43bf873e0efa1f7c3a107dd0fc61d083f0891b0e8c246438f86ea0e3a1c6c375071913b629c84ec89d314e427444e78a72139a275c53909d50f161cf83c4890f0e8c2435095846e42521b3c22106cd406e1bc901aa1f7010c44650f9808e0eaa87bc6270cc91fee2988543119e247c3fd836f02ee403c0d280b1012203b287ac16921e723443f9c90f0fe5201640281e69177235c45d484f921e213a878c059040943be313865ea1db088c07a50eb84420e4a2d6c5ad0b4a1be21d6c58d075943a630386090ae50f1603085af0789439e11c870d0e0e0b3a872c0c9018a)) (q (ReplayFast.packedGroup 6 0x4ace039807519de4acc6a052cf86fe1c941ab52cd8b06195c30752cb8dea4b2632b85cca19317648649088a58f0c5c18c8b2c99b70ddc1bc837b0502336c13f52c58ac2182a45cc89b11714b0e17381c50271355e62792af1aad4b062ab92bf8ac2183a95ec107059d400e8018168a577177c82c52b98b161d2435652b58ac2184a6abd2b51aad4ade00980a8a56b314c94c83cb1a754ace1bb837b0bd6023414352b1806e232a957cc4f074a0dec1bc855704be004c1d352ad80263f72955c0171fb94aa62b083eea54b132c57c47c982fa1c0c3e441e78a6e02ec0f3527781fa49da80cc0cf20314a661bc837b250f16bc030825e99b7158400e825e992b177c8254c4f99b6313c87e8c94a23f00740534ced90320902674c1c3223d338e03a88170fb60272670c133098d330620a8604989f33049528ced092a336c671929919d24a1c2ad83a7002e313c670909ca54f135482552a5a50e164466d5287874a336a66cc5910749335e31e85fc9983335c9438cc1007a313c95288170fda04940b28cd8a54b4a1c92b8cc0a547205c12052a18e3214b294fc34d16814a761b48adca53719dc3564cd781fe03f4671929719ad4a668848cdaa52f0ddc1bc929582261a0c16752938bbe182a948c04711194a3e47485fca51b23c4325528b88b603d2944c37706f649e2943ccdb250b01247f1528396c20c4c59e528186ee0dec8c4527f8e462e8293ec63d0bfd49ee2ea8e08a4f3020413f5277824a40344654ce189520f2c6705275807a0494939d00d048149c625490a0a4df12a4936c5a3078549ae4718814a4d319b434c52678cee42a28e8c61b23a1418622d9060a4cb0dbc38088dca4c72134434525f8ac60f0492f5261846e08d4151525f890612e292ec7b12115496e3d685cb0cbd19f6340867ca4b31c043975257807a08f23e4c2af0f9149562c88ea6a4a7186c22a82af0c95466e05d919aa4a31dd43c2865ea49f1ad40a184a6a3db086405b91ed0a8d1d8605b88b91166226c46684130ec248fa926c2250719492e0c8871709d1479e3cb91e6a49302f405f802ea25f44bc1c5524782ee49163808328a4871e9491f52418416233446987c51fae065c06f51af843211048d7523f8432114c2a3523d8d820524181523b844e0e52915c34d1699481e11380c12456481a91cc50f034948de0a186b50949453628b914ca46b0aec34382eca29b0d348a648558a8e489c42a88d8a4673f5401782c3061d48c61ac9172a07f020411b903ea45f020405640f781ee2e62915c22720a60e341ba81d30f620d8c0608777054e095c1ac87790ee648aa916c50309fa308a915c081050a156405680411fea09b2914c04104d944a68949100a4130c5c9045227862e050435b8302a44b2a945cc8b390b7624aa911d095046e13b4044818b050a15ac017522182b612e2548c4f51521487e37f9104a43b08540b5521b8d6a1b8a90cc14102862cd2904c1412411485e6e2891f1f010436088810d040948562fc8ba2a42702bc908c50b0a1a13cc586520f955617e4553520d885a1172905c50b0a1a141458352098f3a45de10a9176a40f0a943bb9052a40b0d948d35203802600740565201830a0d740e451ff86ee061410251fd830a0d0a3e5c7730e221c543e58572a3f701ac8d442a984a60aa28ddc2830c5246ea8fcc631019a10aa8eec14923b947de04091f58bc20a0a84bc361212d411628b85f90f2a083c225918d208a44128f9c095041611348c680e39fb2038a8b4c21922d203928f0c63123c147c6035816aa3df17a414251d1855e1922429c7f510a52c3e8e881a295fb2bf4587851718012bf6287850b15f947b620891eb9136234a8f4c507042a479a81ec8592079479e88091030e59469644a88b3234a104a882c7972209479687282a6a3c70e8c1d084e6a3c3033415351df830a07328eec6c10601476e2149095221545f68be8898a3b31dcc3bb84eb23af07d441051d5a0a6474e3ba8777239947463ff885ca29b05dc380914d03491fde3f987f6a08b234c3b39044a39f0dbc42c87c5065204ec15d830e91b707d427547b98f72236a8e5c25305460a843c291ca8f871f0c1f051cd84a60a9c8e5c1fb0621442e066910aa3931f0441451c7849647162d9826aa387010c1d6519986ee46628e0d103220146fe0fa80f4a37b1fcc436838aa37717ac4105125843644928a8c28304fe17ac8a851b9916e23428dbc11d034146d645f88cea3670e240d291b18ffe21c28d7c0b701c5211e8ad87bd916623342a3413f8146419209ec13f027a0af442387bca35705dc8d541818302060c01751ad849609aa8d5c34d065546a60a0816aa34f089c84151a58ed6129a44bc8bf112d425e0c29096a347027430191a18fba23b28cfc6cb0f1d46761ec919b8c3e10428ccc711068219f633e878ea32f08843d88392852b187c14a48098cda20323e1c7c3101146560bb83490349464e1a78799071146461a6861ca31f02d415580e2a31b143c3cb8544828b0abc0a2518b8efe0d0a195c701065546262f08280a30f086c3d285469fcb14ec7f251858f621992441c88311a5460e098812b005d4606129831103f63ff28bfc86711bd45f645b84a6a2f701ac0725179843201ac8bbc54721e605aa8bac043074d45ce15082a70c560a128b8c88f07c145be0bb916d834a) (ReplayFast.packedGroup 6 0x1f666d187d91ab61fac2c58a751af236641fe80910a7607c40fc85391fba43e400b8cbb039612240cd92a51b291fae3a48ac88fb3368c3ec8d990fd6356c567c58d07511fae04881f103f214e4292932503911f666d38a751af201d41fe8be715a632ec0cd809d0fb21fac5674be7807232ec569ca751b4e4cc46ca84911af21e045f54acf8072066c24b8128959b0b743ab4abd8e32368c0ca8abd23452b2629c852295731f6c9514a918a7214f41f9c08d0bd60fca544c74d0a4d29be29c8a9114de1c642914a6f95122a4453787810ef214e42928523157a2ae455b846b1b2a121c33b8ac186d21d4a55ec5390a4614946d187810ef2356c5468d7907fe32240e392550ea52a3629c853d07da0fac00a85591fb92a2e48686e695132a2487e8d5a951314e429e93271af22a245678ac107b22af2544d3271af22a443a78a892386356a544cd33197607c40fc85390a7a32240e4819915122a341ec8a8a957714ec29c9328956314ec29c853d077a0efc2b0801d07e52a466cc877915222ac43c0875506d22aec29c8ac9151a143455c4ac989ee13cc5444abb8a722a3c566850115752b161878311058a2b0e12d8572956336645628d990a722b0a548cd990a722ac45598a9115922b342878ace959313dc2818ad2956714ec5594ab19b321e043bc853b03e207e45648d330726073416d834115622ace35384c0956314e45628ab315620d2c5674ac98a720da45628ac3959a2b3c2838ac2958b2b2456984fb15892b2627a84f115910a5605d829494df2fdc5f38a6e9b13303432f4be797ce356c606c20303e2163475380ec97cf1e2c3bc865e94eb14e429e83eb07da156400a8fdd1ab529be29e8a6f08be3622537c53b0a7a2f9c53d8a6f086629d25f3c53b0a7a3034220844d17cd303629d853d181610dc5fa4bf797ee14ec29e8c0d18162fd421a9338981b2fdc228853d26712fde29d853d184e30345fb8433267311746c45337a2420e2a99ac7a108ae41fc999d1110c954486890886ea66314ec29c932aa65f19dc243532d83921492995c10909114ca61d1848ea64f14e429e85df07d54c9629c874f0a454c8e5b98b6d09ea2daa990c6b502861e7c18c838b10da1fcc45b890d02d6129c1e586e6960f2c1c27a8b02a63f1c5c0c88342a63b08d41198264a27b018489e531b8a62141c347854321721b8a98cc35f213d2a465468a91151d40be3d4902e8fd31fa415f502780ae093a424c8ab109117fe81385fe97d711a42778beaa62f1d3c98953158e1613925f5c4e509960ff45f553138bc2184a988c5e10c1d4c3e3678572a61b177c1f7530b8bd60fc2024c0490b0e09b22ffc4050c7617fa984c40501ae027a983c07507fe0262982c4c725f64c0e3d6878ea603148c0c3852ca5ff148c29692fd830e13b297dc4c70d8e12fa97cc59b00a2093a1efc0750ba60f7a819c71920654bde11588ad1032241a97ac15f098d09462ea82508d33057c25f43df87fe0f7a23cc1250d3211e40af92f4a59f057c96752f5893e4b3a979c49f09794bc63be87750d571aac3a952218da64882959c5590aae10541e08fe1803a0fba6a8c0750ba60ffc7f083de998f00ec01b8db0903f093c15b883b103d328e26a90a8849b331c94b804d1a1631c46519289007a03f467792f11aa24acc40782410a9a152415e881d04994ace40d884125654bc694b8d0b009a0bcc68b5137a26e09028d9c20d236549ce9398126a5df0404338847aa5db079c46f52eb801a0afa974c5df0c252f36439891295e72f345e884f715e54b9e3cf838aa5cb0d3c5a852e38ab215a435652e18e9a0b92959c24d0aa20af294bd297198e345c1688c711a524a249598ceea5bf1c8c1bf8b62a5bb206c12752db8df21b7485752af809a0dec1ba92aea5b3009400b80a8a5af007405452d5802e009405352d3832a02aa968c5690ab61d3c30952cf8dae1312964c58325914b2e028816500d94ace026837b06ea33ec957c28b19db0dfc58b490599da241294bc04d049640ae11d82629acb092c1314d578dba1a626a8c28b19f5351e01282ce9a7740ac2ff4c538faa21dc1ef4c4f8b0a3f72431c31314890d5e1898b12809b313c957804d1aad0d460e080ac850f1bd4263404da5664a5c68b837906f6169412f801f003a0134009826125320ddc69d8cc718a633ec6b280370b0a0b6c685823d102e20543e988631a8e057c37a8139032a0b84694837f06a20d5c18f871919de1ab42b482869a8f01b46a380cf259e03546af8d5118e2029c0ca81c11a520dfc3938356a5674a5c68b837906f6169412f801d009a004c13092991a76331c6298cfb1aca4acc2bf8d5f1a8f16141e492cb1a8d4b0e37a85cca567331c9598ca2a52f345c1bc837b0b4a097c00e804d0026098494b8cc718a633ec6518581256700dc0b28241102e1f4c03680cf01aa02a463852978d0e345c1bc837b0b4a097c00f801d009a004c130929903fa1e246638c5319f6160401b8241102e1f4c95992cf00da057c25f84b9252e4b0a967c0cf01aa31c40e180a6a567160462980370482205443188170fa633ec00f801d009a004c95992cf00da033c05452cf9aa24b4496981c1259e34a2969c15f02714b460af92d0a567160462980370482205c3ed87d319f6007c026801318e20354036815f2566025c968c1950271))) (q (q (ReplayFast.packedGroup 6 0x166629d853d19bd15560e0915289970da4055448f807a0902238c2a504bd049601e812488df15a42ad8612813b02041414031806202740e18da6813b001463480451fc631d204bc5d3101900c63c087790062025c566809700620274171846f1b56367c39388ea88df11bc390872505ba34d2237cd9d0e460b74698409d812e00c43c587790cbe1f643c3853905c61be4237809d1a1233dc36e8c39186a13cc603409d813a18f46d58d270dba2e8a04ec46f0a7230cc04e8c3688df36746828d9f1a4618f436e8c3a813b13cc5fd4097806200143ec87810ef214ec29c853d18d2166465e8cb70aee025c65f87510e42419c65783990ba60fec4fc89fb17fa132c65a848f193a19b42aa88e90bf5025e018800518d232dc65e853d0a72419c65783fb0f021de416f8757264500c6002878103e207e429c803118d232dc0208c95195e025c16c82df193a0d040e68ca1015a4cbc0408cb51932132c18f8b48812f0014018853918d232546578399008232dc3ec85990b1e1de43c38cbf0af2025c1688c9d193e1be4118866d0dba02741b4861108e2184a04ec6dd0af20e642cc80ad216a2bf404086951932312c47e4097800a00c465f8c69008232dc3c081f103f2073465080ad010232641a1809d012e3272018c2e30ef20b743c0875508de00c4239c539264511be01887d90ef21e1c1718d9f0df2348c36e8b7080630b742c787d90f021de42378399006235e46c482e305ae1d546cf8d111a46184430985790cda1b74238c6350b9e1ee42de403185c60b743c087790eaa11bc3ec87870a721be40188c6f192231b499887250dba32042658c348063163c30985e1238600c2237d32705ba1f643c087790f0e14e46ba8d2f05c61d546bf86f91a3a1c9436e8c3909e630d204eccbf0fb21e043bc81f103f21e1c16881cd19420d0c64f839325b5025e3c0877903e207e429c83470e4a0c7c0e6875515e500c616e81f90f020d0c3ec87790f0e33cc6aa8d2d05c60b5c6b486f90eaa343c68d8725063e1b745e94005800a4c9c0188005151a329a018c031000a025c5468cca812f1f642388005151a11cc04b9331013a353a04bd3310aee2a4429c853d19e636646a7822f00e617541cd846f0bfe1f544738d4b0a46149462b8719032a00cc2fe9019012d11ce54687d90aee2a4499882e319e6353c6cc8d551ad208bc2ea839b080e1c84335902488e31f640028ab11ade0f2c63140318062326c00280310a7214f41f58559075233fa237c5d5101a0276338866b1a1e0b6c6b44031800a4c9c00287d9006232ec40988e90af614e429e8a8d07d6173c6b1927d080e3552018c78b0ef2197c3ec8cbb102623a440b87db007615ec29c853d07da149429183eb00de065438c85cf012e033c06c846319ae362a002cd5b08e60014018809d08de1e043bc8ac90ea632246b1446f8a7232c204ec7d90af600ec65d809d15122fda04ec3ff0ba601d465540318fd62fda003c45d1a950016239809d006600145678c56800b00cc631933100661f643c587790cbe31640028c4d00623f8a002c577000e0004002853b1a8a33fc6cc85d307fe18f493e88e710ee20341f0847108de306204ec09d0d0e2fda301c101057d02766ad8473013a1f7430148eb85ba34da3eecacf0fd635a2301ccd305c636aa04ec4730fb21e2c3bc85ef0cbe0274998860311d61f7431e8d0905c63312475c3ff0ba615dc29e8d0324fa23ac3ed9307019e03642328d808fbb14ec29c8b83171611ac5c94603999e0b8c6bf409d9ab611cc04e8ccf008a3f8c6a2409d8fb215dc29c85d307fe02743ee88ed0c0641e493e8719204233e204ec3ff00ea14e404e81950a4932c60e28524995714e440b88130fb623a404e90330c052a265448c891a892a260e285391511325e35b88dc992717841424c4b8bb220321e2ccc3078a33323e1c21b0f4a433c1c5447388e6329c62f87d9078e32c2239ccaf1ab61f6465587c3194e11cc65e858d090f14ec29e92ad077d11ce29e853b078a325c62580510066121c65a822d00ea0e642cc85770ba611cc4078241250a324a239c7b508e620322fdc5fb0c7a326a3e1ccab03e207e40488da7039214f429d83c5192e08b403a83990fb2166429c8487196a148c992874d197a32fc2bb85d307fe19ac3e14da78a7214922ccc53b0a7a166c2cc8c97078a32aa6adcd5b17ed1fde3fb81669b47110405b91689b3314ec29e859b0b32337e66f83c51a7d365669f83cb18ad2fde3bc878717ed3626115823119a20b5c6884d798a7614f42cd859919cf339c1e28d6c9ab707fc87c8d551ab63512699c53909fa34ca6adc3fd265e14e46a784cb16d52fae888864883ff07fc5f54d338a122fe265dc57b0489322692a81f103f214e487c932c98bf1e2c3bc853d08be362422e44878a7614e42448487003e158c83747d98fb2057c5f5c53b097d2af685c86e694eb19b434d4a6f828608543cb90f522011f666ad8a751af21f642e985ef0a7229bc6d3857d17d632ec64480750a46149462f8033157932ee3c087790a72148c29281c70ea52fde37c90c297d72fac6ca8a6f1b4e1f642f78a751af21e043bc85391b321d4424884cb0e4230725f5c5390a761224243855b255529be53790f903fd2f9e332860a95a7155c95a47d99b461f642c68d5a8fb31f646448ea71ab5) (ReplayFast.packedGroup 6 0x3eb648b806f010609d42ea8faca64b2cb41588a44a6471ddc810531b841a0d3c48c43e188ba03c2000c03b157200020eac88507c1069e0d381d503514aae3bf8777063a1ef4955836a8d571dfc3bb86aaa19b05dc866530983ba068a96dc3c101920a827abc32f05d53d367ab8f4f0c7a3d32952c07f2549489e04180a8a3d31adc915500583220d1273fc6b7200a333273ec0c523d139ee3cf8213244d1eee35b8d0282ff05fc3dd463f80be12c41e1461d8c3a190c3208e7e8c3b39f431e8e7a8b2b1654124863f134226941a387770f0a09b413185c90b0e2e7c74592db16be40841ac836506c62e6452b8b4d17422bac3ce861d247d4b6e18c8315154e2cec8aa814f04a60b4c59281710556088c52b50818d6e05048405167842610e48b352b58f3a4ab610a8546a23f004c88f52ab89de1d42952c1b101494a8e0a091769fb72b7c2fc8aee849f3f6c127529d87fe104293fc41b00c20f02839c07f036202b231fc2490eee18fc810826d0b0e41ca939ca31055e2a4a839ce9f08ce41ca817ca99055a2a4a31fc595049248b4136927f24e6161c2c285590aae1e1474f86410c7e4a743198e8d24fa030c9518a9922ae40bc56e8b5d24ee14342fc8cbea5470ab418a8a931626088c0a7915505a605c265fc34715322d745b191570a7e0d7c65f8091119e2d0482e81770fb94a762c3863108ba41ca7f1c2231fc544561d89115094e22cc43f527fa45a4bd293ed23916c149de5a99263855a2c62913d22724c60e1a939c5871d15497e5b082ad06262c9c1298b3ca48f0c5454a5239855a2c9a916c7770f0a1aa42e486f89107220c2a34dbf806a36fa0ebc90912262134439830303ae0e1a915c79d22c52a2e1c38a8b10d9487e1099166a3f7086c8b151ed841e458a8f4c0810541468e87a8546a05f071c476902ea33b0ec4253519595320ac451851938436459a8c7ca4f05622d5a864d0c9231b07ec0764f7987963de28bcd0e1208621d28b3c7a5226621d2810c22720a53a565b08e9385622962748c2af164d3a3e72280d51be53a3674682af055a2922746cb170562290a744c1c7015536261588a5a8b2b1ddc6c48595071e1dfc1248e8916be3a441bf8e8d0b0a1d4c93f8e8e9d231ddc3bf8e930b0a1d4c74a8ba10b922e7c3478b829d131ddc1c7877f1d123a442c285870ea640845b1837f1d15458e55e8546a227094c18850218b0a17e439191131d1d3a467448777071e1dfc746837f1d221aac5b14e919d1a0dfc3bb838f20413a263bb838f0efe1e147498e890b0a1d4c7488b630b920ab45d18b29062a0c6459f8aab2187094c8a34e918b0a3a543bb838f0b92458c2fc864121863a428b1cb6122371a3c5ab511386fe2d4a867c7db260d43262ac85570f1a355c0768b07018218ca83cd0791495027e35b86e681373a6c1fd8e968003027c000809aa1870ab458c90b58c62117283cc2b116a541be2208b7aa0c342e42a35033830a0d02817cb63204317e45a945959b1209242ca8e9ea033087c7f1c45d01e93f4606082a09eef296c1a58a469b57089c7fb4da791a623d43224d9d94ae36661558b249b1316cc6c0c24904d935fe0608d79843e03d26b7c081015135a65b98b4306962d4a6adcad7055a2b726abc1e903ea03b26a7c34323fa06340564d37843e072269ac41720b134ce40d92f89a630304697c21f01d934b646e8d2792121b8a68dcba1169a346c1a590eb16bd348e14e82809a3b28e4523834d14b5346e575922b17412a2601b8a889a130e6486447cb8efe1f2a2bcc5791aad21ee278887a9a071e4c98d4cf980664c2267bc4f5243d1d8621e876099bf00f493b4cd7888247b2669c20f2471333e3cb91e8999b08448fd4cc588a645e261ac59f1869038e10c80e299870ddc8174cbf86ca4a720f3c37303cd32f627b922c996b08940b84cb181764672657c17d22c532ae10b918e994f10ec88d4ca189fa444a267c4fd099d150e2988542993f1e744954c3382ae30ca64ec5131a65317e87d8c5e99370d349234c99841a464a648c20f2319245e1178916920f08ac48348758f4a21d2018c11500613226061906087231eac1c84c818a723f42637c0730baa09d2636c4d507e131a68b9827e98c7167c2d0878e86031adc1804c5984c616241354c4d810201f41524c4b8a8a47ac2094c3b804a005c07581bd014d30e60c384e8986f007c0aa925e986b176c2c1857294ff169c1e04a7180b60812535ca7714d629c421e8be894d7114c21c8a6a94e729fc2298451088a29ca53fcc3514fe111c5384c3588aa11245ff4c3384b20c4260cc21f017e08125e9cc1918660f2c5e94c33983237941e38de8983337845e983cd1ee52f4e5e98f8c97f7166c1274bf79ef23dec3908f7497a70f341e48f76969305348784b078a7a030c1024afd842605a2579c235073e16bc82d4acd8bd6023429083f0959318a42b940e3855e02d422b80e320fd24b63d2892c956302dc221861908252a4604584dd07e12a2612087cf00d927e6040828491db1ddc3bf875091d71ebc84548e7843a459c05180a11fa605c243dc925236a15023f5c20f03451f7610781a48f7b08348ca47b9856229523c3c66d05791a563ce82150f7a48da2ffc03d24e517ee5838b048b3321ec40b43c58bf60f149428598878b14ec29e83c48bf716cc2dec23b04d9)) (q (ReplayFast.packedGroup 6 0x12948ee846905761a12372c6e90ebe1b9249ac939126a15ca9d2c6b50dcd4e8e1ac838ea743104c5c4539f94b20aac5935371a6e229529cac79727294e761d884bb16b14e6e1a5870127331a3c396536fa6de19829cbcd0905314e56285853ea72714142848adea7231adc3ce91eca71f14142838b72a71b05dc8b5c439041e14248b5538b86c21d4a9c4c08505054e069c08498912f32bc44b8cb0a70f13b40f984b8a70b41743f553838176104e0a48412900320040d151c1a382496290fc319243d104e1d886c108254e062349220a6ff13fc2858b90a6f74dec5bc843116d94dee222937aa6fb0d3c574537b88722d929bcc51108194dde290913ea6eb2d4c1558b18a6e72a4c1558a98a6e32d741558b22a007400c371536f8c4a117a004c00926db171c6c0536b8f3a151a9b4c43d08922d929b3c2c1203501be46688d3112a3f5c037516ba2d61faa8cbc363232d4d960a484a49cfb39f48b9536397360c5c59c50cba1961512837d06f14ad002600493618b1e160c136535f86b20b3c175535d86b22d329adc7770f0a1be2762c4511d894d6652a82af16454d5e0a0879b2412487432187f51222027a9aac451269d45f63cb85072201104e8be8412a6a7087c58353518a1e0d3c8bc534f842a346a9a6c315013d4d2e2f98b230c6210ec5bc534982864cf29a3c2c126314d160a08300a68716ec10d8d1aa683144c20651238f4a448c43a533f8f3a4cea99ec3b10d6a129a99dc21510a94ce63d08546a65b05040b453298f4214fa94ec513023a39ca803cb5d15320854803525f83c6104a85acb39166210fc8c9500795322d745968b5516c21e8421f88549f5316ec7d44fcb9d1a295c6cccd9916bd3d5654c8a93055a2a9a762c5bb1a35357621c91929a733fbc0ae4d238d6e0c5c3734d1b8f42369c2a34811970e142c5b345f3889610fc93b863116c9165635b8141200d161e7e58e16812f1c9c3918f54801f1d4c68d40098012003c0678595047615d43bb902104da098c5af85870b922e7c04b828904a60adc59d8839062a204412080371ba5025e0048777001e40845af8595047609b42e48b9f0f3e16cc5cc821b16de111404b854711a222041ea40978aea00dc12088170fa6203c11d826d0b922e7c2ac85570c662e643bb902116be030c2c385b3134a033c11584450be6105c10d879f0a8e234444083cf00a601b418c91631e6e3d0435886b3012d17ce22290ed154e0c6479c40098012003c2f98d231a7216542ba823b04da161c6638241102e1f6c00780cf0ab2155c31984171b6237ac9838de29a4717cc0078d231a7318c41f04d238b2a08ec2f9800f219207ac2ab800904c649fc3bb9021085e033c2ac87850c66103c20b8d391a460a0c00e825f05820c3a69cc23b04da17242d985870b0a34e22f9c009216a15640048d350aae165411d826324fe09b42e485870b0a16cc3bb800f204210bc06785750c2e18cc04e927d081e49dc69c85f31bd531465ae887f855a2c8a2f9c79b0be6374c62a8c511bc6370c6f6807b0db208fc1ea880f10fe208c43b925e9a7349f43cd85750c2e00dc120880f104621dc69c864511e235847a08fa51aba3e1476286d900f6176492fd08911ba1c0c1f14d398aea00dc12088170fa6203c93b927d0f36185c2f98d3920f3014c97a806c9a7321dc4118f351ee23af469e8f7b1a7241e2004c00f0b2a08ec2ac85750aae09b42c385c9001218cc06190ed047609b42e484c6a0f31b6403d9089079e0f8c43f870311b93a3e58b83191525002611d82630eee408474780cf05124ca46f280090baa3e3a004c0370482203c40b881310461f4c41d8275056600240368f390632497a747c43b08a22de431880c3164603d4156822716b921462ce83b688c306440c4848c81bf15d411f406fa53a037a007c59510a2003c0378a570c622c941558b5f047609b42c384670eee422c553806b1732114c6f2400f88c2003a15ac15b0621003e2ca885100de41e42e48b9f0b0e2dec2ac85570c661654428806f14ae10f4144822b0aea185c7478cc70482203c409883b11d20ad43cf800f2652316296ec0d51bc9003e2ea800f0bf941e62de859480df16f42e4877700de41d684584c69f531e6c4954ec9a5ba203a037ce8d0c620a242ac8575265a3b242c38cc70482203c4118fa908c241e42f990570c0a0fbc03780c504ea4ca41504fb58562292a139c68f0dd1003e4118537122e09d4139800f00ee0dbc380841111361dc435886b310193ea676485871d1a18c499684611f1d3b267468631265a0a2411d857504ce0a747d4863d08c2390c83a8ec89f5318c411d826704aa29fc2308df31f6a0f2c7d4532f96aa0ac4526528f85622d549978b5890a34a3c428533196622cd4997c3b115614ca614e8ebea51f1ddc84880aaa04f4a3c4094fad8b3a409a428c595047621445af8a570556085c592863116f610f413682630b6617241298b9f16761e7c35b831522c62e62428ce8d0c6211847468631265a0a242ca823b0c2e09b413185b30b0a161c2e4824b053a094c74a9329264a1e6c35b892b1d7e465411d855b0aea08fc40788231f5a4cbc0b882eb0276052c15d8305059e214418e88f504e61754322532f8266454a996c45508762932994ce8d047609b413185b30b92094c74a879b264a24ac8ca821d0155) (q (ReplayFast.packedGroup 6 0x2e240a1862f0c564eec3c28e9507c22ce2348c11505d113663d187850e362ce40a083e186262e0410980c10c4e18c43bf87770f0a4064574811d02d21fcc4368387068e0d241a78b4b173a1a8416483410eaa1a1426c85248597189c060863105963f8c55242cb9736189c31785cd258e057c3d191ad24490ace34882890fea4d2c0048b4505661e14318862705961afc10d933911a2213c45b875f018218ac317877f20320f8438f86a10fba456c3608149153a12948ab846925061a123eecfe315411c7e4c7857322b626621f0c21b2672233c82e88cd112a185c3c284bb23aa2a745428a9f0a121a8480385b31a3617bc38f883d0fba02441f0483d8efe185c0ef817302f2104455183d708fe13b238fc77f0eee0d1c1a7875315551afe31786310f0a18ac3af8fdb0182189c74a90b4859703045aa8a99218612ec596901916b22b748ad820f1166233499c42b3968a1a443af80c105121fd49a586270c5618bc3188009042a4ce446887f3059605047a882b30626464c57e83470c62189c0608115200e1a8417482ef059209847e8917301020f82159c0090c6218bc31586270fea0a249a5869101821d7c5a28215267223443f982cb1ea2033c5aa82b3107a20fc3ed86bf20322b7235fc215267223444c289810cd205041b887f311aa1e84298877f0eee185c35090070b66346c5ab85ef023a059c0349025068e1d4c5b1871f0bee17c446f86bf1015409628488cf20ba233444a916b034e077c98384109ea305042b9898706262bf44ca811d065b40644af42cb842a4ce4466889510b2234445b875f0182189c31887851ea2423c165832d1662409490c8b350762329c8ce84a303be1d9423490190efe1e1456c86a10d0a0aec1648b2b06920ca2812c75f211e18c410a832d16620304313877f0eee185c3c2901915b21a8480385b31a362ccc2f790df023a2cac164868508fe2cdc0bc916b068e0d3c920432d8f0a3a52165c8cd112a216446888b716aa2cb4129871b1fa20c441868b5904de04ec15d82cb194e46745a081df0eca0cb27a8c02912f6094c8b982c106192d1634880c10f420a243fa934b0c4e18bc3188009168a086c99c88d1121a3d448b390251fc62aa28b3c5cd01824b1c85acfe315293f6e4a68573218625ea7a8c2890fea4d2c5a2821b26722344486869101821e8431386311fb62ddc7a88141204a406457690f5170940962dd934c9fb7002431786270b9a4b1a7a8c21b26722344486877f0eee185c5bb8b3d216a16ec9a183470dca17bc343872324813d261d1839f1332361e910897a968b1a4406087f50c4e18c45a28fe315312d1600486910fea2d8431886270c5e17340678289269608549b588d1121a4b1c5bb8b448d230024317862b0fea3f6c318828926961e1434882b104364ce446888b71b0e3a549c68f49097646527a4c6310d220a243fa934b04361e14317862708ca00243158fdb1b0e3a54992932f0f420c4c0a0916723460d1c08a86a105d23d443fb8f49092a463a74ac2532461361e14487f526961a4410d933911a224343d087851d2a16ec9a693252186094c15a84c48d230024317862b0fea3f6c318932f0f420a249a58a49247e23444668881112a2ac4348939d232a01ac80385b307a91c6e12982b48d231fd4318932f14921e8491f88cd112a2ac41d983af251e2344486861719ae08644c28981001218bc3158fdb0cd2189c232853105124d2c3c285cd1d2a16ec7628d870ba64bd48ca90c302a24c9425c918f0d6e11fc46e86df16b61c6c34883d920494cc601f8138903b207415f52c784a609aa941c2bb05920c144fc824b1fa149063a98b3ea4630b1418651d5929a15cc0a883a3073e12e2803c7770f0a4eca7edc935056234ce4c189870ae52dde9639282968b057c3d082b3165a401c41b93571a66027a3fbc23907461a0c2b947f58c5618bc31880090eee185c3c2908b121e2d145528b7916724eec29b843b06e205043fa923b072a295410381eb03da08841c7806b016e48c457493a1097211fc5c08b91023a05e43fb47f5954a2ce45cd93630b761e6c04f89110fea33349038a54968b243c3bb908b0c5618bc31880090c2e11449e0923b072a07ac0f6838f24622d1454e8a95129a28c405b8b7708262a825bbc7a10c2e1e1425c847f1546335c1ec8a9a968b1ddc1c783950442081c91d87a108a214c430b854711a223343f988b7112a3f6c90c938d00d64cc40b3836506b249045bb8b7f23aa2d12920c37111a222dc298915b016e4904572538d949a29148ad8a509fb70e541038777071e0d1c11081eb2476185c3c284b907460d941ac93c306e205049e285b31fb6293451c8a4f271a291a7edc451269e1e842a388d10fe601ac0b38fdb15c204745ba4fdb8f42151c29880b724823f6a9e2d35b263a1a842b953c396622b645998b2b271b04749c653c18eee41d28eac6c124c9243e8ea8253121d48c61e0801d04aa48c299dd33b238e027a9dfc365071d25364a6894f0ae54ef64d589af0ae5263e4c789910ae54eee4ce899f0ae54ee64c989950ae54ede0d980aca76b0b1418753b38d421be2374c6c102921dfc3c288b7109e1ba29d8c2c522a943d610a811d21ea42da9d7c50516dd4eb63078752a757050c34a921b092a468a9d4c41317154e9e2188b6e8ebf08dc11a8fd08dd3) (ReplayFast.packedGroup 6 0x5860a7932e823f1734136411996362d5203cc1a725ea18d400480790d4e48c203cc06f1fa221546288635034e17cc0d4821f02be00243c6877f20ea49cc283807924ee0e942fc8f9d1f1e4c042918417097e2c1c25684ec80f301bc7e88c51042a069c2f987a10a8e215483a87eb0ff6047c08c811502c2141c46788ef119a225483181a9043e14c430b916b251e0dc41898b17130226145aa80bb22c2466c3e283b5076601e40b9801122e241bc38092650d760be414c832304e24074405516b80de18d40d381a90012012e3c28c33203207ec05e804b22d51fee0b087eb00de3f4483a863510aa314410a81a70be61e842a388cf112223443f981a9043e002430b816700d242d480c81f503f602fc05e804b22d64a3c1898983130e492407c812f0ff645c4837516b8f1a1dfc3c587770f0a47541889233214a12662b586328097091c09b804a82c31fac0378fd118a2215483a8507042a069c2f987a10a8e233446888af0a6200243c6877f0f161ddc3c281e3027607740a0814302c24a3c58f8c3323aa486c187831120de0b148528701239e0dfc24c47eb80de3f4483a863510aa314410a81a70be61e842a388cf112206a410f86170fd6045408c811f22d64a3c0a09177216a40640fa917120de1fec1a591928ff72c5c4c089850ff62d528b8c77f06ba47f48c781c8a2d701bc7e890750fd604546288855001218d410a81a70be61e842a388cf112206a43c6877f0f161ddc3c28c3323aa42d480c81fb017a0c4485286330ad648cc123804b81460e9402550b5843e030c0769277012217e49bc47fb80ca0dbc10a87a10a8e233444a8531017645848cd87c5079601e40be934f002217c42fc91708fd701bc7e88c5110aa141c10a81a70be61e842a388cd11a222bc3f9853100121e343bf878b0eee1e140b48a6f03c607740a08b1f251e406c15a8c3323aa486c16290a520de1c048e7834b0933261c2b9862907824e020d3c06f1fa2356c62887a110aa047428490b7119e41740d3806f1fa24bd43bf87770c2e1e1435386f90b664d542f78753068e0d7c3f5817720dd069e0378fd118a2356c42a90b50f4242dc467905d119a225442c8509023a06a43c29075268612641a387eb034e05cc0bc809101e203b421781fb01864cbc9478313162e2d6c9a58b54893301bc7e88855216a1e8485b88cf112206a43fd928f062612645aa80c301ea03b4217809124ee17e49a0449980de3f4442a90b5251e0c4c58b814106e214243d080bb093205cc7ff47fb8f4242dc46688590a123f440d4806f0efe1e148b5932f027607cc1a0906f069a1fea9a1c06f1fa231446ad934320e94d2e3bf919b07ae45729a1c06f1fa221543d090b70f0a233442c90b503d64cbc9478313130e260c0f492f50012185c24c8b550c5a18a42b990070b664d542fc9276893301bc7e88855216a4a3c1898b170f4242dc468811d02820dc44668895115e14243bf843f0176466c7ff83d702f22d6c276846909314cbe8b5830ea16b1e8485b88cf20ba23444578509023a08540378fd1035200243c6877f0f161ddc3c290f5216a07740a08143068e06849478b1f0122406c15a8d5701e2429493f922108d21a0c3fb849b0bca1a1c1a18ac9069a41ba992c2151a054c262dd86e6a51f2c4c1568b2ca50710bc21f844b01ea030c5b252738bb61832920c701199d2c6e1568b1aa4630da441b521b830a0d741608340a3ab08d411c830ca31f179404e516b85760b0464d906ea2cf42e437248378efe1ddc41b50b58412440446888cf0fe64174984816895831dfc3bb8ac0a1374994380834d12361cb2470c8bf11c12c7e58f82ad16b141d65b182ad1651409628a9024a0df2d041568b14a04b326c1a68177161d3f6e2cf85cc9fa34c8c0d44f518b761b925a2c7a10d1e141c3dc86e50eca18f43944ac98eee1e343c5877f214a08d4037800915920ab44c3909b16c52b263bb878d0f161dfc852823512e6426c59448b3855a2b5a42acb1d055a2d5a41bc7530e37176c30744d98c5a2b22159c2af162906a603787771d1a422c93982b309b20e541038221071e4d641a387a10e36142408e90b711a2233c3f9905d0fd606a40bb81dd02ce03541ac8a468e372b5c1578a3889b301bc3bb90751d190ace58e82af149d01be159806f106e189c38d84d9154d1c6e34c862724762d7c5c180c10c621e1425d871b154e2cec0a0831324762d7c25d8aa717321e9487a901915d520de03780c10c4e0acc31888371fc62a9a41bc62705660a2403780cf056e20dc40d80090c5e18c45cc8b9f16f60a2410a879d0b9a4b1c21c8b3b10aa482418b86b725f2458a41fc2c9068120f6575834f17411ee63c9868f0dc501be00482b30f72189c3188b9920de2dec52b80b70c2e1e140378aa7218612ec9d48b3a80df0024159862714ae2e6410c863120de2e0c5bd80b70c56185c232806b0c1e2dbc1d285050a8201bc7c747f58a1204742a087dda1e6059a3dcc6310c4e2e648378a5717062e7c10c879d0a8e236443988d1121a18ac3bf87770f0a4bd4553908b21862d7c59d831510ea1adc68186e3068e2e8434393ac8e3f006c01480ac8dd30c4c59f46bf830a4c62165c90d0dd21a1c90d42b380121fd41598b5d0f7213641658aa489b3030431383e18c623f8a165c2cb0f4618bc31593bb09b2))))) (q (q (q (ReplayFast.packedGroup 6 0x10e41d889770a8d012e4d389a30f1a1dfc3c587770f0a056c15a90a5009618a49da85728097406c5c1804b05822bac86f8b4c92fb01e45c18aa7035201bc3bb8a571b320e541108b99071e2bac1a387f58a120474108806b08a615043fa88cf03ba4e124bbd1eb22c1104e05d843908251fee0a7915502e20b5c13642f782e204b409a9248859704d40564271a6ea292a0f3c7490c2506a691893c103522e6c5c2806f130200243108623277a26bc4d584c703ce49dc57641e796c21e9410d8223135e26ac3c28509216e233c82e93b104e106a626392312782264c0378009035226744cf937116ba088c0f3927715d1079e3c286210c464eec9d88b39062a1adc3cf862516f214dc59183730efe185c106918d173a1a8c8bb8b4b069205dc1c3886d10e221a448682cb03ce23749a68b8902761c0c2d98171172209b416b927c8353131c91893c1132601bc00481a905ee0c541bf87fb02660c844bd897711ce32fa3fdc21b0f3a01bc3c287fb0ade15c49d88ad9197e142485b8223119e4174138c27104d6098c329824721da07ec9248875825a05c23fdc0090f0a24d458f8223029e47548aa817121820b0408a895f219a25fa17bc4c724624f044c982f7081a131a190c133043a3faa17bc00900de06a410d836d0f3a14c43c6877f0f161ddc30b878505ee356c43a897d0d4645dc3fd8ac915b22b6c35b939321c245e446888cd068e213c46e8753064240548d682fe9593086c3c6877f0f161ddc3c28509216e45e4467834720ba1d4c138901504d51fee62582ab0ff62b245234c4b95ae2c54564c509069245e24bec06f001225f44c1c2350466098a4becb1f0f3a41bc86088d11f9224348e248758c4618845648aef0a1245e41a3834918a22d4217bc0090f0a053c8ea93b1061e41bc86082c111b2257c4be8873069221d20d4c79d0a62188c31286210efe185c3c28b171306261c5aa83730ae64ec459686b71a5a0bdc56e81a90266239c5a08a4919ae2dd41eb88cd11ba49943818b6326ee2d6a17bc7851306188c31089870ae64ec459686b7162e18945aa80bb06e61e742988617041e142485b88cd11ba0bdc5b19177168205dc3818fff16b604ec0a48c4b16b10bde35b879d0c2e14c458b8373216e233446e906311a222dc284877f0d1e426c37f8b4116b60b240c8834504de0a0c046829909da0bdc234847f094a2d62696c7851306188c31089870ae64ec459686b7162e0dcc3128b550f3a14c43bf87770c2e4a0c0d48b411a5a2d8c1b486a321ba1d545ad84ef11c22d4a696c68f1a594a0e3c289830c4618844c3857327622cb435b8b170c4a2d5405d83730f3a14c430b8add041e142485b8d5b11a223345b182cb11ba45dc5ac8b4102a21c0c5ad8c4b88fe12e41d78439189549f623f8684997f2c4c1558a4496eb08642208546932701bc0048b8122d62d5c3118621277226544c9878527622ccc18a927716ae188c31093b90c4a2dd45718cbf170e45dc5a383491ab948c6263807900de1ddc4d189a7173e2e645c1908b1b32295c9188aeb24ef04cc473523184461ddc8458b5f04361e743c290b70a122344467890d20ba48c459d8271238b47149a65231829e45540b882c1022a435c5a6518d841a0d3c48c8bcd0f7134b63c98b1716822cb41b987010d6e34b28bbc35f18a1238629b8caf0e06238249ac6230c4201bc004893522ee0aac4b747fb8ff628e28bbc6230c4201bc0048935218245c61558972a2d72d5c58e82ab149d3146310877f059231424bec97d12fe4302801c1410d6e400a85ac1eb231941d61d1839f24422662658c433196141be31186212772430485b895ea05f06148b84fd18a162dba0d4c18506ba06a26adccbf1a061adc5968d1ba6a22b6265fcb5726a22b8a628c1a9067e2d260c68282968b07ec07a4b1f92f625dc8604b1b8a1a2dba564c9b3136e15ca35dc21526d642e435d4985a6e628c24c0d39f16c11fee56e87eb85562b5a35dc79d267517ce0f48392835318843bf8341068608e41648283005243020d3cb831676050487a416184be09aa03cc635001205840d386a7246201bc7e88079205e069c3c2877702c2314442a86a70df216cc0d484bb163e17cc38c87a10efe185c6ad820f0a1242dc68d88cd119e17bc44a905d0ea61aec1af8cbf22ae41bc04892aa8d7702c40618ca70231069e0378fd100f240bc0d38d5b081b04cc1dad0a30767054425e41a79fa201bc0b0871918a2069c31a8079205e21543d081a90012083c28490b7119e41741388fdb04d509c6111878d0efe1e2c3bb90a504be01640a69157040a05c40488173022a06820d3c06f1fa201e481781a904461e140a79147276245540b882db05a62b220b0c06f1fa2215462881a900f240bc3c290750a0e069c25d8b1f0be64ca446888cd119e22dc42c889104e2356c0b0928f22b604640619157012249dc17cc5f9081909c662885072652233c44888cd112a18d485a8119203202c465341a780de3f4442a90750a0e1e8429881a900f240bc111861724fa069c6ad928302664ca485190ad119a05448b88b1f20de1ad493241a780de06a47e88079205e1a3c28387a10a62088c3c6877f0f161ddc30b8785216e234446688cf121a21644778b4502c24a3c1b886b7062a42f484d88dd0b6641bc37f826b16b6429412f81911691) (ReplayFast.packedGroup 6 0x5842e38b1e870b172c9ce42cb93ca278c4e68315125903be1c293a90efe1ddc3fd86a7273a2b043a987510b660d1c1af84ef07c21ddc81082cb22ae030c07742cb844602441658b45085e002454793c915b92a3e30b93cb216644c23fdc38507c20e1411181611fb64e048648c5906d24e120b0cd2d04461e1413581610ff64d2c1658d5721e11ef61fb8eec8ebb3f0c9d38b7a870b1ddc81093a90efe131c353939d15821d4c3a885b3068e0d7c00484ef0c2e44848598ae9270e2a1c8598ae9169605dc3c280f1168a02443ae87bd23660aec82e87a3061e21ac5688384950f2a3c54353cda406355a319cb77153112663d0933281df1264319845d01dd4f2e8598ae8a7932d745a0916f841e45ba890c4ef150e44829c3c42f22630bdc5cc512196ba2d7c3d0910111a623d4228864a8ebb2a3c8598ae9169605dc3ae42f78f46448489840ef844603bc9c382f6a48f08348fd50238466091c0174bcf876605c23aed1b3034a1d743d187f920462f3a7a3cb77248e2aa270ece1d07f23d1a8bbc35f06852a1e5439176a78f0d245a153c5821a12228ead1d515d54f0e99c85bb26654f062dd864aa773092430753b78f460e2a9dac06902d519263d18648a7534ea43278609273a2c7c9d4864f273a131a9d9c5830c1d4eb66c0860e978344443234ad197820c4c5685133a26641029d4c5db26c2183a9d0c10702714e763bb878527194e4e3d0911897d72fac2a05391843644ae3d2912aa18b4314574538d8d4e1be28eac349169943161a48b4a958b47545624ac3a3aa056c15a93b515852d268628b49213d4e1e0f581fb01dd4e169aa82cb82e240cc1654bd18d6a1282547ca87042608345474af197a20d2c1a78af097a32f441a48b1090031c040bb872f90021cba9c0c77f0eee44748df8752a6f3324442f91aa903f167440f52178d0e42f288ac50b0a8929a651d8a68a093178c20b83ea931f08644c74dc58d1e141c8f3491f9b8a485c48f84071f09263e04a898e9bab386c06a8dd48c9b14543264a638f26412251ec06b08aa16ec35a8143222928ee51d8a3d069a298a9bac5f924b12f8e3cf8be2a6e73b1c1458eb091c313e44704a3b86960d3c51d4161829e05829b5c21926d54d8e10d8546a46323bc39450f18f1a1e2c91890f104bd2dd6089848c957b1e7435a8abd16e94d5e81784b8a6ab053c918534b8266428a4d5c2c113560d028fdc6b7062a2a2a428c05710a1458e10c9162a3db1e7c8fd51638f3a114c8b144398f3a10e48f6534388724e429a0c3bb00c5297e35a8a5ea6770b143424c9f8c86327a301c66d0c05437686e8439088a27a2997c77f0f0a4e1a955c0bb05312f8e3c98be2903f015c40f51c18a1e4702947c58b0c154a0e35182c505cd49fe3d183869107220c1e946338ace15b43194bc38f3e0e1a57acaf517860d345f1527d921a4d3293bc10902710bf60a082fc9f7317e47dc4df78bf233da6f9c5f9220937c66f886430c7a37ca6f8cdf10c8237da92fc0c3084d2f863ce879f17c12a2e3cf8a8aa46702fc031523180ba3572543c21b041e085454351c5986648ca8dfc5851fb546b62d383bc968b07ac5a25177956a082457a511d8b063f6a86ec9f308622812866c5170a062fe20b0c14d02c112662b284989abb1e343bf878b0eee357284dc5e307dd41be061845c82c334b40b050338f1a1e2c03fc07f00fa0812817c05b0781401e35a83b124be129a801c07f276d3f8e2f282829b3302241024d5da14a097a43acfd310ea00ba6adc0c11fc50f8606083e09a670b441a24d2d8b3e16a41354c51826642aa625c149132d2c7e31086230c4a1e141118b1f22aa1fec619814f0fee426425c84bc963f088c31186270c4a1e1458f865304da09ac123825f003a05340b88c4b017e455a625c78d0f1603a410281ab01592c7e11190ed03f602fc0b8825f026a04b41358263213208cc25e84b907464922564c1e9237d26be1609319135707cc18749a38bc641624cfc03f015a26760128138932f13dc0bc8ffe931f143488e497da4ca233249ac01d019245ca35dc6270e3506a63479002834f01047fb40798a1a3f3a025c35d009501be168826c80970b24819400f862e1aea004c0090352003c31086230b9625f40d4800f0b96401c49a81a9001e172c3c284bb11d6188c312862100de002430b898f0096069c03c841304461fec58f497da00e4eea4b7c43d00d60f4249ac00900de06a400786210c4a188c2e584bf126a4c7480385731f9209aa49ac7851866406c0ad8a7f0fee12e20d3c00f0c46188400489351a6501e64cc89972181012e4b9896f2181003e0d4807900de0024592800f11d6366452b8b9909762e2c4758b5f134e268c3bf861704361e944bb8b7b0c5a18a4061857322ae43b469a842f1706151c46888b700962cec0a486c1094a11a42358b9309da42b403f8187007e02b2025c7852761003e03c8aa700de06a4004897d26462d7c025899d1732269c4d1862d0c5215cc59d831302822e0c109877f0eee1e940d38aeb043e2dbc38d8505088a45e48d18347022a1a84817800e933b2e645bd8b3b0626050410987a51aba069c21c834715d6468c10f8115203207d40e480e91d4e3ce2025c07912fa4c8c5af806f0012012c5cc43d18762458444c888107a1264e2d3927e80972a9c02584be92ef)) (q (ReplayFast.packedGroup 6 0x50fc215906b17f2111c2248405185a29f46b0821f202a1cdc294543f8a6614c4a1ec62528772fe42238c2ca873199ca1a808b07e150ce3c2841f097141ae258842104092c1e2238c1e933b00544ce4667a872199ca1d94328ccf50e4a12800d25ee135458383a51a9a12546528c431ab2136ca1a83a10a5e10bc1f389f5286e50f401f8c55079229cc69e906b083e199c263543d874250dc30a84b90b46107c33385cca87714dc2988447182150e658384dd09b61354a1a92f7001a50941d28d591a9a1254652943b287250caa1dcc430a5e1894982816f1fca315421083c91a7950e662183a10a6e14bc2989059140631cca1b9438960f137426d8b06a873101480a8d60a86f16843658572960f4bdc00685370a5e14c46048bed160e1b1c1d28d591886111c37b878f0c4a307a583c00d0a622fb429b8c09098e0e940a88c4308922c1c53c5435a8620f9429b853116f150ce29b853117d150c62998531172150be2548bf4a85b10042028fdd0086320aa14c5df0ae517662018c8a80f714dc299807b0bb20f8aa11c5350a622e22987c60f0c2618943d4870b0f1e1b2c98752f7801a0f341d28c54801b0124006451987b6508c28c4d8f8952363a024c049074d00360069424a063124424b8d4d24e232921eec5370a660f72674c1c322a5146629985310a3111d629985350cd611d2006c00d01bf35641e68c54801b160c6b0800d080a10041fb8c731aa6350c041855920b24a9c6a6904b09ba33a4456881901bd2c1e1118b0699d319ac621855f0aba14cc29a847d01f203fc652803f038600bc0538139029a05bc583400d801a15d669e83c918a9037e2c480df199100362c48cc9285235340068ca5092a4bdc23b400da85235342c18d610b1233242ba8c55006e00346399031007e19ac299853510ee228c1ed84751a8612446748d52801b00dc33585330a6a035c87f880f102e228c3ed847d001a0262a15c64119f950a62ad855709520f0c00f909c8a331c8428c4c8fa2ea323aa13c07d010620821edc5370a66174c1ed43dd80ea0f72a12cd6718ca0f346d2d1091b49146e0cd851a88ef14cc29a80ff08ed508e43b88c2857b19c415e54218f560e3aa0fc7a10a895076391857d0bf9448e10d9122a8371a7c35284d8a8330de4364878ea82f1abc3c2830304960a9aa0ac6270f9d4c2e046930aa827116c0608ffd281b0184a06541186d21d62a07c5c50b7e15ca7dfc6c70df13af67df825e9b873af476183cb1b8550362d783c0a80f189c7fe940705452c3e0bb8b0f235519ee33f867b0f1d502e365878f0cfe12e219ac0c5066a47baa04c0c50549501e0628284a80b19d4339878ea807412c38a85eb0685500637f84fb0e514ffe097813721c94ff6615834b17910a5e05d8296a6131ad498453fb91e61dac37353f98b061732899c7a30436114489952538d8a1b0c2b9506d88aa1e8c458906d24a546f610b8313237a33329fbc7af212144be3d690e90d861a7c37c5107842e44ba221c217016e1e8c30c8443220d44be89780e4a7eb1b2486153ef85624eda91bc1430d6a1e7c1c5886d0fe622dc4868afd246e125437151f1842247c288bd117276d05fe3d093ee80e301c40bf53f38f4e1d429f8c79b08ae4fbc46888d3121a23d436f876b0c954fbe10c84570a8d410618c9040a7db030c6bc53eb8396024412644b7896e017c1e151fd86ba47f22d5c5ab0f1d4fa663185cca78344f415386312359060e098812b06f643941028183230545fe10b8388a00f187c1d8870122fe4582479c79b2781219e30c879b0b76192c47988f9116e219c80353e784c616942e653e58ac617329f1ca4f16ae0ac45c153e18ac640ba9c2d3851de54b162ab92c480b70f0c02d8820a7bf179c1f553dd8bba18329edc77f0ee6197a9ecc77f0ee64f2c32f53c38f3611449e153d78b92170c82d53d58f3e4f4e10d9132a7a31dfc3b98662a79f17142df905aa79717042e3905a8f9f172c094c7ad0cc9048e06a87cf00d9000e094800302454efe07f80fd1e312bd62cf92c295e32bc457a4be58f421e5c5f252cb806a4b2a45ac4f111693bae0e18eea97c71e745f151778e1a45da5f0c79b17c14476327911ca7631eac9df4e958d9a3a529a2c3172689458630f9160986f1b2c61b53778d9a4ec2025c7110095415e3859376856b1b4c15a4d358bc634d209ec1410279126624c933894ff106c53f4e19880a0fdc70c4f85a0ae3e1420283f71c554f267a08f39080a385a9d4c3f71e6d1f7610a87dca74f178c1f5539d96a64f1c56f4f859c6a0fe47c24fc39f8611142188c10a70f14042868c1a89c3022c27081929c5f12547174d2d9a5a39529c2ce55092e3be29c0c0c101d92fae3d08beaa6432c041a48bc691f723ec9db4da78f42369c2a250c5a18a2d728d9c213264123ee47d8648a26347545af4b4795c60d245a3512186ca420a864cfd3218d1f3e3e7823c9fc70bbc9d082e69dd700fc93b4d2d9df212547784c598cd61a6a5e7ceef1b920f247754b759dde3bd41e68dc8963f1a9c2634ad1968a2b2407a8b07205d2b066e48ef507963baa547c4c7097a054425c46ab8efe1ddc3a986ab0d4643024faca8f088a11444fa4a8f93e2111c51249e5853a3f8a3fdc4c70d07088c5e743e18d062dd21c2c03d1b7505862bf824081df03bc1c28627098e) (q (ReplayFast.packedGroup 6 0x16141e34a1d8b0a1ab2453c62d077210aa444c00d0c4a107c8df83c79ab20f1c69e4843835e04e2334c6430cd200342638cd91886003432185310a6628742178151286610ac1dc8b09095e0e84297878f0bce15cc2c288428cd300342998531085e1bd450e866908560ee458488438cba50ea334ca1d07421aa426c4643801a190c350800d0cee156c29784c702a250cca1c94048c8710bc21488210c4a00342ad8af50a6614c4616800d0cee19e43348447111218ec32183cd18c22f1c68688a710852f1e2ad83a4908714cc29a8d431a9a31cc080847d10860f72453c5330a6a229c8e18d431a9a33c4080847d108601ea453d1f71a0d222629985351aee344c6c9810108fa229c44483db00f60f746d08cf523ee321a584c3a10b1650a253dc00d0b1616446b08a2b87ee350a0c5c18b005d251e0fa842109d9199e18b8e7e870f46c41c3400d885e199c29b85330a6200346078947104228960618a7d08922fe24a3c531001a14cc29b943d181d1ff621284270f0a12de0fd84b880d307d4276400d80d2199c25b87fd0c4a0e8c0068947260627d498749478cce01a425b87fd0c4a18b43c685350a6210bc25484bf184e115453d822315a11ff629a8531085e208421280c309524c3225bc4b700d2199c0068531085e1ff4645839f128e20846cb81f51456285638584ec928f199c3bf92fd085e01a455f862511b714b40778a728ffb10bc29a853118561c2c2768bf503ea111c4108625184d12de03487fd0cce00340ed85350a6210bc25b880111b6285c50a84bd097e2f244a387850efe189426c92fd09da309c3428b0903e6115415d8a7b204a04548634947904210940fa80cb09da0f0c3be87730b461be246dc667096e10bc00680690a62322c1cf88db1042365c061944491b700343fe8069284a10bc97b866711b612dc3bf92fd254112de2179425001a4bdc33387fd00d2236c38c8531074612dc254847f084a497c31284d9128e115451244b78a6a14c421784b7084a497c3128a7b08aa309a25bc5310a6a12f425f848b21c62ef489e84b70b46344c69282f319d512de25f84b7269614b246dc1db0a6a14c489a904b157e0e8c46d84a9227a168c50a84bd097e2f2425b8c450dde451c9a584eb215a2ef458481150a2a409469082f319c9236e21284270efe236a55fc4e509ce1dfc8eb40698ffa199c97b800d284a14dc29a85311816280c502944b182a1a3c60986c71f86363c03484e509ce31140f985a3097101a6a12800d25ee14d4298853718161ff4a258c150d1e304c7e18d8f09762afc333846908fe01a4a1a84971ad60f2462d40698a6e14c489a8bc7140a280c0348b01227e1c4ca07875c80d314540344fc38a6e14c429a8c0b284a1ff4a258c150d1e304ca26847f09ae457c7e15449a1824c127e1c5310a6e14d460586c7140a280c006852f17d23f0c3d6944880d30474034515f801a0e92400c19122bd01a60f081db03ca1d8c1a6880100d2068aa26c5310a6e50943fe944b182a1a3c6098a051406199c97b800d0a5a2fa41d28fc325fa35642df8c44a89714dc29887fd0cce003421790570e162fa4a2584ed074a07d40c5944d21da29daa26c5310a6e2c0455f811d1a8632941fc8139007e31caa25c5370a6200343858535181612ac23f85370a622fa45028a030a5e0e947e187a928934304a23cc430f1d50ae299853118351ff629985310ffa306a7fccd231ff24d123fec5370a623024217800d0cce1ff4298942b10421094061839f1b2e51164a3844913e150ae3128531183f307c2238beca61f11fc26c47fd8a6a14c421786670a6e302c3fe882101864c3653d844917e91ff629a85310a6e302c3128c27088e2fd2034c7fd0fe6059c0348d43194a34ac1fb83db05ba223c664881902c140c61fa8d529b2f109441084a9077207d462284ec992b12bc3c74c8ba65e1092622c70f0e2615ca61ec6251041199e97b8c3d1ab230f497b800d2892199c97b8c3d1b2e0034a12853108062fb47ee8497008e32e261ec00d074a50941d08667206230f429b853117d214cc5fc83e51aa631146b0872118061c2c3a887a928562ffa622cc430a6e14c45f4853317f227c4006852f261d30f6818800d284a14bc6228401080630f487d8c431ac2177c64a944701064c3464a85df18860e8429785311a9a1244a224c838b0212443928c58987b0e842978c73191630f47ee85df002a0064a264c45a062199c1d0800d0a5e3114a2590fb1fba320c00a8019080a366c2ef944da61a4c3c1f8544b8cce354aa23c4ab09be4054307544594164c3a818c5310a6a305ca228533184a0f9450a866707424bdc00694250a5e12f498183a52096494c20f8d5318861bdca239030a8933a9c64354478e1e1e3aa22c5350a6214dc6054d8f8a6e14c48258c089ad7125c24a8d8f1ad55106061842aa86b4a446248cb3079212a4654504b9b2e125c6ac83a91971199e333904b260714dc29a853117ea302c2238449184e322453d504b8cce14d42988bf50cce0e8429b85350a62412c26d94351816107ca2093032887111c61353038a6a14c450a800d0a5e12f49299302a8830034a1cc3a5188550d62b083e50779412e33385330a6a14c4612466787424bdc00685330a5e14c421794350cce50e482583eb07e2005401380871fba35646218c73286e) (ReplayFast.packedGroup 6 0x3f46888abb1b2111ee3c58779075a197a211c44b283d0f1e07f84950cd611ea13ac58d2525093e03983c70a9615241278274878f09041e3880f0a9e208c13a43c79d920902180c7b10cbd0796287820f23cd076e0bf904327dd073e86086648317083c89440df8b460ef2015c18f0315003629785350a6214dc0158c0b095e50340e78b01078e14cc607800d0d0e1db40ed81e50ec6302406f85b30dea168c60984c70b9a1b7c8a3925d12122edc5eb884d062a47ec18086e1068e4c8415d8c150322427a06fc42301bd14be0068cd90ae9073e21185370a6200ac2998c0f039e2fa429083c7140a280c29a8c0b001a14bc2238c11188617642b487130d5a12eca2445d98056176482c8a2b0cd117662ec86698c2635822ecc40518e5108e66c800c839f073c1e38ea7001a073c87c85370a6200ac5f48533181e061c3b781ca839f003401585370a6614c46078669030e0f1c5028a030bb22fa45e484230ac21da417081cf0edf087c53b476983a21d2c30945d9801a00ac29b85330a62303c33481870bb11cae16c83408bb30f1c29b8531005628145018533181e00345f48bc92062108c2b090591a85108e6228b0909d50f1e00685850b22037a0f0c7ad0f521ab2015c00d00561bcc1e387770a6a14c4217842317ea0784254842b0186176435687a914e5176629a853108462fd40f084a911b507862988423085e003401587750ee61ddc1e381e10a6a2fd44f889f313ea229c1f28cd9077215cc2c280de8847003401586f3078e10bc21187a90d5a162c2c286608847003401586f303c20f1c297842f0bb21cfc98086ad14f6135425e87770eea108c45345d983c200ac006842f23b217645e4858b0e7a4a4a2ecc02b03c210bc8ec83c7001a16447de942d0d5a1cf42ec44b5844e0e320f0c5310a6600ac4908535184a1b5c3ba800d0ede1da40f084c7096a2efc80d82b50576092c5058bdf21864d9c16d8bb117961fec53e8455055630b43e387a9105e30c442d834b065112d62988533124212d418a8a0b17bd12d6490802b0a6614c4395890b18621eac3d48bdf096a30b2485c9211216244c4398909109a00ac3b9853303b607942988a0b17be248c5e14a0b805614cc29887b128751cae490890b0056003434387690a6607943b1853128761ea43d88c310e562f7a485c00d0d0e1db43b186e28e571dcc484890b109a23bc3958923868e0d3c1a58b0b17963f1490d82bb06022efa25ac00d0d0e1db40ed87630c76190425a49218056003429985310de630ba1e3c531078e14cc217802b0eea1ddc00686770a6a309445385690ef614bc5fc8449088e29f461680c30f5a20841f8808b20d6088c26343c7924200ac3b9800d0cee0f1c61c84e903ea15a43798cd917921cf494787b1085e131c9bb90ed08921db42988a7915022a0c51f8a610dc2299a490c02b0ee6003433b83c7187214c45f686f319b224843d48abe9243156c2b185cd01bd0f1e015800d0e7e1da40ed87630a6a14c44908bf50a5a510c6158c170d0e1eb43d88c2917ba012c9fe83c7124621cc5e18319062a2b2c9bb8bbc93eb10944a38820924300ac00686770eee1dcc3ba852f085e229c4a3882109ba108e39f877b0de6108c29648a7896e10aa211d06b043a131a015c00d084600ac2988bed114e189458348a78cf214bc298940506f2013461f8bb905e63102211d423005614c4217892113ea282c51284d91b2e0f942b986cf0846229a512c53100560034217858b0b0a415460f49f587460e841cf8c8a924300aca1548db801a16445e34889988a15cc1f284ea905b495c01e80fd10591ee618a8921121a1ee2370c315231919a633a8677187117662ec8d9a8cbb14b4925464383221c5c1a0402b8056508a1e3c72d0a222fd2015c3c7005614cc2988a24896b0e2c5e686e0878f0f1c217802b084612d421283e507421b3c100852f001a5014061800d0a623364a228bc70ae512d63be84b5128d108e061820103f614bc217878f08460e7c1dc800d0a6210bca228c450b16161432e8a72884712e426f8424878f00ac0fd800d0f0a18b4314842309720e8c33b86430dea0f1a321c785005607ec21184b9001a19dc1d186250c5218b48df83c78c860f1a015c669005610bc453800d0a5e14c444484af11b620844f88cd913ea1bd46218d59280a2c2432e8d610c762ffa4fac00d19b2131c4fa8abf030e08746218fe4957f14c46018afb0a5a14546a949f58a5e1c2ca2348db80562224254842f0efe189420f92fd11b62afa444c00d085e109c2158cd911121bd41e34669885e00344fa86f50cd2109c630842a93eb00ac21788a7001a3364263815113ea19a4213842b286619dc26a8b09179119a60068cd900562f9c21784a9095e19a420f8a2b157e1d246b046698e160034297842f104219a43c7874903ee13a24fac00d19b200ac5f3870b0a5e10bc4fa86250856310c64a4bc99792354a5f3c02b085e003466c8c2707ca316c37686f518c219a42c58be698c3003466c841f078d316e0068cd9184e22240158c27001a14bc217842b095e19a42c586ad18865012334cbc9188619a2613c42f104228ac53d862524e635825e4c4011ac119a6297878f09b6354a015c42f005650fc41046438b223f7400c857280570e84321842f001a3364334848d095200ac21584d9178f)))) (q (q (ReplayFast.packedGroup 6 0x17743c74c5d82820c5c90e4c5ba11e15cc2f082a498971dcc3424c438bb617848964c4183da1ddc1524c1f818e307a61fc69f0d4a15ca61ccb611d262e7a617d1e10c09073e3d681ce984b17846124c2d80ea0262615c363212530a662680ac984f1dd43c2866484ef0c7c9758276984b324c1408085054d307e1f48820982f1d249474c1581820a9a609c0c30c4a116c4104c0f816e329c8f5817e9817083c27b854497f717844fc4bf38f5243ba5e0c44f23a121f6004865e904b13541f046eb844a3faa1cdc10d09aa4f145ef84ad0ad20e6a043c6ed0979014602486eb1d56021c2028f1707fe3c547668dcf00a20f2c4128f1319823ae2412cbc1051620947ef8bfa8dd7021c1ff80491e2a101478b87c11e260f2c6e7439b95220812043c04907fe3c542028f17010e3aac3e08f131e3a1bac72d839b1d9920e62f384db07e10e6e01c82611b9e3a14786805307351f0620a940c87370594091422da616442c1f6408780921bac72d8039080a3c5c2038f1b07fe3c541168839010e106460483ef0c0a13542b08eb9277e3c64817807307363c4c02b87c1105221f241cc049049620e45f98eb907fe3c542f5808d1fda0a0a5f9c04917e63c4c7668bc1051620947ef8fac97e701242028f1707fe3c5420a88388dd7012478e8bf30dd53026043841907d921f65e08ecc8dd7012475584051e2e0dd468784071e360ffc78a86eb09b6302c7f88049080e3c6c1ff8f151d561bac26a84db080a3c5c1ba8d0f181220e4207841508320f941f38f130b3a015c97983b710fa20ac40c8c0f27d2162487f8e84981f01247558ffd1d9a2f041418eb8907310140248f1707fe3c54302845d08be3ae431a80cf1d9a0a2c5e082b7904a20e415b4c0b8ca6105c22e4c098eea196c607845c8dd710140248f17080e3c6c1ff8f150dd630243ba865b08ba10546058f19194630462b1855b0b99302e2348a8e98131bac02483ff1e2a4c2c75c84071e3614940e28523080a3c5c82483751a1e3024605878f27be303e20a8a8e981701242f7877d0ea60b8c7668e85051641da375c40700923c6c29281c50a4617bc3d38c0b0efa1bac3a94c0b80920ffc78a84071e36343c1ba84051e2e412429187a707421e3c2f383f1004e4f5a604c67b19452fce0248bf31e392ffe26e81af0a492fce02483ff1e2a101478b8dcf006609847428ecd21fe035440b87d317e64acc2e490791e252fce1ff80491e2a3b3400485a5046a0e842038f1b17e62ffc82d8c450a452ffe1ba8d0f1fe92fce02482611d0a43fc40988e91076203c41183ff1e2a101c78d8375080a3c5c6e78ecd01aa3c342d28235074217bc31a865b0ca6496c15c837d06fe3c440e28bf30ae614b425e93cb17792fce0248e850afe0ffc78a85cf0bd617f475c871924f60c741b54be9a56610547ee8013002a4aa41e04be7882a0f025efc4d50919012602483a497bb094c1534bd78d92451a5e6c509125923ee18982ad11f52f260bb834d03490eee31283bb08552f1e18991a897830a2c6374bbf85164be25dec53b233d03ce8d5817726f2217421787ff01e6024466948c18cfa0b3a208c55b0c1507661ec870302fa32bc26988c103b2226c2084bb78b1e09b25d8ceb31d960c7c76a4b0986d2039e10f81cc81c303840ec80e690df1e6c436886f121a23d49fd4b0786e205044014b01889637da57bc1f306812b2e27983d909a715148da84d2957f1e746254abb8f620e3a41fc711107d263e226898e951b1e549ba4a838f624082540c359071929f622b8bc120fd29ee13f80851b3129e6157861b14ef1e840bf8457266529861f09220947f100c2008e34857b040415e4a359d320fe474b4a2b9f4210147c64a258bbe0fc2505c213246d280e2e185c90ae527c669c82049247385c79c83f91e6d19a61f0926705cd18ce3348632924315b42af860a921715ac2ae860a920b15842ac85cc91b71b2418748a785860c2a417c77f06811fee0c081c88edb430432f47638afe34ec87f46e1a19e205a1baccfb0ec6357c3b687fb0dc20dd23fdc377212a4a246a083ff18e11db668b87630f1a0dd4417925b0ed90dd667d87631a2e1fec1ba804d04020de41bd8b1305e60c4c6858a93252e216e0489156905f33ec3b18d170ff60dd410083790dc20ab49448b3b22ae1dbe1898aa686eb1e341bd83751d1a1dbc92d8d9c8ff701341bb837906f60dd458b8b2d0dc20bcc140827f1a1615a46a3476f86f20dec9cf8315197d1db61bc83750ed32cbc5a9831516e11d8e67d8763250233bc9578d168ec70de41bd8cfb1a524a043708b1306ea2c5c026824b03fa07bc68b826306260b740b88a928dc301341458cee8cd30df47a345d98426085c51a45918c3e4e0a297caf717e6143c5f64487845e01cc3da42038406355223dc6570c21080e101928519a1080e29e820308f6121c3ec83cd18b911ee22e8d848407080c6aa804308f6121e6aa90fb0407317410185d91ae9080e1018d9f0b02321403a83990cd200ec1158241101e35543da852f196e4a440024203990a00ec115820303e214f468280ed01aa121c6b6839707961f642c285d91aea01d46aa859101320fe422f8d848b2319a43ea87b50a5e0ea465b44879aaa164424346698a7614f4028805319cd17665468d548aeb16044828c5886a300fc1a8452f81fe) (ReplayFast.packedGroup 6 0xe744f3868f0bf23e9217fc31505fd07660ec89948f73322c88190e083b326343e4856f0aba07643568fc3073a1a3c2888f9f1f861f244c6851111ee1ee44c381d90a4614b4867877321211ee644b8d910f26225c9cd87b913b123de1cf83a311c3488425e48b5862e4c9244bc7010436339242dc21b0f3a0c649d547fd89de345c68947c983b226da381c7030a2e144c508470393f614544f541d983b20e8c6408029003602b438181d91aae2852381c1d9074632044af898d03b235d42778a1503ea0c747e187c90e061e745148d290ff91c0e0ec8a1503d21c0c89089868ffb252404a89548f933f0c3e4879f20911f261c889870e070d240ec8a1502e624e42b7855d0ad615944c793ba8ccf1e6c333444f8632084c9f7443f8aba15ac30741d9933634940ec8d93087e0e8487088cd117a263465789911a72304c4ca8fc3116a343c3e183151e9110fe2788d0a886b11ac9b244338c32186c7a38d3913810766514836f1f860e7c1d1843f03b227ac4f989f7137a27bc49f88b50a6213c4381907f141a27b20eccfc3073e0e841d181d9137e10cc5078a27144222d450c84670ff910ce0ec89bf1a7228a41b78fc3086614cc38184351b2227144e489490ee20abc22788f511e510d638185331a7228a41b78fc3073e0e84279844b0a7e235421a88df0c2e119c21244358d6a1adc4e087c91b1d10ce1ce839f0742282450f89c3128a1414225853f016a0abc53c861b0432038c4698beb1fae0ffc07283cb1ee10766514839d081e118c2198441112e186421a81d91412287c4e189450a0a0abc10c8cd701c62fac04888f6886728a44f481d91412287c51089450a0a10cc29f821b0562335c4698beb1fae41e221fca2921e626fc21f89fd11c2110406089e903b2282450f89670a0a10cc10d81770692437c8b6885b12a5238651488970c32238244bca271442271c219889693fb43cc4df843f13fa2b2c30c861f138d2b2e29b8a2906de3f0c0ec8a09143e28844e1850508664ca446688d520c62b2c46f8367130e0ab4859832505292b2e1cf83a30d6a1adc789443f8a6e28a41b78fc3073e0e8c4f589f313ee26f44f788b509e210fc38189ed141a4ca24fed0f3137e14dc514836f1f860e7c1d1844113fa27ac4f989f7137a27bc45a821b09e21c0c4f68543141b48844668c97139d27f622090f3137e28a44f488e19336076647084f308660762470c36f1f8636444708a0c93d31d9c30c8a271442086c219817d159526fe514836f1f8627f45028a07140227a429888b5089613c43818f470a7e1adc46888d511be243430d89bf08820c549a68639125943ce1cf83a320621e1454750d581de40c2867c3a1074613b498084e4a0f30ffc8d75077812a38b2835c0ef18294166077865ea0ab01ac49d504b842a468a824c391130d40c61cf83a11d99316647e8c58a05f43cc2a1502582862bf27f6c0c117b93f7e30d93c292ef187c4bb4fc38ade15742b58565277936461cf83a30d6a1adc6c84fbd86ba477a509c5350a66284a333c5bb0ccd3d5e1a690d49e8f0e7c1d189d1244227fa6c7c39f0746363a78dd24f07964e924e0c39f074626e491089c09e330e3c4c34f158c3e4bb2789ca132442275a788d231119d3b563d287991459211633888449d9b030c2164ecb8f32441a764c3b122c13ae63d182ad0c95272630c861b140a34e44e2495185620abc220898712a223ac4e44da7887e18646d34eb385620abc22089c09d57277c4008a129d2f1bfc3cc872c9d2707e43c74e858d920c32422c101063e0afc42290889cff14d4299847c86370dc41b6831a9cb724e44d38df785620abc2208972849f00ec1274d3b806e15fc69d82409b4303bc8964d9f868e0dfc4c38d9d8f5e0e3a57bc2c1061a0c2c3be8af6937b186c30c89bd1a7227a26cdc77d0ea5286e4ee92211435225e2798896942b0e841d18a149b0b0e7c1d08d209943143c1078797194246d488040f3869a03ca6b5cd6b1b0a25aa583c4bf25f612e2220c441240e261a220c987088230ac4af4441930e364c49c820b1a7215bc2ae856b0aca0e7c1d18991136e14dc05b890f12f60dc49dd84411922233446c8d99160e1f144a7813b0292422c4cc8775097136661d083a302f205dc4cd8d97900225fa6c9d3b1130d25561058a0513c625545068537016e0dbc0bb8d93229e46da6c9c39f074605040a18d9193b2488450b4d8f927648844a14a2f8f3a14fa514cd8f14521e845174d8f8f361e745134d85945a13dc5114d7587420e8c98a4d6d8c324e4a6b5cd6b0a06143c50f4d6b92d213d44b34d5f84de4de26aac2c105cd351e1a692589a7318c469c4d4187621d848ad4d39873e0e84066842c839b07cc0f581cc9a530e7c1d08625085934962b7855d0ad615949dd4d218c4a109268bc18723c5344e28884f9144534467cd8de707963dd2687d171127133de10d834b19ed342e27989ea8eb703343ad4d07843a04cc0e648db8582236a682c6c9061e07ac1ca4cfb8aae158c2df876c99eb112c2fc8bea99df3d5c1774ceb97464d445764ce7843a47fa672c34b1b89137e3c784df197d33463a187370f1d32fe33d848c996f183c48f4ca78e722b4a651c5090315325610784f72195322e1a59258960713cc28685051605217e42f8c9a990b143c107910498e317a41414c618bb6)) (q (ReplayFast.packedGroup 6 0x455c04881211a720e0c6cf856f0aba15ac2b2844320324eec4ca895f1b32328a3fec9db144e211c50c453fa372456a221c409018243b4217915702424fd41c183810ade1574014856b0aca006c3d685cb21b2449c877824b050a184c056870326961afc09d82bb088623442a393ba88871abc45b884f060a2192204c94f0597110c09082cb2476224c4c342cb8a7e110c2048987042604841cf86c905960e746928451116a1c0c96387fd1062367c56048b5888614fc1658409130e084c2d987fd8c6a00a42b5828523961f2229fc53f02be1ff244bc7ad0b961be229fc2cb02be048444b89870626276c29f85cb0f5a1c7a44bc409088520c689582ad1376272c38087a322560ab431e910519ee470427789c31a2e258229fc15f073e0e8c3438b1f097e127c910853f13b227744e9834b2481201e1cf83a1085e10ec228925f14091f262b7855d0ad615949dd89a712e611443d2861b0a8e444475c471f9f7e12fa381c7a72719110e165812100521c7c220831308861c0c82a4443873e0e8c3e48d8f1b0e110469c812113aa27fc364918114323acc22185b3258d1f2669c839d073e1f244e883b11bc11f2609080290e07094c38181fb22e51c7e3e4871f0242172c72d839d1b911c7e090871f0d920e741cf8ac104da201c68786f90f5e261a403c1210de60b7c6878f18900b1dfc3aa47c980d624e238fc939059625ec011856504be00b42b782cf00d60e746e0839d05e6373a1aacfd911610bfe313845f0f9d0b2e1aa831312f60484364871f06aa0db41d183a110020e7c46d82c1135e04ec0f981fb1d0a094c1658ed50f9210b444b82fe8f93048446d81f3058200a42b587c885ff2804502899712c90b2e1aa871f02420b0474282530d9226bc1cf83a32442084c1d08801063a3b5416589c3143e25dc17f42cb82421b244d78ed505823a14129824b11b607cc09d83a3074220041cf92211426084c1b6831d116a285c4e2892f145a187c37f889712d235ac0bc834f0f8a201440382cb123622fc41886b90d7a40749cb8914912f00a42b58896916b048436489af1daa236c09d836d132e04841608e8504a6236c0f980290ad60a0c19e835d12bd225e1ae828306791c7e38f835511270c4c4bd486582421abc363919d13a91c7e0af83550626084c38f81210582094c742471f8e3e1ff61cf83a3244212fa3e4c77f22891c7e1cf83a1137202d405d893b13a2497c6099031085e276c30b80ef139e3b544ec82ad223217e44ee47038d920c42219c7972201102691d812086b70d6c8754355930e0d646ce81218242263217fc3a107463aaa165c3731e29076635b88b482430484165842f1b0a4372090c99505fe10cc4ca81d91f8615bc2ae839d07420e8c09086ad06aa148c40089e70d1e3e1a090c1d9059610cc09088970f523f0c2b7855d0ad615949dd897f145e1c344678753112217bc2044355873a0e847c0412188660e741d08f810d0e1c64219899503b23f0c1ce83a107461d347bf8f5d0e0638ac6928a2f11a222bc24e80ff033200e41aa88650fda4bd4090470388663f0c2b7855d0ad61594048840b1126234c51793ba85ff13bc4a98d7505fd10ce21981d907460e846cb4433859610cc1cf8c890e06148c2ae80290ad60e7400d83a10c2602a448f4703859634a40fa8d39005215ac49f828322ed10ce2198990887f1adc18a86e288670f644cd42cb8596269a17fc7030a221ff44b542cb932a07642ae856b05fe10cc3e482cb1aea278427c871e859713bc21982ff132a07647e1839d07460b2c696843f0a4a0d9c485898713c614fc18a87c2887f04547e1879b03b20e8c6408a1513c6258c0b981e903ea112c7e78091012a03b449e42cb89de07641cf83a30e7e1d3421f8a1513c607a42258393130e2384165443f928a13bc4ca81d9073e0e8c4f0852508d60d9c4ef898713c6488422582ca88670bfc21988f7087e0e8c1d088011f860e742928367130e0c5476b48f7887e0e8c1d088010a4510fe4ca855d0ad610fc38fc60f11ed10fe1d183a11002254a219c2ff0aba15ac219843f0c1e1c7a485c49f0266130238fc3a3074220044ca8fc30e3e242c4a2849108d623dc51189d70a4a1c3490d443f87460e8440089950ade1574356843f0e1a251423589d72436259c292851311ed25161ce83a31de110ce1d183a1100210fc83a843291ef0e741d089bc886723dc21982ff132a0e741d089d709f225144decf071fce3bf24a2c2ff1f8614941b3898713b2086c9e1490b873a3be247bc2ff132a3f0c2b7855d073e0e8c356890b14361c7e34785f91e150bfe17f83a30d5e0e7c547453f873e0e8c4ef922113990bfe0ec83a10746365c7e1879b0f920764692844b132a254c29f88d10e3e261c15682b1109e25142ae856b12fe183c004893912e623dc60a85250496094c35f897b05760bfa38fc55d0ad60e741d083670e3e149465b49558efa1d524a9c50509f2287a4a2c6410c7a3f0c3cd856f0aba15ac2b289450d0e1b7c48888d50a7e4eea4a2c6410c7a17bc3e48fc30f3607642b7855d0ad6159444b87590a4a0d9c4c3893f0e1a4eec29f921b11a249f44bd493f83b225fa44bc35f12fd1f267e189950ade15741d083a30d5a242c3e488011a26148c44b89b691ef0e747ce48978d1e3ee23e4c56f0aba1ab47e1899503b2) (q (ReplayFast.packedGroup 6 0x27cc32b87d90ac214ec29e83bd1b2927ce3bc83ed13de27cc6b183fb1a8927de4fb840107f635ca4fbcd7b07ea362a4f9c5590ada15a487d876c93df27bc64683fd1af527be20383fb18f10fb62ac85390a7a419c1f690171ac6101c63a481d8a7220745828afb09f22c2a40ec539193a211c5f644a78d8247744f584a70ce220747d648078a1624b2133c213100e47ec125826693db1e5c66249eb8d824d92376c55d13560c3c3b986ec8e570b7c39546a18d521a842b9459584261e7c2ca42778cda15f439185d50d3623f4411884104ed27a62038ef693cf0f0c5e949e38f2a17e45e049e188ce10aa133c5b304cd277e46a817e805308cc11a802883ef07dc0f793ea80bf017c53849dd83221c5c925848b0681276e0c081ca93b302342f5828281cf06141b080e693af087485681c893ab032c01749d386d2061c2908d0693a3028c69b441f843a07cc0e480a10146251213ac5df0b1a168c7ee8013002a0f041e183f1083e26dc4dc90150f1e17343d382748dc3035401b86e121fd0ade15b8c6e939f1c2c3a949cd8c3e4aaa0ebc79f0ffa0c5435b81d693974d6c32f49c98ae624742e649c78a1633d22d5c21100d6443c47945a78b4a08d42c286f1201650142f48572839f169c2d5401b8036073a4e2c01b18b5270e00d8c3e9383006c67d49bf803647924ddc01b1405222600d88889373006c62249b7803650da3b6c01b0ed900ae00d802a8ff7006c3fd49a780364f6209fc01b027d060600d81809337006c9e5499980364f3a4cbc01b225d265600d92529323006c9ff41838036060a4c6c01b2835261e00d940e8d57006c355497f80362b124bdc01b158525ce00d902292d7006c8e24875803621d226cc01b09b1239e00d88e692d3006c61a4967803649224b2c01b2305258e00d903e92c3006c84747cb80361f2a4afc01b21d1255e00d90c092a7006c808495180363fea413c01b104d253e00d9070929b006c832494b8036416a4a4c01b1fa9251600d8fd28c2b006c30a402f803600ba2b9c01b0ae508b6302822d274e50224a1c239046a42fa4a0c1f71d251ee63cc87b88463083c118438b842e0e2a2b5c7990ad524fe3cc8c8a927b186c75c493b8f364c220edc21b03b524e62c28af48777032c1dd49318c4e2f72497c03b1201229e3d890348bb3086c2ec415382a6229a48ac7a517c9242e3148c1e801b003468048f7801a3522470c00d1a3d22fe0068c7a916b00346c648ab8036260c872489386e242021e8c61f07a1219610790ca84631e5c8e0413d846204f2326c2090c9909ce3c98272845f08bc68448478a264e1a418c20914c516a62d490f090530c5c6664807862639ea3fec79f26991f26061882087170aac1c5447da56a0c5c23e88d08de708e411a8e848ddb07ac1c946e38f2e151a305c225210517ce11a8237207115be1b48d068ad70d2c8bf455f8abe15b4307456588a64f522aec77d0eea0d642f983408a7f0ec48d2435586aa490a04fc79d013d132600d90c888fb1adc0a087f3109e24340b493450dc6045491a4443895244f204ec341067a17a404e444181864a2a21ac6ed0de61e3a1ecc6510cb250121d1ceff1e06395c4548e82874313f428a850918610e7e107820d0416299a1c0c4ed09ce1c2c296432d8f464cda090c5830c15008e6eb83cb1ec5006e69281210702006c91d89868037006c4b98023055a0e8200dc381073e008c3d08635003604842b7855d0ad6159469c8441018226441d093630012234460a88b704a625ec8ad8999097626544a6814121ea0cb21c0c39f004624e41c08df7086a11021d0c023003644ca1cfc02308a211544038948873b1e8482543818046006c1ce839f12e624e405a82af14f205fc10c88d31fae0394016c3cb1e6900a62e5826480470e0400d856f005a00a42b5839d073e0e841d18f351e6e3cec01182891a720f642648801059e0a147868ebb020219c44c88917076220a4455847c87b3008c69c839d00360e8479b899113360f644c64023805215ac14183810046159412f801b073a3aec7568ed7051625ca209c61f082510d600d84098f4a4f4a1c1c7a512ed0e064d381210d92460444b85cb0f5a006c2ae80290ad60a0c13682d905be1a9c18781f3067a25fc5d8861310f90bfe16c826c85971b0421a401b80360e0417f82cb0ade15742b5856507420e8c4a68995277626dc28390b3068e0d2c1a7897f12be20040c285231a0d006e00d840907020b2c090844312ae289c4a584bb0706086c3d28a19138e25dc86a8a0688870bfc090839d073e110a00dc40905fe04841ce839f0036110c4fb401b819e0bfc090839d073e006c221c5cb1581006e00d8029015215742b5839d0742183c2338f848813102406786350aba00a42b5839d00360e8423380a90c1e3e144c644098c6a0e0417f82cb0ade15742b5839d0aca0e7c49c894d27760e0c10d87c90b662b021c1cd391ab50e06090898711d6102217fc2cb024215bc2ae856b0aca0bfc4c388eb12990bfe4188d3908860e0c1c082cb02421b5c17f8fc10a7e25444ab8a0709764fd43fe453f9a723f041658121126225044a4894b09764fd499c89430a7e24ea17fc8311a72110c17f81209063343c221c4090242088c1c08443106209ac1368fc921c60b5c7f54831824216cc2e587c8888734e44c884090182) (ReplayFast.packedGroup 6 0x1fc0564e798c4233fa738c08106ba09fa0aec01d02b91b2e0e783c30d96257a72dc67b213938a63d490589b1b389c5698d8d0689389e541836a9c4b00141e14d63903a27fa39dc73b1ac5370666d81ed1b81388e07580e9040937de296891e9bc3336c6ab8d2f043e37069c4856113fd28a60f68a291fd5367e30387a90c121ce46cccd490add365e35086f89b2b1b243814d938f4e27f2537c50f14dd317606e8c5c9b2338a471983cb1b61363e74d84971d4136362ee8d8b8e2215ca6c3cbbd0d9e15ca6c2c71f098d35ee5fd835d1fed28ce10a8a329aeb1c542b94d73808235ba6b5c10d2139358e3a3856e9ab74bec2b74229837e08a21f9d1f907e5352e79e84971e85352636886cd0ae535164dc802b09d5179e2f3856e8fbb1f749564d3f8d42177421a4c25984a0a8a69cc5e10ae50576012815c993f327c99f4d378e721d142b74d299ebe375c1e48f5a9a4b163c62186129a1f343c9fc4d1f93361d5a68bc1ed03f628a40b84d139306252c6514d0f98ae32fa685c1ef040203d2568c0f504022b42684c7030c211e3610e81c88ef71dec3c6865e9a0f3e847bc8dea9a03184c383857299ff1eb43508cfb932a1be267bc16d02de0812011c0231eb533d65098a0d0c2533ce1a187150a79339e3028f849997332c7114ce599461df43814cd18102027413f4ccda6b6496a665c0d901aa376a661c98303ea07b44c881c898b7316c7124cbf98f6183265bc24b009a19f41838a130ae532be1c0852499471a9c3d3875298eb163c63a4c9d84f614f64c182490a79325e3be87730df132560de81b3040932364f990370a45232e04088cb22a5322e2f4843485db280433e82ec9197020446581b700ba253a0f3c58b03cd322610e8fe4985b18243d483d90e6230b263ec37b053a16942e68c7b932a206a63cc73d140131d6621860e98c7010c0544c6189620efa62fc5832621316e36e8e2698af17743c04c538b064afc2e64c458d424d6a61fc81d04bd30d603f80a8985b20742b94c1f8302081260cc107005d128e39087271dd1128646888cd116e22f425084a30eca07742684c13952a2a4c54e8591154130365248a45062a29625fec0ef10352f964dc84e497831dd43c2866295731c9c3928fb68a972ae42a58be49573036401d8ab917812f9606c807518a62f0601d8c2c83ab174c0ea4bbf86962b6a5d8c4e312812dae19d828488272e3c5bf8b29173a104c59f4b09937213aa57cd35117352bd60c68acb831200ba562ce0b1dde0fe47764ac38492184a3deceef0f7a3bda559c61b055e23ca53dc451230d29d60f6916494e31eb42e590ee94c74ad48219040945b168c31f418382a208740c18170945304b409a88aa944f10ec29f928c80d30f94389806908591bb616083590dd9288e13c818d23160a92510c05d00b2081250fc1ab0409286e7398e71092239e250cc0890409285e380834d03c9209e2c1882727b92856356823f0ce619d4329865b0add08fe9f286ac80bf15fc11f4005800a017a2d3c0050b4d073e00281ce939300144e44275800a09d21ecc00507b110d600284349427001463044df800a137a508c005197d283e0028ce6941b001466849f1800a27c2504c0051fe1281e0028a7a91830014460439b800a0e6a502c0052815280e00293e8830700140c1407f800a01fa33dc0050cf52806002940493ff001475e49fd800a50624fdc005183127de0028c6293e7001466149ef800a4c1233ec0050cf9258e00291fe929f00144b1410d800a043248ec0052331232e002900e907f001448e481d800a429240dc005129d1f66002900a8f1f001480a478b800a40ea3c0c0051fe91de60028fee8adf00143c74205800a08122b6c79327310e1e1068349070e435a29dc00500be0f0229cc6411a7511c619782c108e1080e4ec913483ff05e464a4005800a080c29d853903fe12fc09985248a7b20fc2b944f581aa290a239c025050907e62c08a748063141c2788b96800b00145b6803103f213d423941f98062001427781f90a7215bc1e24473800a11ca27ac4ef0f021de41b48ab30ea90fb61f68c0317f2140c57d43ed87d62bfc27a8af887d713dc2878bfc878b2dac27a8b728063001429c80af1039001e2b4855b0c1d00161e280050a7a00c41fa800707d60f1401880050a7a11741fe83f5238631f21f5c3c500620fec4f789f718be358a1e2c5390a7a4c9c1f683ea80633514002853d08ba27dc6b991c3080631e2002c78b0ef20f1432f83c50f161de433280310a7a14e400283eb13fa35121e2c0310a7a14e400283eb078a43ec6a243c593de31e432b84031ae500c629e8539000a0fac1fa83fd07f600c41e2865713de43ec6b143c58f161de42b6403187fa0fd400284ef0f161de432f87d90a7a27cc63a8d4b08be315c1e28ccb0062163c0fc8613161214ec29e9203077e206a1e2ccff18ae0f1467991f72826206e1e58d3e878b00dc46583cb101e206c1e249f38a7a470c4fe8c7c800b1e2c3bc800513e60fd41fe856d9a9615b463e49f393e6177c0028d73080631e46a2878b0ef215b687d866483e3004c96b400593e6195c2b0856d0ad2257c2ef89fb000a15647538d44800b13bc0f881f90a7231e400281150336072c9088ae893f727cc29e83fd13f631d44fecc0d08bd27ee2ac8ea713f5206e40d8bbe93f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x461c8c988d1068e22dc457890d1b1a1d5c372868709de2df459e915b171a05448638b85022a1272047c13f011e027c59c84e384463fac0a78379130609ce4e08135025a39ec4b39156813f04fc0478b6d173a2a0c5ae802917360ecc4c185b30ffa2444489889d10e64c6c57488e71702045434785110939023e1d9802912be10bc2d98a83011e2d845b18b53272a2344486827316ad023e09f8223013e3fac3af814f06f20ecc014895f0cb6194c21784411306171c2e085b30436464c2c891ed0d5e1e2c8aa8c330ade281c1618eff11ae04d44b384e300fe023a04fc3b3027e088c014895f085e11042d98a83159233ac04f8b2d16aa4d0c56e409fa30e42e404f4ac9938204fa04fcceb013e346a4e0c9831a61257e09f8983044602f687680bd017e3bfc53a43b3827e09b4014822304d63de4020824b009a0ecc73c477b8da612f2014c5cb0f5a04fc111826b04da00a49fa82591fd60b8c75c4029827e09b4135826700521eb4111877b00de3e0420fc26b04960134136822315a6349412f89ff083e4f323bdd0f70cca2b246ae475f84a6436222dcde104d504fe09f84c6875b18243d4895f12962ef209fc13f04cf172c98e8997263a1ea43bd92511382333441f89c2827f0eb486c8a831c5604fc1298632827f0eb486c8253075a116c2d98e2b21b2189c8938a8304c20954262813f04cd116e1d690d904a638ac1d691271886116c30284c521b209543139127150609b4942813f1a4a091c614858720c904fe060875f06f6087c6538c4d027d310e1d68c430cc138ae2e583ad0f5a189c32f8c4398862edc3094dc3a81a168c15a83bc98272a945cd831916b91646807859126ce420240fc28b103d1c760508d2e875b0eb42634591964e2e6c5be89771719100e4ec8586875b172c80582351f02402c81c845b281a08d456987ad0ca210bc125804d150638ac12f8013003a0eb48fa826d00de2b0c2ee8a130d5e1b1c2098c130b222d745aa8b1708062d622c8d219009a1e645608dc3004610d41bf8f430e3a16441b68531230e2344466884f11ba0c0c1478b12a073402c11a866108de006a805c5cb04d537863d4824b009a08d46f04d879b0e15ba564c24b009a2b245104ceb99d62d8239cd05717211b964c185b30cae266c81c86e488632cf45938b7d16e210c45c6447d86f21ea439c866284cf2a1c805826720b6111423e8b2d23d22d8223ed00f2326461c675834711b211f44398ad926362cfa840cba306962d3a80bd017153140fe0f481f31cf6355a118c34d0461402e54c8aa5201640fa68dcd1b167d099e5ae8b9b1672405413350798a1a150283ac7a90ead405680a8b5ca0e70284051802ea0e320445c05067a0162a62832cb6d20b72d4c5b9935115bd416679687231e85415626b8522a09305647595043869e464a81fd02315361114891503b86924b9220fc133083e4d2a81cc6871b1940c64cc86f51b19409e2048b9aa0472aac2858a9aa02f2aac1a58a96a02b4df45ce5011825e04dc017500f8f3e1e645d1500b95560d3c54247f1828605ac29f87f0a00b04d4096802e9ff72db49c88b529fef1cc43094ff5a04e09027f8c4db0a45265e4cb86c50e053116310862318892076026881c8b232c8c59c8b890b222de27f7c1cf1c4920469c788109b5b3e2c6d68e3093e306044f84fe7858202727ecc58b0d590ce619c810f059d28d651a8dfe9c571b245098d96880708543cb897680371eb4613801b0b161be21fac40307ea38aa7eac77902712c0e1b58afb8582455227ec0af17f22fb427e8afa815f2c0c057443188621642505c31914151b3e50086ac8b631b3c2d84fd3a13a13b27e7c08f030206341b54fc99306270c3a94fc38082353a586c4f116193ee679c8dd3079a3cfa7dbc5570ac61ab27d6c5e9050138762f4856e9c33386470e4f87a16a38a27bfcf7f1c3d3e063d689c124a2197c37c86210d4131860028c6104093dfe1ff8f5c89c70de49bb84bd0da60ad42b7940d03e612e4271848c9cf34d2c73d4e2985a20c3a713c5a10da9378612d87389b1b1ea43a94d318266239a61fd40d179d1ce6303860912963662037c2330f5a172c135824b009a34c42c7865104ba15bc4fe8995188601ba12ec7390bba184a037c5cb04d6092c02687ad187e004c00e805d04ba47d44cb806f20e6355a698c2330f5a172c92d89c1199a164c73c4ca79a6237824fdc04120e608cc330877b27b6388c0a68945014238a4713406f95a6449c135825f00de27ec6c64c3f8496013412f8ca7187d3de61119157017e02f47b8c233048e21d2768cbed125a2f52703ce0700a23b422aac07f0aa93d6e2e0864f0cae160c4c185730bbe20845354f499a924552699cd3306d534161698d049e8f03349e0846723f10cd61bd82a705460cd45044f0da15a3fac7864f3b8f3a42ec91f447185d611c41b541fd8bda15ca0f7c1ef03fa05c26bacf0d04c518362c1860c8e230d143888d749e33117478ac08308593c4e0b68e7a9e1b16944ff4eff826a21d277ec1c1133d3b56160836a853b0a741314d8b8e221c544dd478b86ee15bc3c58d8a9d571df47554ebd9e721b747c846cb8f521b2c2b74e279d0a389a306ca130c193ae62d686f90d92097a759c0a1027d3aae2f68d489d431c5c8024e938f52197a742c2d1068a06340c489729cf7) (ReplayFast.packedGroup 6 0x435e525845316d9435603f9152a1a73a844ec8800a19f12bc0e74c37986e14ec1e0801d0325432e6838d91080e34427f0c3bd077e15847f04a2581be0f0c00e80cb144a208268fc9831a3d2eee5dd831317b52ece18b8319176543264cd902c89bf12ac26f50c186d635a469450bb8f5a00a49b7865ea173105422f50a59dd209aa847c4190409420e1dc84be960b208458280cb07851ba655586e916c54206542831315b1218e4318a309eb32d4c1898b2e9ea72d8c2048b9c812f025c7ac87251ea540fe81f8aa49e231e5c7888432a0b7190c291503f96ba0c4c59c486390c62922774c5cb098d3b9e7748ee70e423b8a0acc159207d415e25491ac9e2b03547184eab80fa3c52634c2b51b860f0c20e8415003a30cc6348eaaa09b1114525449d9dae18d424e503f81964d026a5cd4b1cbd374e06a8dd2a07328c452c8a55001e291270ed2891c3a27e280cc50b00dd402e524840914a900b679f802d1ba53f0e30985df0a5a0fd27ccca4914b20c645184f798cfa28041744cb196aa2c5c6588b5a9ec32b7404a8a489e8b387c7b284071ec13cde174810b12e53cd602092a5034e34ca76dcedb1e813b764c18249129607f43518d8c8e0b4f243828041244d3b6e79e83fb1e6d029e03f80a69db33d0479e84071c2d3b565008a1c9d5b0b9c95e82ee9cf3189c4af405b80b6037a382cf4127523ce2008c0110e0938ae1ff8f44923b42c448e90949bab070c0554dc188a60c542044dad8052117a6ccc5731c4e178a6aec5a31c490ece1d982809a63464448846c38d8642c2692c3e50a5130166028dd51db1346e4fb857299d735241884ccd878600746664cdb805202aa666c029256e0f0a0a9c153005d329e1ac8aba839f15bc0e786d498eb0d6490392788d3b042c16746978ef24cc22a6c69d0a9a1a5a636c213276d2cc615d901a961b186c9a74393844e1ebc1c94b0589b21092565c33f068209e456543a18742141c5864a3f8f2e368a494c929147e3e742028e3087eb0fd45988dac908f211c5824c4395d205dc5a54ab3970e2d5c1a78ae28a9707cc2a541bb837e06d410241b1805613b2087c1bb03620812085c10b021d286e01486108ebf00a4559861084e709cc50d84970ebd2fbe26c842c97bf37ec73b83ff1cd92ea6636856917bd0fc62f183f093d3382c4f48ef295072a0c7764b8d8f4e1be22f3c5a51829178e2f185e6966338b41fe8f7c961f260c40d4aff86f21b2450946058c0a2762564ce0d1df60ff47804abf8f4e1d5255ec3791b312ade321930a95072a0c77b4ab381de2832541c3ff1c1529b688590950eb518ee76e8ed90c763b6a302d1f90c09288e1778ed505d523fe5b88a9b16a6298c5b647d7a4d202643eb88fe93f72fb4536845717dd235e5d48bef17aa2ed446b8ab6938b258415344118ad210422a5c1eb03910fe61fc854a9197336c46549bf805231d22cac3190b2925be30f896e83531e4c0d449a79306271246bc21311ad1fee4c187fa87eb10bc1fa497b853637024b3c45515650fae28683ea887f1e7c21f495fa4c226fa2f9c5f3134d219e21d886692a31b4c4bd491393062542488c20f209901a631480688d03031451143398d020ce247dc4d50ab20fc4012855b0919239e3048607130615ca40ec24b103906a618b81a891af186c47d4123806e048a45dc029203122761b88abe90930d3458746ab93061aaa20fc08f083e2c1240fcb7116da292c5b48abd16c916462c88f3c83fb260c0fe435588a60d523bdc6530cb6250215ed2ef10920af21fac3f51b591d7e2498f988eaf382c77784051ded164679c84011e81138e942826c893b3aec79a881f1d59043e087820488834c1c8d0901e88731eb437c441f8a26145c6114413849a0bb21d9c5690bd2389c2b741fd92ae07f2139cf9f21a6286a047d20b011d04fe30a84a900c5023e29785070a122bfa037c7971e221512014c13f011e00a45418b5d16720c545cd826700dd023e047813f89c604fa047c13f04461104541895f085e2704047827316a62cb45aa8add0a1a28bc46888b722b612745ac4273811e04fc01489c112be088c2178441230e0c5446888cf16622cbc56c88b720ba143420990c704e604541bb90d71655023e541895f011e099c09f8223085e11045b08b3d16fa461c46888b722b612745c6408f92be10bc541808f0b660ecc3ce841f16c62d4c59693950d6e2344486911b0dbd107e1d9802912be04fc4e08223085e110410d9187062a23444678b3f16622cbc56c88b720ba142c20990c704e604541bb8f571655104e09d8151267a2cd21d9ca8312be01bc047813f044610bc2208b61167a2df48c388d1116e456c5c6815104e6027e8848374811f04fc0148a831382088c220898304d609b4125940d250a091c026903f04e605444a290b50102449c20989ff15a64f6c4fd8fc31582008c683837f0e462b7450b8b4080df257c09f89830f5a172c135826d00de107c92d8ccd21de4d5417190c6805304fc1118a8300520ecc2d989830882257c329865b011e266c21c809f17362d745bc8b390ffa244445d915b171212760a890c721fa0dd4139d0c71306088c139443986f21dec2b7409f876604fc11180290882260c2d98a83013e2d845968b550d6e10e46988adc813f00a41d9895f085e04fc1118983011e266c32d86570882)) (q (ReplayFast.packedGroup 6 0x37ec7178e36806300c413543b594aa025457443b3869e449213ecbd917720c5461041cf8f3a41843ce86de82a705445024063a52a1c5c1f04031a14a1034031803105ba098a018c5c100c609f432b865b0062260c2e3826305c6100a018c27d0cae018c85283b519b60ecc92e86530cb600a44c1816d097a0ad460690e904e2171c0a98375140a14b42b981cf00620f9422f403187423c54018415384fa429492e83b30cae12f415a8cdb02a50ed603190a5076609f492e826305ae42fc01489830cb6195c2e385a305c6100c66d852d2172073e48f876882a714b44f4876880c74294014827d085e196c32b925d076629d47fe8cdb04c6018c16890bf05be16248568653130630342e081cf08be1da40a9894b205a13bc13882190a822344467888111220ed421683d708163d8404a87ea876b10bc2d983af079d09c65ae8b9b062a2ce20e7c029181a0d1c32b842f1ff6381c7548e0b05e6025456c415393060dac3c5871113b210b425784bc80c700a4852827d0cb6195c92e83b314ea3ff466d82630b1207bc3298f79130617042b98247076a117c13880631296347c0e7842d07ca1492031c1ef1ef215cc53a8df7082a0fa41f289450a52207c0318152903f07bc7bc85730bc636642558a1504e643a224ecdd701aa387a1dac029214a09f432b925d076629d47fe8cdb0cb6098c2c481ef0ca63de44c185c10ae642b422f83b5085a3b7c4ec83e519e64e7429289e8876b10540e78a830efa451c3b441cf8ade12bc0e790bf058231a21d9c2630b12429413e83b305c6011409682dd0b8239e466d80291306196c32b840324ba3b5c29683b48807252c3a940318a4e00c46f343b384c6429413e925d0cae10bc2d983b3217e451c16082d105b21abc3be8d8d1e823cb482c90af218a47b45b143b59db209c21d9c263076a0b4413e90a524ba42b453a86570b823b5c0148ffd19b607bc2c486530cb6260c22f840312960d7c2b783b304e2161c20a8e171ba612721d9c9d9076614ee257842c88070dac83284030e210ed61318589214a17044c181ef04fa194c32d8f790ae6497466d85c10cae196c014898308be0ed44a58753107e347c04384ab0a4a12bc03443b5a0ca3b646928586852300141028085005d09f61da85c104c61624852925d0052091c13e813305c60b5c09682dd217e39e429d8291181a332c1bf8add0ed2112483b4291805230147968a4914720d3c1a48a5b0522291a29dc12d0266260c5e7816f103e0dd429d84bd03ea19543278983095e284c3c7878b0ae61c3c0c98c370116208229dc16f19ee14ec00280c71dfd207e76f925d00524f446c687570a5a35a419f83410c8606340fa84fd237629ac78042918f96181c5a4427d876a170413190a524ba16cc01490ad14ea07bc148827d043a0c846448d5d179e30343b4844925ba38b213ec5b304c617041da8291214a29d47fe81ef215a162492e898304fa0b4485f881f001223846a7898306d64c4c38848e1a7a2198c3d488e11a65207e852826304fa0b442e08a751ffa07bc856858924ba260c5e7881f0c9e1954512836b1a9f0eb425e4a2593061c443c589d9095e016a40fc2d105be16244c18bc127a2207c3d489c92002198c82b8684903f4f440148d3313b230f45358eee84fb16cc13185c1076a0a448528a751ffa07bc856858924ba00a44c1881f04fa002451290bf056a451c1608bc11a923f0c2ef805b218128966068ccb06fe2b745b1834d168233cc29e85e11449332e66580d901ba36ba512ccf311c327647c2876884fb170485281ef103e16cc13183b5052229d47fe90ad0b1249744c18bcf0c7e05c41038edf04fa0ad48a38dc30f0a2f046a48a2507ca208240fc7a90f96193c7bc88e68f971ea4355866284fb16cc0148c0d04fa42bc5788be308a6151c7068e5711a206644868add0e0b1ff456c427d8b8200a44c18cf30f9614f44ec85e104fa3e1461e852d22a229ac27e8f008523429453a8ffd24ba00a44708c050e0a0874190920113ae0da41a38ed71486292452c8a45148e296c1b9879f0d6e1ff40eb870112120a4446e4705980a4294856925d00521c141a382d1217e292452c8a39248e2912382cc0500523b5c0048a4914723cb41a7834914b6291c3d48cf30a7a178433144318f52347a1dac263008217042c490a524ba00a44c18431103e0b7416892a5076910c613180410e0a1704852925d0052260c5e09147103e0b749528a7503de3ff466d934b1ce232244a2863f0106109c5358bcf08623afc757828b1a532c5c589c3151625207e852881f0266336a40fd0a504c6010438285c124ba00a44c18a751ffa336c9a589450c7e35cc0418427179e4dec6948ebf06fe3abc1458b168e0b098c02085c10b12429492e802913061c146a790ad103e0b441dacd7b09961c441da836a9a9f00a485281330155207e32a864f0b8200a44c190ad14ea07bc7bc85730156284c1908c891c4d1c1613180410b82429492e85b30052260c6a782dd254a29d40f78edd043a4d2c6448e25128a1c140418427103d3b769e880291e6a1ea433180091dad353e13185c1214a3cb466d93d1008249740148983269625143828d730106353c76e8d68a1d735248a350e996662e1418a8b569b3307bc7bc8d98a1cb14243e14a19810a286286eca0119dd4366222844914a9) (q (ReplayFast.packedGroup 6 0x168c5f34f358d1e459c8be46ad8b9617042c588e70d593c66130803091970a6c4654dad81921d6a22ecdad08b93c5637a85fa92ab4a1c4aa825e9e272d8c1588ba09e1b00245ba48539052214c9a245b18b620eb2785ca8515d22b64576806b24110a4676784b10521068610580950341312e3ba8c4a9e131e743d08b9e90ff2d7443f8b989dc71dac9154e39810246ea222ce39088a111c5cc4e3996da11445b74c93879638e2012c025058e324a73dcae927222b72101c2031d41395e8138b609aeb2ca45b182ad174120f641e8b5e9ad70ab45ae4aaf8bf22aba459c8b315b90566057802902b21172264c02909911c962568d6a89471c942518f0a9a173c1c3918f0897fb4a7c5b14a618052002460a89c0940702bc0148f5493832d4c9318b6e8d0702bc26344c980122d5c5c18c15055a2c72057c9c1015d088e35f905a83df1ddc3bf875281eb298480d40af8446395c05780f51a162d1434140bd9aea09b2057ce5722ea03a405e84bb044600a477180411cf61bbc2e185c904c22f5c057816d24061174056926d010640cc21640af8082260c11181ef218e42b42648bfd029a0204041852d1406351400480af1de53b8e05e8e7b0b861bdc3778e570976088c131824b009a3bfc89e822300523af422e8631169240dc5364e7b9306395c05e84bb044609b41358041049601347718feb1cf53b8e0208f129cf7092c02682230052431c85684c90102020c22e8a0322164d52341ca75007e39ea05ec223130602f477180291e1a16242e685a31cae03a41308fdb0d0605b409692331e3225ca786c2630496013472b82230d063bfe01f8f12916722cc5754ee38446395c136804104d6092c02684bd02a239ea5f8c02d00462b0429492df1a0d215642a8b8297ab1cfc3998940976b2ed45f8831517a93b769af82ee9d9f08d4030802e9d7b092c0268feb215a27fa408d071011f023c4088b6c997b32f49098b909d6f260c4a58abe9d532e642dd8b9a9d231e2425c4b4981922d2253fca7f1581280e0148a031aba244c1354e7987fe3e0a738cf7f1ec9395e1118ab580522ad407844e5a4964254142871309c921be2dd886e956b41bc0764a3396d22dc45b7886716c917662ec8a3294cf176455a821114cd297e35b8a5e84ef3b8c7848f071d9e09dc75b4ab58bb228cc55a498b96b62d8c89d8adc913b227451c498996e62b7c525898913162d0c6988b6c96432d6c1558b209bc737ac6f183ff1b6130d605581bd18692f760048bdd1f9538be12991e09c1f383c52c4e1580123f2c1bd856e9c1f3a445cf4e07a0462a92519c2191465294652d8a4914aa1ee45234811902214445ce489d948a294c52a8a51113a296264ecb2915ae2c541188b2298d32d5c8c98b808d9f162c367446188c210b2611cc9d21d50fae40e825e87430fac1d04bb98496013432c86511846230206ccbb901b231a264eca151e91308e12d8a1489ff327460d8bed09fe308a64ec3c5183b13cc2858c1c985b1bcc64e4a3b8c0e30b21f5c3eb1475210e0828842983300a430749c5930627124bdc58120f516c631685b08bcb07d44bd429f8bca0a7a11cc239183134e611b8d38894f05242534d97803a3f3a513c619144d04fe009813e98fb08d463e401b80361982679c1ef1e1932de0148f5a993b1b246cb4c2d846a30b2565cc9d19e5285611c8cb68bf7161450a45ab88aa16aa27dc7a71f91132e01484ca874317ec1d084fa85930b24565454d91c61532588cb110ab642826c4cb631b122e82620c38f18820e326fdcb9b04622d3a6fbcb2914b60abc5d04def854e30940fa909e98b7316c70a42a9a22607ec1544db595ae0abc57540d981ba03646da4dd396a63ed45b741db95ba2ba457581db1471372e54c84091549370e96c80ab212e0b3a6ccc45f0add35ee00482a31f9535a652a8b9905622d72692c7430e6e433c5064c2f985e276214fc29f2711347e12982b4986322ac4b082a48f131dd43c44a699d7a3e3203cc09500f129960a7897f9a9225fa520c79b0c8928ee8668c30869329a451d8a6506922902665c821084e18b41e14cc780d641b2634cdcb01ae383a588d32b030e2c42585c02b08150a46044829082b30564262406d806e01b2489d287077f442c58540c9a782032406683be859b244c1668c2096172c2ca06855725b530c660185011861280e074920c8e7b1cc439e8a02986f04dc30a81b897d71d9c5f54c2191560a825ecc24b193d27c609b89f097733c0472080d51bdd2dae7788ef909223bca5a4d10b26161d6a27ccf151bcd1186065825e815f02bc27c846096234284995856316112c2e885940d12264f841504a9183ea07b40e44a2591560a9246fc61b11bd275606389d492ab016421548058eee20120fcccc70b02090493581f8908f042c460467f8eea25522d8c3b90b6114be548908e837306e40d7820489fb168450644e18cf64282230c0af108e13f219fc77509c10cf698f83e1067e0cf433f846089f313f427c85131615139e0c384e689f72c4427d8b0a883f107c29744e18efa1e146c3411182221382070c09501c1238698f852a8f131df43c287891b0d207e1608afb0efa0cfa3f5cdeb080e36c2388cfa321a239d2018c03104d514a66f68f7b07963e8a239c08916d5117e2f4833708e62302018c5cb0061102e4dc84ec87d3) (ReplayFast.packedGroup 6 0x2b9c27889251561039656e805f150a02bc51c8aef0ad62bec56d408f93c62b7a02fc0e515d2111c577821500be48ec25a8aed068e0d6456d87011b8a2b8a02fc05f064e2ba42238aef0f2e023c5758451255a2364439815f065a2b7431188b321022bb40adc6c92399017e19380e515d2111c5778797011e2bac22892ad11b221cc468884f042a0cb44ad805f15ba188c459927f15da305489683470696092c12b825315b62b6413d814105fa1a8482582bb0d21017e0728ae9088e2bbc3cb808f15d6114495688d311ea233442c88d1121a1fcc10a895d12b248ec810920715da12d43ba8ad70b76003c49d8f51068e0d6430d8f350dce191456c8ae50d121a3456d87650d6617c40ad901b101638a415d82d30fde2064194805f03ba05ec72693b5024d0c9e574844715de1e5c0478aeb08a24ab446c887306562b741938c6c865703940478aeb15d2085491d920715da3f7c56b432795d2111c5778797011e2bac22892ad11b221cc0af895b15ba39ec3119081068e0d2c57686c915b62bdc4d5871504b61dcc17acd8b1859039657482151472023c5758451088e2bbc3cb92ad11a63f5c03588b9119a216446888810a62057c19680e505622b742d5890f1f9e1ebc1ca8ad9068e07b41b892a3054a09bc1ac8adb0e020c9c17a88dd0c3218e457083d3075e1e6a072cae9042a28e40478aeb08a2111c5778797255a234c7eb806b1172233442c815f089e368c0728ae103be38bc8858f0b210209bc56e87af27460e3c56d83470655113e3cb89ed03c645a2047c44f15da127c57286c70f5a3f6c574844715de1e5c10a832d255a233c47788970d0e2b8c047925b0bde3c44a00870115ce40dc56d449f893e1a623cdce2f14da42049d18adc889f3f6c0148a3915d2111c577844f15ca1e6c18c892b15b91e6e3cb82150a8e23443f987e0889f113c3698ad9062e00a451c8ae9088e3dec577444f95d21b5c0148a3902be113c56e8fb500d63c2c1aa815b22262b5a227c92b15d1111e574815f065a256c3cd8a391fb64ec456e918711b221cc2238aeb03b6113c8408aed0dcb20a46c94447888e099c57644478f363f6c5748ae327622b748c388d910e6234448687a514720cb44ad83192082487c42d838b068e2b9456b837b0dca181c30483ad067e095c22346e58f5221f4372903492572a3456f48b995ae36d485345ab82be2bb478585ab121e2b5a3cdcae91f6a4814574802915d61e8495688d910e62344427815f065a256c56e862315da1e9c3cd9133210227f4414c7070e1226ec6ca479b80520cb44ad88b306f6030460a825304ae2b643cd8141282e206c2e487028c472b745758ae90b76188c82047e1828647c23cdc15f210248ec56e45ab816a186c15785aa8e0b22e4764462395d61e6c1968add11660ac451c8c150496094c4958ad8888f27cca03432d8c2e00243118aed088e0cb457580290c4a189c51c8ae115ae1c14542806b0422413c3f087df0fe622dc831882926921f1c56c8ae504960ad2382cae9065a2bac3138ad70c4a2b840148a39088e188c57680090c2e1e143ce923f1b462344466890d20c622543e3916124ba092c1e58add228e1c12196c4470c462bb4004861711e623e446a832d147205fc574432d8c462bb42dd84470012185c0578a8526462b7410983190659188e3118447931a2b843128aeb088e2b7a4c6c43d08763dfa311cae912b62efc277898d15d6188c4e1c08f15c5188e31186210efe1ddc4e193f30c12193c67d498d947e2a140578a39043200243bb86170f0a256c4e384990b661be425d898d15ca303c57049c7947e2a1430b80af1472086400489c6977f28fc54280af147200243bb86170f0a256c5df8aeb266a16cc37c84bb15ca303c570862d0c521a825dfca3f150a2efc3d288eb15b92efe51f8a85015e28e43128ae10c4e2b5c10c8977156312ec5724a3f95d200245df8a39156201ac57586251ffa2b8451f8aee977f00a45758fb5177d271e57789c715bd2efe10a815f0f4200243bf86170f0a4ce49c988d30bde23d432585b31ff62bb491d8add1cf610241a3908119ca26ac5df8aee9ff700243bb8a6320422b72558c7a10012185c22b817f119a234c44a8fd711ea192c7fd8ad70c622b846d183cb15613fee22b82151ff53ff6574800912b61894310862315c23ff457689c30f0a225a7fec02914721e740358da29fb72ba47dacfb515bd2a369d88aef151a2bac0148fdb15752a369d88aef0a163ed495a88cf11de1e744f185f9151a12d27edc79d0a1628e410c8fb50a8a233c4778a8d1fb617bc3ce82191f6a1514468890d0f6249745428ffd15ae43bc2d98d23121e2b627fec2191f6a15144698fd71ff702d48bd4fdb8bde1e7451c82191f6a151446888810f6221f492e85b3150a01ac1ea4a8d868e49647e449e38a161e5c7da8a390432151446788ef151a28e428587971f6a08642a288d311ea278c56b8fcf921e493456c8a85071e1ebc0078aec951b0d1c5468fc986b22b6a7e1c61b15ad3ed6225844d1eff2bac0148a389ef705044f64f798f3a1e5c5d14c57842a40bc0b4439d88a20e721abc76f055a0d5a090d27318ae048265fc009197d3d860148b5f0edf02bc014876f1675215642a8a03023a22ca7adc31916c53d567c78f7d07f63e2a11fc585047d3d26014936e97cf)))) (q (q (ReplayFast.packedGroup 6 0x1041774345843a3ef2002c18506ee122c35f80050c72122484e87171d4244fc2b18e250c090016245837720aa148c26a834508520a7c71280050ac24e24665429f884a0a7c213435b86b606141bb821d14ea31841ae81c90f3745d45e9435ba212061410e837709763574057898306b647e45358eef0012362c504435b8dee0d6c8848185043a0ddc25d8d5d19e602bc0188fcb179d183637b86ef0c1917467cb8fa5092a39da1b8c37106da2cb2278ce191e9e38ac70d415d82ba2862250c46b09e21284870437b930640c219fc69919c9079e3a481e708de2b4c2ed8d3f2571076e1bd86070c12260c32881db067e032432c910b23c22d246d68a6d04ae06441af891c8a734a1478c44598bba34021fcc5c104d9029e057816f02da029a1bcd23b096a4814615835906f10ae61bf8a9884eb1614961423d8086313a036c79b04c637440368f290fde3c7c791881f0f363a1c76986e122ea384a036c80b1c261e6c743803b00da205c11e406d9e3e3b4c4058e131ba203543cd8e870fa609d4790805300da4a4472e81651e1d09d645087db1e3e3b4c4058e131ba203543cd8e87046a3454a06840f10523c9c1fc8f2304ea3cac02890ff19f2190429c881308b2174441d88e9057218041a781e490533c7c769880b1c2637443cd8e8717d23c8c370881fa2863caa405d0fb1e3d1ff60b78efe8fdf0f2c1e68f1f1e422fa479347e18d922e323d8d13d2036244a3cdd2851e3d1d4669489808e5313549854727a01a000a373c7271f3d1b8e380834d19091b6e2c286f50cba2872368c82310c11aee0f78e928d33260c3d385c30b92100a346c7751b35197639f87331402346a323c57f1fe918e64c18017003e4b644ed462396322dbc1578a4a8b5712bc7f7456b9cee39cc1fd8e6c88b71d4422d87090e0e26ea24fc9d519ed11b60818e2288b7325c3a843d3930641247e642458076338c122438b8f6243ba19bcead05ce0b1c19b895286f3017c6fd8ba2865b145c2868b9c86571d2436743278f52161439886070c9e31e468d42cd815e119a149c00924b63f2a012c58f004a1aec6124025848e163c16685e1004a189c30740258b1e0b342f0895f0312009498c8ac2839f163c4c180410526073c5fd85e101021c341af82c920d602a2164c25504ae0b242b942938082163c1498c4d0c2200a405442938c4e49ca0e7c0410b1e368496c86bb14490516569876c80e3092c8f0405f95d23f6c02f8a85015e28e410c853112ba25640478aeb028a2bbc3cb86e311a2233446988d9116e3f5c43981cf15b20a4c56b80b524ba2b7415588b1071632ac2b5831515da2b8c558803306e205244f5915905961f14236805300e10a4e0478aeb00be2a14149925d15b90a4e0e7805f150a02bc51c8219028a2bbc37188cf11de234445b808f15d60dec56c8aef00be2a140578a3904320a4c57683150d6e340c571429395b22bbc3cb832d24b617bc14986c715ca2b7c28587b906562b6a149c7ad15de0cb42b788970df61a1c4e18728839f073c56e805f150a02bc51c8219028a2bbc37188d910e62334831808f15d60c9c0728ad7055602d42b58adb103e2bdc137824b05250c9e02f8a8515ba053c0578a39068e0dac73d82c10556127c18541cf80be2a14047925d15d505ee303860912fd051602f8a85011e2bac92e8add028a102473d83470f5202bc51c8219065a256c1338aed062a2b641bc937702f6116c32f417b8f5216cc2e085c71392239c20186af0d0e073a0a2c05f150a023c575925d15ba461c46c887311a2243442787a9015e28e410c832d12b60aac56b826715da05142d9865f0c0e18240bd8bc3068e076c3c48d4915ca2b648ee923d0576092c6f741db86f61ea42b789f31296095ca03417b862a4b1c56c414580be2a1492e8add0ffa2b64072ca291261023e02f8a85015e28e4072808f05620e4456e408f81ca023c576805f150a02bc51c82192672234c47a88cd0c6a256c0bd8add03b60f4c18a834715b205140a78327127a4fc43238ad70d0e17bc88992f10eea1b44201432795b62b7418a8ad906da418c3d0853100be2a140578a390b661b6c9638ad70c36421c19288dc82f7039402f8391150903960bd8ad915de017c54280af1472086499c88d910e6233483187a10c6a14c42d58ae50da60ad4072824b064e430c3b58ad71b6a1f1a2d5c17b15b2023c576805f150a02bc51c82192672234c47a8967181e2b5c7178ae0828b017c54280af147225744ac814515ee127e1298ad6864f1bb44878adb1f8649920bdc05f150a2bbc0478aed015e28e410c933911a224340bd832715c50f4e02f8a85015e28e456e82b11cf50c9e1a3805f150a02bc51c82190d1e371421f87011f922b720bdcaef11a22434571805f150a1a3c21f924d15b9023e02f8a85015e28e410c933911b221cc46688bd11a222dc0bd8ad9011e2b74158832715de15ac56d8ab106572b8c4f582cb08d21974573432780be2a140578a3904324ce446c88730f42023c56e82b122fe0d1c46688bd11a605ec56c863515c623d446888b7065a1e9c35384bb15ca456416583af15ce273c2f791d11ada2b5c57080cd13c1023e02f8a850722017c54280af011e2bba0bdc05f150a1b240bd88eb01cb017c54280af14722b7415880e482f7017c542832d1b261c343858ae315b6) (ReplayFast.packedGroup 6 0x190439744ff82ee1e541b982311ffe1904146937889fb1b244b544eb83be263a273c66500ae198a261d25b096f172c622447d842a10ca220c611088226fc22085e104da098c2c18c7c888311043084461a7ce09b2220c4410bc20a0c00e93b326224b042c7825f04d111062f0828301124d1c8c444138b1e0bba206c0c113890eb602b91848693163497443318692114c578432b8b5e09aa183c2eb19de4a52179d2a709aa15a4604848d187604320eac3ff00ea43fc0ea85d307fe0914281913885db0ffc220424d882a1172100d0fb1e3107de6d98c931c85079e31289ee83934cbc97e842d0efa12da0dacad308de184c69c85df1226442c230409f8b0644742e684fd25890136125804d223e016402e8c9480b7260c2d840578392027c0488057228614e40148dd5049a172c2e0864f00b606d20e4c09f0122015c8a185390052375412685830c9e195467a92d90956396a0dac057013e450c29c80290b82160c3278655130606d42b984590bbe4bfa0dac0911baa3a24209409f8a72027c06ccd650099027e02b809f0a7217042c1864f0caa260c06c867d020e34e44738cf508b20bcc16791fd05a6238206cc5cb0c9e195402b809f065614e42e080d911ce0b9c0e2852c81b3172c327865500ae0cac29c81f705cd027e29c864f0caa027c06c82ed01b214e435682ee81b3195432780570a72027c2e5874f1daa0bac32a85cb00ae14e42c193170e9e193c04f8ed503ee195c01489830b8215cc22c85df036a03648a18a3519ea08040df85ab084a47f48488923060e4a545bb8c0d0392079a183c0570caa193c2c18539013e33d4179c30704c5080602b874f0a5906d60f481b505d60cc4829836a83ef4b4402b41e79cde3e444548f8881b3027c02b85390c9e195406c92d105d9036604f80570a72172c2e085830c9e195c32a80291a7203642c181e70e9e3b548a1898319ea292c309846f16e6177c17582bb16e21e4c35781f7071e472c1608b0516d22c645a18b650a6a0dcc80341f796e22cbc4298a9b1e72422c3b441e79306079c17740d980ae17042c1864f0cae195401489830ae633d452585df26d22c142578d20813f450c1ba405b9306353a02bc9830b06170422c805b013e239c02b8cb70402036202bc6571022015a04fc02900b602ac2b4809e80b7172c2e085830c9e19544c184590a72131c25e9109043a054417981f7075a1b3c5de878f00b61b4c507869d05d50bce2e58ce080b7195c53a805a81b31e3c01489830b82160c2b985df0cae195465b8a6b03ea07b42d58d20813f260c2e085830ae6172c3278655013e26e425e89b708fe2504274409f930617042c185cb0c9e195425e89b70f16036404f83ac81b319542e584c72116195c2f7802900be32f406c8a50849f160c22c405b8c9e1f3c263405785e610347808d830b06193c32a802913061f3c2e0847d0986139c75882b509d619f42b98d39015614e42ef8ec71c823a8c02d828b049e015c7d344eb856a42fc26244e79b0609847c592911daa288a261c5c10c9e1f3c2c1865524ba13141c7c2b5142a406a179c40d1e963c046c185830c9e19542f780290f9e17041798633071e414c1b29039098a07ac0f68ca70986462427393731939130e61291db134e503450242f38b82193c3e7840d1e96360c2c186550052422c60684c305e613ac1308d1701b2269c88687fd21b913ae012826285e73c046068d830b061d441558b2d09ce3ac4179828b1e4a3b1c33e8d38898700a4780864f0f9e19548458c0d0b82130c8c487511d8e0a2c75884e784be447c06c44c39a2e03645fd910c881b360c26184e71e961bbc615840d0c65139e27386ef0da60c8426244e79b06130e2c189830f1e170422c43f9a21a0fe412f4277a6ce44f4186409d815604cc0d581c305ae0b741718983068a09dc2c4826125223c64261809d0242131c2e18eb6813b504404e44c3825e06dc0d58345007e264427f894f1841027678c9093013a3f2c6e484c309473b9c2518d0a89873b7c80b806b14b509de01f82770151055e0ab830a84ef04cc13b93f7098d09de13584eb068a0b8c16e82d7038606ac0db81330c0a3f2c942807f010601f466884c30ac64b04392941109ce09da261c4eb003a092417182dd05ae070c0d581330c0a3f2c942808319a2260c01f8d4504be406c58884c31d6e184413b4605803a4a1401884c70f5a3ae2275c983036e0d140d58991040a04bc0e182d705ba0b8c01f84ff129e00bc51280830f0a1dfc317862b09d61814256932a8c0b1a14124857289ff288449a882f12bd12261578aae84ef2dac27f8276886f44f45604427885a11721bbc0af01550d6e0578138868b43f41ba4097812e3ccc79787211e610c9e12d90ea853f162c193873c8243160c9628120839310dc2268b78800b04cc00280af08ce1eb40e4803119b244248a189ca8393001422e80af08ce189410e8377030a12ec0e48a75085a260c14f8ebd14e244341a285cb176d0d163d686c30f150a7e3d686c5191a3ef20e4d13d1c4a155c1d28030800b0d1410e835b084e07242918717015e12ec00288010c0a47f20e4c18506c2148484b81c928060a7a213c345097606141bb821d084e148c3d3870d1fdd109e1ad84bb030a08741bb8e250c5a02bc00289830e2e20044a3843507ce258c4a2835d2402)) (q (ReplayFast.packedGroup 6 0x2e843d2925d16c5094605b843d02860844035896f0a7e2ca43ef9181121e3c4c8274065967e26c44da8029015e48ec5d08aab16c610ec156806516523a5412992c70b921032032c1430c361e8c76480bb07a2226444f8895144e019445b883511e216dc2da919d052e0a5432486b904a10ab6004802917420ab47f68b288c6f084c5e3462380be157681d8bfc893f37340b28e58825703640958131035e127a1dfc0d914110ae606c82b884cf08249964265a78616ec2288ee282b70024311879f02b61e7c31186370b9629c4133824b004a0992133c79f0c46260c00486370b9629c41338ad30fa61abc1df8a9b0052292c1089415085e2dcc31a8b2f02822db43cb854711a2213c181830506260aec5a991970aba26223e9c0d91a7e10e231bc3bf15362cbc0a0879f0fa618dc5b7805f24762d4c3d1831316da43d45b3479f877e2a6c004862316e21e7c31b8b6f182a092c1298fa9165d1e7e5b886230fde1e7c9638b2e8f3f2dc41df8a9b0ff62d4c18c879f0052292c0a08cc516d91fee3f783bf15360024311890f0ff646123f7c3bf153600a452582110c4616cc02b806b0fde2d4c48788a70ff72cbc5b6842f001d1fbe1df8a9b0c461e7c18c859520122cbc68f8b688fd34d1421f82bb0d0e0ba23edc31917851f4e31b83bf0fa64fdc3ed862316de2a6c5b68a6116a62cbc125825501b20c4c10f86230182260c53d88d12702213c09f923d16d11f6e9fb862304a629823e9c637077e188c0048fed0c4600245b78a9b165e2db45b88bd9182918de6e98623121e0efc9d88c2b00122a6c5398b2f16da2dcc02f800f16e20e543d781ed27460a946af8b42877f188c1df826304a618dc13685cb0b6649740578a4b165e2dc43b486b722c62db23dac0d9043a307a1dfc7b50c4618dc29c826b04a6189c1df8a7104ce163c0da845c877f4a143da842f0c4618dc29c826b04a6095492e80af1306292c5a98769005a0efc0648d730306385c5b6805f01aa464c9e3834703321a048028db68f6b188c31b853904d6094c33081cf0c6e188ca0a925d015e292c3b48c048f1f50341308bd28c6f02bc6e980af0c46243c84588eb249a1e443d58c2b06b22dc45b78a7316da2cbc5b98b4300be1adc29886e3192218dc4be46238c461e3c9d88b728c471c643c78623005218d48cb8ca71311188e311878f0f6a30ac02f47b58f1e089c0578b1915362dbc104920516e640843ba838d16da0d1c1ac85310a1e24445a188cd0e0205dc27f81e30282473c597478f96a62c641558a4b005227021fbc0d90b82015c4c187a9107e0fda3c5c4151fc11e0e3e08ac08ec708743fd4747836e02aa361ce610d86442473446c39b721b0c1e68e668d871e0c735878b0d86393c3c18e6b0e8e39942e9878f1bf20ffc3b1478fa2ea39823a3cdb91cc22fa43a3478b8c7a394a3c1d1431cc11dce06c86571a1d1d1e1e58e628cd7260c3d38d950d322bfc4dd44798cd6125407f84788e7b1d3ca10472f8422445c8f8472586e6237a1bac37517662a7a1bacbbb158d036606c928506e90ee666c83b9097e44f4205c03105990ee622e841b049a12a425884af07721c94657872f098e1bd439e9353086a260c23387330a46102c2c593da8e7b1e0c58f92fe8e5f0934254845d083612bc3928caf083a3364057846719124a64018472597aa4c02382d1c303a11bce00483008da32adc84a46cf87fe407a03bc041245d013e02780770f69037606e8a568d8b00e401a8db0824f066401c80fd0cda0c7c3f481268c8700a442a43f3a12a276432183f28d874a1473044898c861492236c5871bc605945ef43c58a0a0f12201c70526910ea61d482ee87ef10c42e3865d08050d6e0e386c486a723ec7ee8015002e2ea2121c57f04850cf61db85511f7508ce2de8232857311b4998400ba4ea002c54442338d860fec1198f9b250a3a92119c6c307fe0fdc3678e9d1c660dd47c68041046639d40e1809d08da0d6a119c6c307fe38cc1fb8f8d0de63d8c11985ef057235cc7618f3f0912164c1a987190bf20b6478e8845063e3e5419e929b1dea36747c0837f17890d4e79f8d731d863bd41bf8353063e0b6478e4353a1121b441a943e18a420f82244c6c307fe38cc1fb8f8d0de63d8c7d1872305723cfc6b985ef1dea0dfc6f481650e4a2a6462084888e4b49345b186bb08cd122654c9421157628dc2448ad485730ffc71983f71f1a37a405786f31ec61c9477a8c2b1e7e059415c47259dea00240208c290e4a1a148d38a028e4b1c946f446f38082071c74480ad01d603a40408ef51bd2002415282dd1cea1bcc392c1651e7d1bce3428a030e8e414a367c6c307fe45d470183a48d871b0c71e80491cf11b163a6852c8d8745d47c146ad8d5a14b429284c725f61e9c39d89ce8d5b14b439f87331ab511b6082846d25a91a160578029241d008600e802089fb1bcc27e41d58afe07521a2c3450ff919564a18a648c731b3499d45058a0a307222fc77308bd10c602b84308c5b0d144a7447d8a0e11f22ecc5d914cd11066b781b780521102052c03f014a06dc1a28a1e8c0b3cdc17744a7894e48f22d8c13313e116be00a8d9689b3136458244df89be396a09fc21f1d650086010813e8b57260c618458d868a43522aac3450aa9117e3bf845e8807260c20141ff8a1e1e840bc86ff03fe) (q (ReplayFast.packedGroup 6 0x1fee29b8531082a2de21efc3df19aa4a146b343df9ace323c6d28c65116a14dc958880f10ee0f2c1ef8d7117d235f23f3c7fb0efa1cc438681db1f5a225c3f347fb8c12181c3128983046e187c4ca84bc8fcf425c304865700521cdc39887e725b202743f7c2e9177209aa3f3cce103a11f6618480308e3b17a41df462f863e0142297c187043a0544198852f083a0722315c187043a27d454784218786108419846059d7a00c20b5c06b0422234446987f31fae05ac0f1805489f7002427344c9a4ba131a14ec7d913062c7414e84fb001244b41be84c9015e2a7c12580291706094c5998fa9170a095c15086a08a7b04fc69744fb8c0a00a427d825704ea09b49428ed689f700a460a893904d50a862f4840e853b2c743ec89830c5603c44c187d9163a0a741be80af150e13ec01482a104a62e0c5c0853d0fce49fa150c0c1054201dc3f7462b89f60df42178c690c0b02bc3ef853d96660c4c54f429d853a087c060853d23c239f422e90848a7b095414e80c11a5e04fc0648a6d11750a760608185053a09541ae86810ff90a761ae80c105423054315862f030a14f414e44fb86fa0d1c27d8c150ff618bc3158ab30c0a061429e87ee8c0b0df455980c11cfa34ba27dc3470182092c12b825304aa13ec38e821f202218123fec21f20222744174810b005d13ee1a3837d015e00a45598b470e1a2e0c5998a9f062636840db827b09f61d645c284ef1702327c3e147fb8182305415081b703dd1fc648f815a8fdf030460a829d05411f9e43888d514f51f8e3ca914c8fb31f8c3ec923b16ad1f8e36b86828fbf03041298e95258e305415089c50b120a723eccbdb240e2eba3cfca55149e42f452c429f93060a7a3c0c57f226d17b640e83eb0ae625842f6466780120a947e5439f96c22a645af866716590bce1cf805e81b3036417946ad81b21ab234ec0d90d391de606c935283cf03640f3477181b23f520aec0d902b9048606c8120853f036414f405b81b2016a04fc0d9013d029e06c80a68edb036450c465d81b2197236dc0d90db50f4e06c83d28ec7036465f476181b23c5234bc0d90d2d0a4606c8290817b036405e475f81b230d239dc0d91b3d1b2e06c8d248d7303646cc46a981b230da270c0d909c116c606c85b0837303640dc469181b2211a26fc0d909bd14be06c852e82a703640a9467d81b2325222fc0d908bd181606c86048cf7036472d43f181b20fc2085c0d9021506ee06c81ba827f036409f410f81b2043a2f1c0d90bc519be06c8b0e8c9303643af462981b234da30fc0d91b0d183606c873a8bf7036471145d781b233da2e2c0d90d9516de06c8d628b6b036451d45ad81b232222d3c0d918f515be06c8a208a7f036467a443d81b217ea21cc0d90b4d10d606c89c887b303641ec440f81b210d2206c0d91425100e06c8a1087a3036450643a381b2281a1cdc0d911810e2606c839a80ff036403f438381b219ea1b6c0d914010cee06c89fe866303647f2432581b227da17fc0d913dd0b2606c867c821b036408642ad81b2249a14bc0d910350a5606c894c850703643ec425181b21e0211fc0d90ef108de06c856e840b0364102404b81b2012c040823f04d6279464582370506095c350423f8096020411b8fb725c627e4141826d0492091c16f853d06760b24135404b8dea4b8c50e823f005227e402580aa828f0aec174414585761a1c34840e58a1e083c648905f1791023e55485bb154d019e0fd935680ab08448bd401191d61b24871801100aa0b6444b405580ce015417786a90d4e00443d6937713061bd40a2805521c600445eb806705de1bd43d6898326ee1aa44ab8a150ed9019e06c86c900221eb431a805521c62bec9bb80af13060b6c09986f9130e4a441a2883f0bc6284c3118e711311004600886f521c60bfc008406581b2087403f876280231b2403280af17ae015457d93770cd6004425d913d00ce0c8419890152262157404740679dca3b841e58dc68023036402a8bd704c20bbc09a832113064ddc4dd85c90cd6096c3648c3300ca12ec30686f72142178c0088b0b0a4e128a032c0af00cd0156057805500ca019e9fa8fca80cb036402a800921c60b543648afb17ae260c3d684390b8a16b440d832106d5015606c90e305a61b240a78e2905aa4ddc4c1832114462e3402a883f130d01565eb90e305aa1b240a78e2905a60c8451187a70b5a12ec2458b8d26ee0364057898302be17244dd881b0c5211947e083a280232e1c3648afb16a24ddc0578a5b173a08645eb90e305e226cc25d913d00222e3c245845316fe21ec5cb80691375004659f8b8f00222aac02a8b63042e4fd45948383173901562078b8f00aa2e846078b9c802302dc21e821100d61fc40088b8680ab2dfc0148a5b171e015459f8d41173901565bf802914b62e3c4878b2912de23ac5554011967e01945d18011005202bc5d08aab08760c642018b631652474c810401197460ec452d801115564d243b08b9c8023296c5d1801116c649744878ba11bee219a008cba3136226d48078011165203945d082b110cd004610b836d016e10f435a83b10a6a187c8b082ab1132227c44d87e3116e20d443987e70ee24cf45e88297052a0e2482785d70cde01540a3846b00e60c94033801080cb2cfc364806514b6094455590c3173a2ca410c8c0f12ee) (ReplayFast.packedGroup 6 0x41f466440ad87be1c842be847511463162053c0af24ee50445c34021804e01ec093803b18e6329407480eb047e00346b083df1aa61c8405785350922260c34b8d4d035641cca08856f00422e3a03dcc551a3205940578029001a358467e807b1ab218f4553407b98aa34640b280cf07be00346b0857d004e354c24b812700163324390826119ba4b2c3e687d10f6e23a40e48ff31a7a1fec6a1402787be00346b08155004e071c69587230a6614c45c885211739009e0938155014e32941ef800d1ac215f4299802700260104664852d0e3202b4407881310ee228c47483c71a9a03646a185d300f633c467e85fd0c6a18f46ac926f08ba119c3ad918f1d9902b648383de804f05541bb81270a4a14b43858155033202b400e8027036202ac29a853101d60ab42568b88815b02b40aa4199824e05540068d350d59029e01f81c3014e0ae20aac03b18e5049e47b803b22ea22fa01dc03b00eb012447b403b809200ea028c77b09d100ee0aa8d4307be01d422e841500a200ec69e8d4d08ea229443c83e280eb014409381991aa6101c03a419982aa350c02885330a62135460d403b87be3324093805102aa350c1de803b1a9a101c6a984d5286100ee01d824308e90556028812707fe01d62988bec80a30f7c093857d001a14dc024819f033211740288d4d092a329403a825108ba14cc2988419082e2ffc6018bf90bae32043564075824e0f7c2be845d00a200340dd824d0832105c5ff85d7097e131c97d86ad097205544c18075011a1aa203ac1c51a5648842988cf1173a14cc29887a70a42425c1cd862f17950146299853100ea06ec26a88250e521064291852500a21afc6788389179606fc18f8d2a80eb14dc03a82519aa2350a0e4c5370a6a21420ccc0490332354a0cfc0490332354c09387190a6a14c422e8523033e135420b84db07ca2e2438c852d0a461174298852f05fe03da0cfc7190a5a4c04291845d07be1a3c02481270a6a14c40cf81bb17ea30040e484bb20aa12b40f3877908cd06ee1ff8d42833f117420e87190a5a4c04291804903764bfc0cf87130e1e168c31f8779040a260c233821d130e131a0ddc4430952102c25f419f88ba107438c852d07be049c391804925fe067c25881bb1a55067e64b84bc83330f7c24884970332353487e8cb28333049c20383df0e4215f429b819f04a243f46548be90331094629a8531285e34f20cfc4070e4214cc2988251194a0f74664819f0a3e230c3db83e387c631520cfc19f05ba34aa1f1c0530a6e14d41e583b71ab216741308cdc87bb101c390803b18aa43fc2cc85370a6a014c1db854f0f01094687e910919720f2c62441999aa232b2093c00d0092358203ac5330a6213545fc400d801a0f7c8a1807504a223dc6398ca5024e0f8c0cc86510836195c1ee441b8706138485484ab09ae08da0ccd14311ee0f7c128800d18e601d46528199024d0f761ee914311ee0f7c128800d18e601d4652812707c614d4298802928620ed45c08b8919021d1c5ce43dda2860ef60ad8cfc824f354c1fe83dd111e222c443881911ca21e44c181271a9a124423a41278a9a23dc0938d3d077a106c28d454d8b1e24bc664451b91ee049c69e85730bb61dcc23dcd590796315220dc5370a6a165c209c3b700a631521decc550ab615a42b188f70796356432b8c110ec633f2093d2710952049c2b185690ab615c41de841b0b4e12f20ccc467015e06621f1c6590e861842128d1430ffa350a0ccd2fb0c91049e237927080eb450c3fe8d4307be00343fe914311ee14d42988127092a125c6a68d5300ea40a43a786510cb2415411b84ab171101d61ef800d0ffa450c639812711ee117424a8d4d00ea045429b85330a6a14c44c18d2b033209441f1888f103224bc664858f00be2e445c48a91095211fc5f74251a28623dc08a85cf19fa104c307412798e601d447b85370a66049c40a888b07c6173c23d412791ee31cc12880750a6e14cc4718127111e0f8c2a985791a31049e40c81270bc211ee4978cc90b1e183c67e41279056231423d8d530a62049c8148029030b33f462a80d514a9049e678853311ca0f1c6a680391a5606140cc81271992017c68690890b1e1ce418e86110c264a5432c840d0da6508a23dc5330a620ff428d425191ee11ec1288c8688f7153423d8d7704a3195c2c192cd25821c6c2ee82508a9b125c6ac8d530b06195c04f81210dde4b0438d866e88f701d46ac86570a6e14cc23d92cd0e32173c48283e30dae153444547fd8ffa450c47b47fd8ffa450c67e47fd8bbe183c2c792cd04d91d1e3478fbf1735183e00485350a62183c3098659130650c4385861f17110eb6254878a830b33c46a187fd120100361d6800d0bbe411c9d6400d801a06141d68611238602bc67e80090e7244b44cf8ca5240a190a006c3ad030a003430887472576442c05583671f951d1e05587398a6614c439c400d875a119c00643ad875a470c67e43ad875a00a40c2853108ba442c055919726e10eb60068185005214dc298800916f2442c1d69370830b06140db808118c633f20c2c1b70a6206145cc8a5505621d1c308836716b906168fb8bfb036e202c0558659030a002429b85330a6a14c45bc8b89172203342d692fb206d202e0db808118c623da400d20510fd0f7e1ef8da92286359a3fec88500f5))))) (q (q (q (ReplayFast.packedGroup 6 0x48608f8acf017e00941b38fcb08c63f04777411f93061ea408f812109ce197c13682dd026f1f9c22e4121832a002447688050242194431282dd03824dec0dd411f80ae432202ec7a708b5009602e898306d25044402811f0492073c0128fc704ae0a944a587550f524c4208fc05d06d2201433f91cd13060bbc1738991025e04dc87382a7054a2afc3aa825704aa0cdc3d4855b023d017605f805d06d2076a02ec36904d201740f785db27720bbc567800927662dd202ec22d085202fc1348fc106d2260c1b3824505de01740e181330f4e1d0c8e981550c6613c202ec2ef05ce264409b81b905920a9c152805d04a60cda122c22d085202fc1348fc106d24a14122824904a2330c98882a484d31ea431384e684a33e14127c15b1ddd091602092d9039e35cc45581ef054908b62908acd221608b20edc46708ba076c2f98d8c84870fdc35d423d801219445ba41c98e1a4e2a0dfc05718a506ee5648f031d06383477d8581048906ae22080071b85039e0a787b4817f06fc1b481ab01ce049c10f80bf01d2028405180af163e260c014875905d219fc003896b0d3906ae0938369017e06ac2fd821f037e03a41e981ba837f02fc09380a313060284074867d0c2a06ee05784be824f087c55a40bf81e235e405193ed130602fc093888d21322f3c00486830b8606662e486ef052d05a6960858327f211641df41279af202fc9f6879b06560f02090c6510eee0484093415582b623fa093c3490c9e3c32090c60909ce0024312864f213600547ee8b7480e31e74518821502820c5c038812114b60d9c02f90f5149d048635b812080e30c5c0a0879d042a29240938a5b01be01c43f9890d02aa18dc0b48d2300be06741e6921e80e329240938a5b0332294c38580df09de0bc436b8215130621b446890410fb6461c0048347085e01c483a87a90c0e182411b87550cca187c3398e268333292406f84f31495055618b81410fe6213c4868169022a0da43f440df862e05048bc90e118ae0d1c468811501bd049e35b8317042a04866818a4e81bf213c48687e880e3295c7e58fc100e2327a06cca55015e2a9203ac40d0c25010e03a86510086162c20785dd1fed01ee755845c8087470c03a8657008609b203ad1c300ea3c3409440758c9e0efc4c185bf049d010e3d68029039e3c6437c8c970d9207c41f5826a80771fc477640218b0a0db42b9401d8cb62f9c20a801d01be12bc0aa400d801a00ec03a85850086168c11e86f511ee173496480210cb6194c6b08d53130633f41b6857302b60fec6a185e3095e1e2a021c075008600ec87d8d3c80eb010c01d800d00ea495469e407580ea048403d80211aa603646a6844304d1036603d8d59024e0484664857b1a32061403d8d59024e048466492b1101e228c06c8198830b059407f849324e9049e01d800d24aa3152090c18518aa003416f81851a5623dc09080431a7a00846a9819d1a32049c0b28cfd06fe017c84990ab1531067e2ef8c19244d0616006803b00820eaa090c00d0b2600ec0938ea71949009e0138121130625a2013c921258a009a090c29f0e620a0a013c9690b0a4fe401385728087010c03a812100f611ea090c00d0ec204840b0c0af163d048600687610cee1bd401d92d9015612344e984c6808701ec6a6803b0242010c1d5800c824304840cf8ca48243058407f8477114a21e40e48cdd08f623dc0908c551ac234641308165199215fc93a4161833e06140b08d0d01fe14dc29a81bb199206fc01e8241101e1edc4518e7f0aa2104a0dfc8f70afe15ec6b081211ab106ee16c800c82c3003401d819f030a124c6a9835b1a5603fc33880d9115a212c40c82bf063a0c7c6788bfb1ac206fc0578d73199200f40b0419f833e036445688a5103221e40dd81bf98aa00341e582871ab106ee01d85370a6a02bc04e8c551992014c01b83b70a9209020cfc00d05b634320ccc00d030a0b6c87c8d0c830b00ec00692551949048600686f50cae0a7c09040558fca01520aac5e307dd00ee0068cd9007606146a9815511ee33f4006858b030a354c01d815b07fa350c2ef860e830b00340c28d610b161d240cf8411182e49cc2ee8198833f23dc0c28d610cb21944006858b033e1df429f419f91ee194400683d903331d242078fd8830b00ec0cc80290a6206120ccc19908ba23da0ccc03b0332067c0dd83bc833f23dc057800d082e131c20787331fe1066623388f682ab358420383bc824f0b8c00640d98ce2040473f407b99b2003201dc00d19b231ca013c5dd050500861dc800d8a660f7c01d800d004e00846339285221231ac6438c472562203c45183cb18ee0e9c1d280130aae0f0c1e384a918fd009e8ba800c804343f4006c03b001a0f7c013802118aa01ec6398d611aa6125c652809d19920364407907c81b321dc0568d4307f60f6a056c03f244d029e969800280f70084013803b001a0f7c299853118e635846a9872100f6230c053407b807631cc1ef800d1ac2009c6a98721004214cc298807b014f4b4c28e407b87be00346b0803b18e6315401088c9118e2064481807b013a036203dc3df114611d46a687b7024e00346b080271aa601ec6a18c55194a029c1d68d3c814f14dc29a8053067901ee1fd8518804301ec013803b001a0f7c6398d611aa63294390803f004202b40538d4c81b3) (ReplayFast.packedGroup 6 0x3c642e385cb00ae1704014806508ba29ac07a80670f5213ec052875680cf11745e0802914d6131c25e89830c6a14b429193010b5a019c26a847f25363e146f28e990ae6071c01b85cf1ebe3e3c7c887230c8d01960d685cb097a171c02b85c1130618940c7865b022208dc30f84af045a01a40328522835b171c2e089831372266c291418f8c4a12f42638bc127a240041dd87a90a5a148c31584a909aa34820c6c4df0cf6100c58484ab1761061e0148a4b14b6142c52a4121920e204c4748121030e03547828721080e18020c3c907102a238c724812b8e423eec2a986468243241c40b87ed101e228c2ba83c70a06404a088c4bd09560e0c21a9055046d03d6884824e814b13ec33189a30f7901e628b864680b312f42d68526803f015c9488059003e117403c408ba2d6094c87440799252056c0d8401f9dd205bc94885cb0b82260c312807905b612f480d801f014a022c4aa8bcf019a442c11f81350521022e2e5808a814b015c9488059003e172c03c815b1252022e21e82e10861007e03c86251dd2260c095801f0a5901e602c8ee92522172c02b85c100f2079c04581210319022e0f3816d011607d40dc8524811705bc4c185d70ade031c0668965097a0cec29280f508421fc476b40799dd205bc4c180790bae15bc063900480f3044403c831d00b23ba492e929100ae260c0fa8105014a14940c990c9011602242d786230fe23b7a088c079063a015c3128ee902da172c2e385c1130606340fa818f030e048408884bc80f3172c03c84bd00ae260c2e5818d024207d40c88187031e17042e386251dd205b4088c1ad02220f947488061200906b621684a917c904860fa81870c4a14b426e84bd024214ec306418d930617042e389b90c4a3ba40b785cb0bae15bc06380cd12ca097c25e86d3046e1ea429689b909d211fc444407980ae0164774816f2522172c2e0898300f2175c2b780c7019a259412f84bd0a4a03d4864842107421fc4779407980ae01647749291022a09842e5898302e604140528079031a1494864816f24ba0454014898300be0bcc0d68347074204d443a81a304b2417413890e9119e3de485b41ada4ba00a4090852b0742355433490e9181a13e45b540a5835e06b4628407983ea05cc0148193011630f42178b4f148e2d2c02f8b430f3a01e202ccee9005205b40b7807f13060d14052805912c9090e96a9330847b161c0ad422d88ba01a429241fd80ae17042c289e91252247c004865b06da42c20f3ced902b63b5a025ca8f0062012c48941b1987e00c200fc0570e9a007a043c02500bd007e29c873f0e66139c22e81e7003e1aac3d4822d046e41d46c680870956161401286a3064a122416d90ad22ee42c4657401f8d561ea4116823720ea363404384b30da616144c1865d0d460c9411e801f026a04b40b781b103fa1db41d18255200906c62f585ab17fe16da00fc6ab045a363411e87a9046e41d404386d30b0a260c32e82e514ea0e6c00f81b10bd60fe211ed109006108b64c1899a83631ea4355812d003e005c012805f072200a417987cb085e0dec2d989831b1a41d411b8687189e13bc35784bd0f3e1b4c25582e503620aec163822d04e24314796422d8a823cec4668b95215e40f45a7419d9bae379c0ce8dba83df260c4ab41db93062582012c1db163e00920edc02500ca1d2c3a48c50801b003439241d1801a3fa20e0c00d112506ee0069264836700348e741ab801a1f1209bc00d100504be00688dc823f1d0439a823680cb00943538065098d02fe740803d1ca901961b48c5102660194012874d13ad019601287330e7e01942c28325017e14e435385cc817f02fc6ea821d1fd6009439f873300ca0c942c281b325b2260c08f86791b860b3c2b9827b0179047e970802480cb48a405f8dd5043a3fac01281f10e661cfc4c18d6f0152020c13685930d4617b41354025825e047c01281c5026601943a1871f19c20092097c11f004a071409980650e6e160c02b871b077e027a032c33f098d009609b8369025e092441b80bf004a0d9c09b8fcb023e04bc942836905d20f84696824709de06ac3d3874303761e9c3ba812f048e0da44c18c3312d6131c0a78064837706ec23387bd244e1d5a0ddc9fb176a3b420d5c36903760cfc05f811f026e06ec1b482e9059219ac233802506ce3f2c097928507c234b412482470bde4ee498881ab0bbe425c5488ac50d2227ec10e88d6837706ec097824906d204dc0e087530e1207264a8865509810706960838f097906ee05f802506ce04dc7e5811f025e4a141b482e907c234b412381bb277206ac2ef846714e62b145da8f38837702fc0128367026e3f2c08f812f250a0da417483e11a5a07243a9839b06724b643c683751dad04de3d48369025e04840dd813709cd06ee0978539250a0da411e812183de1a34121411f823e0484097c36905dd0486a088369023e048401281bb017e20140e8804105d206ac3d492d90735048608f8025017e260c1b394110b1e04bc0908fcb00123784303873b039a33aa0ddd09706c247dc0e8412f86d21c12090d411023e02fc4c183690cfe0734188817b04c2119c5ba411fa8220da44028121023e02fc0dd81c1025e160c2d18eb7037d04be0e0812f12164eb20e0c42b084a02b47e3412f84da01140978ecf04d506ee05f811f08cd)) (q (ReplayFast.packedGroup 6 0x84459e80af152a48ec596821300522cec116891910e2235453d8b38846f1a9c19f422d8012305412b8255225a03047f68071068e084459e822d046e017c1a78b3f1a2633943528698846f0dfc10f8d2f0c5a03aa116c34700123fb460a8255225a0304116805f043e35fc697853d20e6032408586d1084d08b60578a95042f0474599421180123fb40578a9502be1b5c26341fd965a0ac459d41f9805210bc8a5875c831f16140c741b784da000437a81b18b0a4f9a0c6c0491ddd05ee2c485a3031d036e9c290a916d502b604a805e813f4d840bd873d010e1d3c3a18749031a176c2f08aff01b6027c8e58fcb015a06da0c6c17b0e9e260c3a18737157a06349dc9282831b25a42b9825b04d505ee0bd80250e9e260c3a187370e9218243038abd12ae25449418639048e06320bdc15702f606c41368583031d06c63a187490fc22bfc2c1865482f71d240bd87e104c22f5a0bdc58f036205ec04387430e9e119c942858f004a055c305898307a2308c06d86cd0bc2177c26c80ab23963f2c5628a32836f10dc13541b18bb619520bdc14f130605ea043c7370e86021c05787491b09021e01485830e3606da034c7430e6e01a404385830361021e04391431f71021e04386510c12260c30383d10f1201a425e408788ce02bc263806980d2260c3a48b8d132e450c97d82cd1f7101a64c1873700d2193c043406980d20efa0f3cb9916be4d445d04027804e304434f8410833f01040cf41d58d621bf43448793025e349a01ec03d1b7d07262b08559031d06ee2f3818e83732a9c5188a9314f22a920dbc3bf03630c940c7401d8dee1bbc00e41af9d1e2c9a0d6c3bf031d06960128610833b345c153418f800217320c6d27709160ba20c3cf690e423d9a0c2cd8b077d037632080dc81d7012472f404d8efa400c02680eb0bf60c242db404d8efa01343af8fcb0fb20faa0bac5a30255055e4c185570ac20c9a095c00104e904964c7815a824317e40ad4113805207a410f883d268e44c2088c451267103fe7c2815a81f7339c0ad40f596fa2a7418c8b5481b70ad412d838e8037006c26340d7842e084454c403ba50a1e0a00dc01b130600042ad85690ac633fa00dc01b00760094569401b800200ec4c1801b0ca21f4c364802504da163c22e81b504d5034e7d887231f6502fe2d28583142902b694283a8814f2a8c1658aa0814b09640ab409ba4020d747f3408b80021982043c999077d01e62eb877080e306dc896406d8e3a26ea034c7770f0a10349d9406597324e445af4057882e1172028c60d00b9012e4c184b68087010c01dc9830985007e000826a803b08dc4dc83f080072964522807114a9000603291091e32171c02b85c1130618d400f8003009600747798e811b9227a4705809b0afe34ec0cd81d50b9e1754000803b0ae63ad406b86730cea19dc98580511ddd0076025801f2212000c36280651e32171c02b85c1130618d40ad8069219241a400e87eb080e061c6ff8e37091e125c0908721102a07e4471806c803b015c8848f1900ca000c0ad89290fe2007400f8e9b1bce38c47ba80530246059476c4069a212000c02b806502b624a432d87f10b960024025801f0d8a3c642e08029130618d42d9868703fa00842e785e30d5e01a474d8e3109f23b0432390ff14b20adc40787930dbe0a3c411890903763822034c5c10012260c884800300ae01940ad89290cb600842e7804b003e1b1478c8635080e37fc2bf86470e3201e2025c003003e019488480571dee3e746f58e3501aa066c04381868007007c03291091e32015c01480031d3e3e7402590691f4a123c24b88170fda029c00f800300ae44246f581651e81000e00f811500ca442478c80570c6a012c83480031e7a3a2c7a18d4b0e4200f42478647102a154c3df4003805201940259109006202b400f8f190b9613240018d8f0115000e02b91091e32012c8348031015a056c004801f022a01942e385c1130618d401e848f102a238c052800304e6110c034851117ee0f247c582eb0cb6044c0c64069a21201941398f190b8e170431a86470b9e1fdc1754003803e18d488480650096015c78c9069091e205447180a502ca205c3f68983219202b40ad80910b8e17040348125000603fc0ca841f1f25029601e8ded0256379a034c48f102623a440a885711c6205c3f6803d02ca0494416800b0636000c07d817501b6034c0d587f900da17d428b8069034901b632385530b9e1a6c3fb806c809700a405285c70b964a6c88480570ec24b8c5e081c9009501e62e385cb2536056c884840100f21d847c4407982b6007c247880f114600f400480652212015c2e089830c6a124c07f80bf0b22196c01085cf00f217fa05fc0ff092604540329109030a17fc0ce850105aa4bbc6e740ad803e01948848f190b8e172c02b86351de63a0477b8dc90afe026c056929b1de2061476b40ad8052029601280aa81373a042bf8115017e090440a88e302563be200fc01f00ca442478c805700523a6c7408e511d3e056c04d8407015a37fa034c647283a1b9a00fd10900ae007c73b9109003e36ec01b80651ce6015c034815b0ad6002478c85c70b82260c31a84011cde196c22e80a50ae6008416482ea814b173c1f2937f0c8d007e0329109003d01a603291091caa007e00f803080cf00dc1c24065a212) (q (ReplayFast.packedGroup 6 0x43e615852c81cf02b45b740db81560fd2054c20b012a04c203ec79709d647ca03dc1871ed5010e01480ab003600a402080a900fa260c0f88181037a07bc10e83310086158c666807a80870104014898303e202a403e80e70402043c9ed8d6f23fa4b648cb804d244e010c8ba809d059e3b5c0f0802505d2071c89f80db04fa0f144de8bb483c30924100810f037a078432f410f804a07bc02180410052260c32c8ad308de2b0c0f880a9081a060403e801b043a0cc407386d4809b00a402080a900fa260c66d81f1030206f46b792d9144a056c01281ef244e010c217917504020274615898126e22f8c026801b043a1ed419880e702761d4460682ab26d62d6446888cd0d6a22dc44a80310c0a12949438ad308d23aac9ed92fd1961013666d8c2b049200a402080a900fa260c0f88181037a35bc96c8a2502b600940f79227085e45d410082230cb22b4c5618459081a47f4135804d07d60c24584810f0a0a3cbc10985ef0492056c01492d9085e080404e8347042e2d8c5248b4104321c0480c86870fdd088e615815b005235bc01293db1d763b6c8fe84ef038e1d7c796813b04260a3410b8a491682086419183730a8a04dc46c421785563dda109cb1516520d2c58b402f805e09544af41ef805202ac1008661039e45d40de8029013a19943d4866115a6006c10e8604837b4a14310820119b600940de8ac30cc106f60148651042e336c0128213001202740de938509462e1a0dec2490052010466d81bd2006027410b821305d2189c10081ef058a16a4135421799b60094109877f008200a404e859303de19dc91392ff2156006a109c2130c42132c561421384023d22053c1ff014d08460ff8984829b05340b841ff80e2280a0fec453089d079e038835683c70b0413b41dd85820c2a03bc07708a641320eac0ad14b1074e2858df2834b1e5c88a419f88aa01ac76581e30e5d04d69428018826317e43f1410b8052069205fc4bb13cd01162328044808f11749bd818c808b3f040c6403f88ce063200eca7f16e90066000826c8027011413680010262004c7e58263008e00fc00c8015003a04d4263401d8b4a000400485c902160efc88588271372252c232852302b9004e022826d04c616940048047007e006400a8013015e42d4038825f098e4bec18785c90dee0a5c05f9011003904c60cf80af24ba04c484587ab0c22119c023803f0a5a05720cfc19f098e34146ce419f808a09b413185a50012006400a801304be131c1ca81ed02160a920ccc58f033d0576494815a82930754406413f805248ec5cf410d96be00a45244017973e30e45b0801724710366014801710fd03060fe8a44814f46545534071802e002460a8257130601c40cc868280e3005c05784c700bb4bec3814017a40e005c03880091fda2ddc02e8c1504aa092c0608983015e00a4262853d00be079c7d48ba315f22d82038d207002e02bc55580710122017455486b700522a9c0048c1504aa092c0608fed019e260c31980a7027e2a8491e884d121224ea053ca991556017c833931b10da21c442787ff0606077466980d880e303040048fed015e074c69780f10c662a6402f842f20862a9200bc0af2476005c54c8aa5043600a45538aab00ba002460a8255049644b4060807113060a2414e850702b61a1421188cf11de24fc54b8279014e02bc5558a9902b61a14552850700522a9c10d8423119e23bc49f8a9711a623d422587950a7a419c2968b01220a37d47b68fb115461bec3b3833322ba191466083cb1f55029e0578aab1532056c3428aa50a0e00a4553821b0846233c477893f152e234442788b71542029c0a486c113d6064438b830508d20aec272834106ba14b2085c18523de0efa079c6f7030a1bbc70e40778052111200bc009182a09540608fed130601dc00b821f0a7a16c200bc077015e267c004923b130603048968c1504aa01dc05780f303d2095c038810b002e0424086826d05c60b745659285192e425491185270fe1043621c82611fc606141b5410b815e2674004813912e6011c13685c9003b14b400e87f081e718b4076407785120a740048c1504ae095489680c1015e260c03b853d097d01de0ad923b00be14b494e92850012043202ec0091fda02bc1088b3d2476017481f80091fda084459e923b165a02bc54a80710216017c03b823706be2cac86f8b3280ef042c02f80091fda084459e923b165a01741bf80af152a00a459d8213225a09bc4c18b3f0a1e01dc08a81ff10922cdc595819101e60614136407780123fb459f810b04222cf491d8c1504ae095489680c100ee07a4079810d84da10e423882ee81e700247f68b3f0216017c1088b3d24762cb402e837f00522cec896826f182a095c12a8071130609840798b2b06d63dbc9bc40f384920a2413c827b159625cc350857319f60cbc6258483090a2cd459b8ca1053901de085805f00123fb41088b3d225a09bc60a82570182260c9c080f3165609ec350807719dd042e0048fed04222cf491d8b2d00ba0dfc0578a95042600a459d8c1504aa44b40608983004a087c29e8d2f167e0574839815b0216043458085f90a162cdc3dc84e51656071c111405d80123fb40148b3b04222cf491d8b2d0f4602bc54a8071130608b40128447046e1a9c1af805d165613bc10b8386845b00247f68b3f1306) (ReplayFast.packedGroup 6 0x481452b404f80ee013c52b8005154e08245b7801100d611240708fd711a641e45cc404f973201dc0ca8b6f0a1a01940278005154e08240528b8b088a150446888cd116e21640348b9f1e1204fc18b8695249e4d241d78b7b240a1bb481080c317422d343bb842d0e02326c0bb83d709a60af2034cb6f00ee2e64286819524760192027c005154e01dc104819516de02945c58143134a26845cc850d00ca01f45d089110f2e29bc46888cd119e046c08b87f310b223bc8a0809b173e01a41b78701142e326c8d58177069a3ffc80e9269009e23f204dc209122223443f99141121a22dc3cb8f1a80fb2e6403b819516de14340328005154e0824008920514ae29cc0b5854080ef017c03e8b9f00ee4fdc5af407780be2dbc0128ba100ee142c5cc4077800a017c03b80251742260c03e8b9f154e0c4c59d809b169a0d2c00890b31731026e1ae8af70582486c12d8fc50e2a0bd203bc011173201dc204407d80be026c5cc40698f5e4e8c5a6406596be02945c580112166061c0344005800a02bc52b844916dd001603e805f037a01f402f8b99170600440878b5f00ca0874099850706962d340028b9f028a037a087c07d00be0d8c03e805f02660e4408790aa80fb2e0c0578a57014a2e2c008819516de039c5cc811302ce2e840878ca100fa03945c9834713ba2d320b3cb830722044e0528b8b173206540088b5f00ca061c5e640df9fd62cea052cb99002202945c1811300be14240b3818916be037c5cf814521b62cec4d78b4c81bf037c25d8aa68313029406f8391154d059e28480a501be2a9c36986c716762e7c0a2839116bd051618a806882270094052cba10226017c3cb80df154e02bc52b8219002229cc2a388d910e632645af8225014a0e32089c0df154e04cc0a890a281bf037c0898c2b16bd04fe59d8b9f001e2e62089cb9902262e7c008844514c5044e5cc80df00224fdc5af87a50226295c03591bd06aa2cec68f8b248227037c5cc93f716be0044222840900ca1dbc9b381e081bf017c0898ba1027e2d7c06f8b3b06262e64287806881bf044c5d0805f002204fc5af8c9910d623bc434885910e21ffc5c1936701bd04fe5cc8b8300be044c5d0850f041211f408e88d1119e1fcc82e8f57169a017c08e8113174208243768359167605040d48167173e0e4c0358a568227017c08993b116bd044e5cc8b830022439486f8313169a4d9c59d4101933a004c27e401180222e6206fc05f174214545af8799107a08345a6836b0e023d5c64d81450e59026e6158b5f01360c6418a8aa706422cea052c9a5134234c49ae40119706029436b80111b3a04fc47593f7068e295c55387f500bd00460528b5f01be02bc0088a571f962cec92188d1116e12ec5c5915b1e8e2dea06fcb5f01360dfc5c193af014a00244c18aa706262cec87086c911a2233446791cd116e418c45e905d1f961b945d080df0d161a4c0808b4d21be017c08986c9130630cc1619073024d044e80d84be82032c94364831d11b64d9c160813b17160c341258101022612943b586bd03122e4c38b8ea1243609bc02f829903be19320c4c4d1099a077c1178298822711a423590d3172504063b286ff094a2e4c23490d281bf260c00480a516be026c1898b3b0dca2e845c193af0d9247347e590e111a222bc1bf8ccf01be1bec3808469169a126c90d864281bf438446788ef199e3a5c3808b93169a0b0486940a597062e7c052811316be0404057924d2116295c1a387ab04322e8406f8dc482032e7c052811316be2e0c55382150202295c25a9205068e2e840ec8dc516761c043768b4c82032e0c5cf93af154e08542a188d10fe606240808b3a83132e0c5cf93af154e08542a180a502262d7c4d289a118561bb49d8805f169a46445d0411386fa026c7e5831903fd040662e800e814b2e0c5cf93af00e2295c10c8543119e23bc22980a516be243c59d800f154e493484583470f562e842b680df8e024d72052cb9f01360c5459d8d1f0979026e034809b1636017a04dc0251fa22e82034c37d13061f0c870917911a20d1c0f087f300d22cec9b382c115ee2e2c05282531f9607fc0899025022a0b941238af5268e026c41e40698f8645e487088d1121a078418e884f116e0d1c10d837d01be2a9c0ff8a57055606445cf843f0d0e04045c5818917061eec5d0870d00d104068ee89eb0202129a0c8c347000a20f4386819081bf1f0c8bc90e111a21fcc42781e1068e00244c1815f0282037c57e8b9f022a0614136826b04960bf415d82e9250a103c0168715281a420c35041e186fa44c45a6802506962e820dec025174106261be87b3173e062455390e122f223441a380250fe6213c486805f23aa4d9c59d8267022a1fa20c4c77704360df40578a5714e615948c98fcb068e009468f91d516761adc0f0909f031206f20f0c6b7058e06f65cc80af14ae2d7c4c18a730aca48ac7e585b30d0200bc123826c80d301a43a9419199461e9c353806980d21d520c3cb5f226220f41a3837f16be017c0c881f3030e2a9c8d98313173e236c59d419196be4d1c59d8f61062a295c5398b9f046e119c055914301ce38b20c3cb5f0f4a02bc53981f503222e4c27b8c0b125a234446688b7117a061c5c58b830942133c16583af07ae2cec4d78785076210b45bd4187a6ce2cec18a84bb173d)))) (q (q (ReplayFast.packedGroup 6 0xa400e816700220484040408f85ba0b8c5f84081a4760074047826b009202046838071009202bc94381010c8639da040c26b046a0204a06913d00c2030c29e4081811e0124683401d84d6007410f8ab5043e08d407480a30142020489e806105290076047805d013602bc0249203003a1ab44088ef28137023c135805d1aae01240578ac10886264c3e08a8307020fb43568ef2811f286c02ec05d04d61a9c07783bf1306038202ec0ef0d4e08d402e80e1077d0176057805c810f1e8c5f08b60810708cc7d04081a2ea2b0203fcab901a501f687e802080a70d14121403780e647246374021831a00240b4802102d63e3c029807f031a00240108037025200440298de502d63e3c041818d0012008401b812902d23ce403e8fcb04ae095412980bf10c501f601b80531e7223ac6ce807d146100de01b8080810703541578e2d039e061a01bc18d00a6379401b80211e72002431a8029230a199461380430f5238b406a810d1f3230341bf8b031ebd02060108f8d031a013c04080830b7630e2041c081031a014c6f2802102d63e3c2c78f8d0106493484582dd05be1d1453a8a6908224b144d38e0e8107013c04785bb00d62962040c18d02d2014c010816b1f1e002403fc0f103321f243c7407d85ba044a01bc18d001230ac01b87cf003604cc10e805300523ce40218de51fd638b406a8c0c80a700841364037804a00840b586111f1d00860c68001009e008401b8f8f02b617e4029807d004a37dc6ba80f1038e12d203ec0371f1e0634000804f02b617e4010807d00fe03c49d88df680ff01f40c6815b006e3e3c79c80ab168a481434284b5044e044c03f835080fb00840c68f3900023f2c0ff80af01e2267c0894053831a056c01b802100023e2c0ae8053004a017c055850d1001014e01b818d02ba01f40418f8f0002013c0ad85f900423ce46fb8d750d0a12d41a88112806f02047c580371d7e06340b482611d323794029880f10460004027815b0c22411c0128f7d00be036c48b850d240a35aa040c021031a000430880870e7a3f2a01bc00118be00844ec81690b4a063400080ff010201f401b80af1f9633a41128ebc806f00840c689d901fe49e418e808102d2098474c8f7d1bca3e3c3708053101e210401b809b0026070c7758f89004e3e449d086031e2d026e0c68f39022607fc63a84b4806f13bc010818d1e7200040278ce902264d6454980e3146100860c6816904c23a6479c8de500a600040388253004247e401b80271f22317c07d88cb1cde044c45483071f11014e83d897b0afe3e4406f8f8e806f063400482a5018a07ec0f68ebf019a05a46f280211ee6014c1cb91f900e20a241308e99006e3ce4000880f102a208c4718917004e3e4404d81130026289407c8109090e3e247168ce90aaa3d7c6418f8a8137013c5188a9d01362a92066c169031a37940108f7300a601c41308e990012057c06682a503da07ec53a934b0b1a048c71640cd82d20954130823502ea057c0b4818d1bca00847b9805304c23a6400082350012048c71689f90ab203cc230402182d2063412a8261046a002406681ed054a00840ba91db213105d613c9005004e33ba010c18d001203340f682a502d2094c12a80711bca3ce40108113119638b484c80d523b6218c1ac812a8043063400481ed054a09bc03881691bca09842d28001046a029c518822101aa2a9402f8e2d11964ec45559379152e09ec0108cee819b28b40c68009019a0a940b482551e72000411a820502ea476c57a833300260e340898171014d05d60b48255213103360b48255019a42620b4c26b04c600042c4817502d24c447c741759bca3ce4757818d00123afc151828b02ea061c0578a9302260b747af812b19d9061e0488f39031a013c04e8fcb02264ec46158a9326b237dc02f924d01ca0d6458a4175831a38b407884f482d305ac13085ef031a05a41308001008202040ba827f18e2061c6158dab1501061e79c818d00123f2c0578b4503ba0efc31941759e7206340048c15033a069c04e8c2b0226029a0b5c5ef031a3e34330806482d330bc07f4167805201c46ba41619e9a18ea0a2ce5704ca2d749db886f1cad04fe0578685153504ae6ce924d098d04760e48280821f17e42858a7c807b00f472840278dea0474014810f096a009c095859f0b0a06ec05785a50b42336413182d9061a04fc3198ed702b600446ba81438bf23d0209fc1610239043e37a810e823b1bd408e810f821e0b7c0d8411d823a0004233411d823a04ac2cf85670dea07242b186db19b200040138a73031a02ac0ae411d8256167c2b386f50392158c36d81750b0a338401281cd25363a4462884c4821f04ac2d2810e822737940b28e6e821f336401840e7a45a076a070c7090e0e26ec64b402180421bc40c74085810a023421640df8002009a052c5830e3605a204dc6190f42335a03ec18d1eaa056a03bc5e908e5019631e8010807f29cc01f404f80fa2dbc03b804f0a2606545cc806500d20014553811d04120e4c902835917422d34219905f1ead01f65cc8b6f00ee013c2898005154e047410481950022295c53980e70a82233c469905d1fae41440d0406996de01dc0278513000a2a9c08e8209014a2e2c0a18011173e282c5af8b991e12150c87a88cf062e417459d86ed169a05dc7ab81a11742) (ReplayFast.packedGroup 6 0xe00e8002830b007486b406193060182022c01d008905d64c1817480a70074029402f930600ba0c1c01d26b1060600e8d6881830074060416b803a07520b4c01d1b11059e00e81b881bb007406e415f930606120acc01d1af501464c1805080db260c0364157803a0bca0aac01d0ccd054e4c18af4813b007404e4149803a0a4a0a1c01d26e104fe00e85d8826300745ee4129803a3852093c01d14bd048e00e89808243007444e4119803a3472089c01d1bed043600e90d8821700741da4109803a3e62080c01d181903f600e886281f7007480540f7803a08a2079c983030503c64c186a081df00747e540ed930626e2015c983005503a600e8c3881cb00749f140e3930625aa070c01d1d19037e00e893681b7007449940d9803a296a069c01d14a9033e00e8a30819b007452440cb803a2962063c01d148d030e00e8a42817f007452e40b7803a2932058c01d08c502be312830081570074055403f803a00fa052c03124b501966eb80af0162022c2bb85ef1bae02fc6d780a51b8e18f405b8dbd19760194004881324a2496c47486cf1bb22fa40ad84071bba0d4c54740bfa2ea375a05bd2851bad02c6000800d014b375c0578ddb22ea0292057d1431bbd02966d7840502b6371a051c45d008102860189250801b0034233409b8abe0292014c5f102910076014801d001a11140c640238f82008a045c26d250a3d8a040c00100ff00c4749407b800201ea03ec45d007101ee01890ba80eb02dc5aa407180fe01ea01ac0711c5a00d49428e00806b391c03a80351c8501d68848e2c806b01f46fe8907101e228c01a88170fda160440a88e308f238fc03a808b09520202045c907102a238c2c0848b1c22337c9679268810316cc0fb40758b6601f46fe8907101e228c7168035102e1fb42c0881511c611e471f822b092e39041a991431c7639141cc85d303ee110c2548e050916166c4048e1080e3336471640638062184201ac0351b65018657a872a808b4784022405b800243ba020c0310cc100e604580318072260c03a862500e2195c32c80310c12181c4cb8061008212f40a9805b02a2187c2da8e910e160974854806305d1018603880310cae260c4cb84c6806301d40388ad30136450c3128039010210b4065875b0062097c9b084c70d92018204dc0750c4a00e4040842d018e032c4c1900514e902062ef93610c2501d622e807180720004037d14317a501760b2819b092e1c9c483404182ae308a01cc039281a017201cc00104d600642c7913d095e189401c898300c2163c30981b512160102030c65900e901768a180308083091c4b540399306182402480390c4a00c40308af30b8900e6024940d00610076038800d01e200a4027801d001200340209441023210ec01c90fb0041010601c85b3003a00a400685a315a221fc1d7804f08a21e84103854711a222041e740398012003401c826b281a030c4108041033209b2020c00d007209aca0680c30012509c71c928704b202bc00e82110052013c6f88f4d04da1ec40b280410472187201cc0af003a0844014804f00120034a208bd30232470c21d8df100fa18740b28f4c803b089c00681f922ea008200bcbeb00dd0036006805d0d0500360408029002e089c8108395096a481c5408791068e007404d804f00be02848228b43085e324446788ef20ba233442c88d50a1e083c067836f0dc64de4072870102ee3d5c64d809100e6423401c80fd01da026405887d50356208c4208c6f0f0e0bec00640a1841e00a40278b291fbe2e8a04dc017044e2a04903801d01020e548108791085e00a4027805f16962c8c5ce861b0e020dbc5cd8ea911e6074447886b50d6e21645c48b391662326a00ec017096a0d1c81087750f22089c5409207072a020405780290022017c00e8c4316962c8c5528b9d17361c0430d820901362de405d81c1167206cc48d8b9d01ee056c19692588137089c06180ed02b60244098401d8102017c10780290022005c25a834720421dd43c882271502481c1ca842f015e056c286854511a623d400e826b04da092c04d8b5115562e8c8b78c9f01223e1c59f409b841e17e40e983790ece3b1200ec50d085e16cc55a809122de2d4458a8b4f0bf2186c52040178136056c038842f01b2059c040805f005200440578a870bf2005c3b3861b03a60d3c58b401781b200a4057842f02ce020402f8c9111a623d448a8011150e191476285b3003a005a04dc09b005218440248ef6813700a402780a1013602040578a87009210bc0518b2916c62aac30d8a631ea64e4424c8ba30dd2188c2d986c903c62b02051c08100be028421785f90a1e0ecc5a940a1805203da04dc029027e1f7c02480af009e02fc76b4081815e020401280291856286c4c181270146028404d80cd01a6029c7038f0681a7020461580af004a286c09380a3014203344c1809b0092034c81f86e91eb2142c7ce40d38142028c4a485fb030213f412c8158819b00a402780af004a10bc09f80bf09fa055490a85f91eb502fe05f86e88137028405180e90052013c0578025038619f44a486e9013604fc05fc5f91eb1026e057802514360124014809b014e3bda04dc0af207e18cc014804f085e127c03881e7003a2c5c2d98b0c810330ac01280490052013c085808102ce050c0ad408180923b5a00ed23b00ba)) (q (ReplayFast.packedGroup 6 0x332000c043002a00040c8805100b2006c016801f0036006409a80150c4e000402680390062056c0428586803704d400a805100020644018807d003638bc54187691dad00b60028632803700e40008415158100560168019003e006c01c842f002a0004018803b250e50344c9913d00ca42ec03f901b250a0b6477c8ef71dae2a0c36e8b53180e300439193908077006400d8001250a2b02016c019003e006c01c80010075006e03d8135006200b411e8031026a00b40008069003200140308247014218cc00d80e3133a11b40ad402d800201a400c8005027e00e4217800900b61e440a18547119a22f444a80610246091c03f80a107ae00b431981af00360c64071919b13160f9c07a402d8002007c01c87c1026a00b2024c1c50bae03dc03c4015800200c400a80491c9645d47d04049802a007c0248001046604d402b80431b21015e3e08038802b00040188015009204d40418a2b049a341a00ac001009208cc01c801f0f824db400a8fdd00620244865845d0832015c02680a501020bfc25e852d260216b200ac01f0002012411980390f8202440188015026a432c02b883905fe00040028ac08093056c02480011de9010e0218018810b1f0401685a50b1206b2025c15b1b9100de287907f119e23bc82e88cd10b2236422b879706de351c64d817717921c049bc80930e5a19b409e8137035602cc01b4041810a012c02092fb009201ec22282cd0041012e04280090c2e1e14012805f06ca055c1a3804b0e06013c22285b309320bdc5ae40858d4e001c19f4041823e0102037c635010d01a601886f280cb00c40574063800a029a030c005042101668e9805880b700c432f40598062016a028c03114e1013601893da808318a4028402b8896074a011c06b03f90016002803100c2018c0118bf3008209ac12a826d1b020134123806900561f042968fdd0fe100ae004802300c609b41238061000a00c413582551a2e0a94015806900ca00bc8568d8124a22fcc25e8fdd151e204424080591a2101a607984bc80cb008c0048d17054a09e4031826d048e00140268d8100622fcc92e862306d614b47ee8f4502b50016011800901120014030802300c64b1c135825704aa17940158065227a110c31f80f300be09b465a928501d203040c080e50b761adc90b871080cb018c13692850311018601180630012029425d806f04d612ec89e80b109c62f4a019c2a101e1008e031826d0046497402781830722044c8458791249a01a4019805f006a244428788cf20ba2a0416e80aa806730ac011c06301de010421780090062496c0918143004604cc856806904da01340e584ef145e2344440814d04d60c8412f8557074a428c2a5928705be3644016852902021b7406a83d48047018c136806301de00c492893db00123a4c92d806904d6008c1a38b0305ba0dac1689287029a3af40b890ad1d0a3dc42b1814b02a227640428fd3013e048406180bb016d008e031826b01de00c492893db00123a4c03480230c462bec9439285048e018c5f8808f029a0182011c063011609ac077804d001200c492d8123008203842dc928500ca387c7b28023093a3d7401982ec80d3081c1128143000e018c00480ef1d2605240918be3008210bc2a388cd20c609ac125925127b609b410e81ed03d201a45818d33250e09bc4ec842d0146030c4e680b68147018c0038009044a03bc749821d00d209b4168836b068e027e003814902462f8c02f8143013e2c842968202813f05e4092406980c6360410382250286001c00480ef1d2605240918be3008210bc2a388cd04da013492893db043a017c135816f03d607a4034915505d20d04943929b0aba12e40458065013e03541e58e20813f030c06380d9024e0632034c207044a050c0038063001203bc749814902462f8c020842f0a8e233442c826d009a087402f816f05760b64034855d0d86063c62d8197018e491406c4069844a03bc031800724a24f6c004826b03da07a457d8343250e276421680a301dd018e004806900c6022668b82a480c7018c84587910722089400080050306044c6158a8100be00d42878911119e4174044809f015702ac5e480ad027632d2056c17706de143c27f8fff01a2030a055c2b3018d027e9268347044a045416e81a302e602f2044d08b0eea49340a7830f05a61baa034c063044a2a04034406f81920612034c063044a0024034801302da1db41d1812d005d01a603188eb001201a41308a75054e0472034c0630dd6009c175806311d6089453a800118221a72031c001000a16cc00480ef00c6055409882a704de0304125826104aa009c01590ad00d24254175830708be13b41df82ef01d20d1c0eb80cd16822d6c8a4885d11aa05fc5ae406980c600040aa80ef00120a9c12a826102e900ae00981330bae0224082802b02a6064a031c0011a2e03ba01ac20f0416034a003c063006217bc012806f000e00fc222800d037e02ac0ad8009006a01a402f810b02d602b4286820f0b763b146d38faf0c3602dc04f86cb032a030a037c09b04d600c40068d090d8e44f4037409b8062026a0cac03103090646018838a831f316c06a8064831b1c041b98859025e0a3c8d54189801a2f4a0c2c00d23f104de1b980b5026d019e6d884051bd500f6033803c821b04340c24187873e033200ec3630155) (q (ReplayFast.packedGroup 6 0x32c00f87a101b6037c61593b10dda017c06c80c7023220c4287870102ee08c450b88cd119e00ac097818b0bee417435786b30db23d5c0d9802902361f540124009800e36741a393f700be1ebc36b800101a64e8c9d880c701b21c040f282310afa013c00080d3003e1c04015850f02ee033c3d089110316079446688cf10b2417419491ab1eae1934039811b0fad000600284c7000e013c615805f276236741a3835900022e745a887a102ee263c5b94001800e002c6ce800d001e098400080090105003e0038d9d05be1ebc6c2400d809e1e5400b8aa5009e04343ca82af00ee02d402a400b80160074136400b809e001c1b2800d173a115c3d08aab00162e8c007801700da2cfa006c1b7000e013c3ca800b00260d6400882eb05760d8c02f810d01020d1c006803504da098c2d9910900a2092c7fc803d1dba00c4595897912ea03e401b4013809e131404382af0031003602789a9135a2d3c5cd80711551002e0db8007072a07b4003804f00220bac3d7826d2212002c00482af00f2012a003c007000b001400c4007800e0034009801500c600ec027806f002203ac01385b30392006c030802f00a61adc7fc816300d62a2a00dc03f009a00e403481fb00ba07741424015a2123b5a009c00d000e170c2e486ef0036018c01f80090026057c33780610282016c0318065021a27b4066801523250036027800d021218cc010803b00c600fc1588089010e2d6451e80f48043003400385b3182618cc084804f00de005c53b80890c3203d2006c0070b66013c2e185c90dde1bdc0068063007e0024024801302be19bc076837101fa1ba4030802301ae0ac43ca814116822d6c0be8065009e11540888883119a0ebc0d5808500e9003600386f70dde009c00885b3008e003400980450002010c35c826105d50036086813f009e186c02c849916ba331c069400784d6008402b807f0496013c003800d02c211740218067005a00cc020402d80fa00b2020c10d001a04fc010807f002209ac125804f0082006c030806300b601940a0933913da2344066884f23260bf4035c347028d0036010807f000e013c00c8023001a37c2010c04f00d60062009c07b0025006e020801a802700840094045808a004a000c001002501661448058811338bc00940879a3e004a042ca6d0025020e19a801280ff4b1c009403f851200fa03dce95002501b6487801280d70a240704069a396004a033d10b00250176062801280af095c009400b80163a02025c2a50025010e31880128073094c0094023800a008a005c0110476002c0db82ea8017002c88485bc804b02d405c8098804701ac031402181ce1b2403682a8803b009c011400b847609b4013823b0046004416a800b205616f400c801d00121694125803f04a601f42e486ef02be19bc1b581c70012092c01f825300fa057c94a82730071002e003804b004a002c021800d0041010e02b8018801708ec834804b00323d0473b8e3500ba059406a80430015012e025800d00ce379202ecfa51e8238d402e8f9c808700347c2882500d100b609f802c805f013c031803b00c2014c2dd8594805b01ec027402582b6006200bc45713be01da009c017162e004c1ac8017162e36740128b22802f0df403f401380262a4c4758b15002600b400b8b22805b2a4c1b3860b00be0d1c591804f018605dc3d0898f1631004e00993b11651004e0168b2304420e54009402d80be2c54027802d017e02a45d5402d869a25c44b68071018500969d880179652004e0618b27010602140128017005a00bc531844d0025005e0428b1708ae0094041821914c62a6c28585f9021e201c36e8016804b02140418043043200940bf88d910e60c8458b8b1325cd00960178133043a37047f58024810b30ac0214083808630ac01f40438106010c00c40838032056c027844d012a143c10c81a5119e224417c402380220bba00fc219042a033a00dc10d009e03ec6e58f53033e008c5ae401180360034008401b84da006400282dd0032007c135801b025611748f0803e803f098416e8019022a007c086804f00ca00fc03187a1258e01840a0839d0fba01ae03580fc810300d45528a9710be151a03fc03f003101f6027806100763ea4031407b821a0512038c1770f2a115c287807080f30b24036407180e2045c4324077855e186c41988f90f8e471c3254071a0fe233c82e8219006e046c7ab406987d2008420285d0808b442c023400180020112027c001009d0196000818080c7000403140618002030202dc00102d10166000816680af000406e40538002061a028c001182101360008130809300040944043800236d201fc00101dd00ee00080e880730004072403180024892017c001174d00b60008aac804b00045d2401380022eb2008c0190002006c04d8027000a00440098efd00a6098c01281c3212605a40778071012e094c22a80fc80270014009801b01364a440ae80ff108600b40e282d304c649dc09c8103005e1ec4583402f93b2425414d8359009100b6000929101fe00240028013003e03bc0168107144a0234017402d804e0b9a00fcd9d098d006e000809b252202742c4826105ba0b5c095801b0dee1bbc2e1801901fe0564004812900ee247200dc12b04c205ec5e7800101fe0fcc0ac400d8002003200cc001007d005606c80c70696) (ReplayFast.packedGroup 0 0x28007009e0004004800300da186c1b980cf01a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35202 : (runProg 6 (evenMask 217) (s35202,get4 s35202 0) p35202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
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
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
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
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [30] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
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
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h36 h68 h84 h86 h88 h90 h92 h100 h102 h106 h108 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35202 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),Z4632,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1938,(R (R Z5812 u102 102) u112 112),Z1938,Z1938⟩,⟨(R Z2777 u22 22),Z6910,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3654,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1071 u86 86),(R Z4899 u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2122,Z6080,Z2122,Z2122⟩,⟨(R u113 Z2956 113),(R (R Z7205 u34 34) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3847,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,(R Z5168 u112 112),Z1364,Z1364⟩,⟨Z2357,(R Z6375 u88 88),Z2357,Z2357⟩,⟨(R u63 Z3128 63),(R Z7548 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4269 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1623,(R (R (R (R Z5399 u22 22) u86 86) u106 106) u112 112),Z1623,Z1623⟩,⟨(R u49 Z2550 49),Z6632,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3255 127),(R Z7744 u34 34),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z787 79),Z4700,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2016,(R (R Z5848 u106 106) u112 112),Z2016,Z2016⟩,⟨(R u127 Z2834 127),Z6983,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z275,Z3694,Z275,Z275⟩,⟨(R Z1176 u88 88),(R (R Z4946 u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2210 u44 44),Z6128,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u90 Z2995 90),(R Z7256 u34 34),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z480 u26 26),Z3876,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1454,(R (R Z5322 u22 22) u86 86),Z1454,Z1454⟩,⟨Z2384,(R Z6479 u92 92),Z2384,Z2384⟩,⟨Z3194,Z7604,Z3194,Z3194⟩⟩,⟨⟨Z693,(R (R Z4301 u22 22) u86 86),Z693,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5416 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),Z6703,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3272 63),(R Z7766 u34 34),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4767,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2039,(R Z5907 u92 92),Z2039,Z2039⟩,⟨Z2875,Z7018,Z2875,Z2875⟩⟩,⟨⟨(R u79 Z334 79),Z3738,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1262 90),Z5035,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),Z6170,(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨(R u63 Z3037 63),(R Z7449 u34 34),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4020,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1496,(R (R Z5352 u22 22) u86 86),Z1496,Z1496⟩,⟨(R Z2476 u44 44),(R Z6538 u34 34),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3216,(R (R Z7650 u34 34) u92 92),Z3216,Z3216⟩⟩,⟨⟨Z714,Z4348,Z714,Z714⟩,⟨(R Z1814 u100 100),(R Z5647 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u84 Z2680 84),(R (R Z6769 u34 34) u68 68),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3598,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1000 84),(R Z4834 u112 112),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6023 u68 68),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2908 u88 88),(R Z7118 u34 34),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z376,Z3773,Z376,Z376⟩,⟨(R u90 Z1333 90),(R (R Z5080 u22 22) u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2339,Z6258,Z2339,Z2339⟩,⟨Z3093,(R Z7513 u88 88),Z3093,Z3093⟩⟩,⟨⟨Z568,Z4132,Z568,Z568⟩,⟨Z1536,(R (R Z5371 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u113 Z2530 113),(R Z6563 u34 34),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3234 63),(R Z7693 u34 34),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4496,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1896,(R Z5747 u112 112),Z1896,Z1896⟩,⟨(R u113 Z2733 113),(R (R Z6839 u34 34) u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3464,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z759 15),(R Z4656 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1945 u34 34),(R (R Z5819 u106 106) u112 112),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2790,(R (R Z6947 u88 88) u92 92),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z237 65),Z3665,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1129,(R Z4912 u102 102),Z1129,Z1129⟩,⟨(R Z2131 u106 106),Z6092,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2966,(R Z7227 u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z441 65),Z3858,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1387,(R Z5179 u112 112),Z1387,Z1387⟩,⟨Z2361,(R Z6400 u88 88),Z2361,Z2361⟩,⟨(R u127 Z3152 127),(R Z7563 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4277 u22 22) u86 86) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1630,(R (R (R Z5404 u22 22) u86 86) u112 112),Z1630,Z1630⟩,⟨(R u113 Z2571 113),Z6644,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3259 127),(R Z7748 u34 34),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z810 u112 112),(R Z4716 u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2027,(R Z5858 u112 112),Z2027,Z2027⟩,⟨(R u127 Z2846 127),(R Z6992 u34 34),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3703,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1181,(R (R Z4950 u22 22) u86 86),Z1181,Z1181⟩,⟨(R u108 Z2217 108),Z6135,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u90 Z3006 90),(R (R Z7310 u34 34) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z485 u26 26),Z3882,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1470,(R (R Z5326 u22 22) u86 86),Z1470,Z1470⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6494 u34 34),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3198,Z7631,Z3198,Z3198⟩⟩,⟨⟨Z697,(R (R Z4305 u22 22) u86 86),Z697,Z697⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5474 u102 102) u106 106),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2633 113),Z6711,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3292 127),Z7780,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3560,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 (R u84 Z905 84) 90),(R (R Z4788 u22 22) u86 86),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u36 Z2043 36),(R Z5959 u68 68),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2883,Z7025,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z343 79),Z3749,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1268 90),(R Z5041 u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2295,(R Z6195 u34 34),Z2295,Z2295⟩,⟨(R u127 Z3051 127),Z7471,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4036 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,(R (R Z5358 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u49 Z2509 49),(R Z6543 u34 34),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3220,(R Z7667 u92 92),Z3220,Z3220⟩⟩,⟨⟨Z718,Z4364,Z718,Z718⟩,⟨(R u36 Z1825 36),(R Z5694 u112 112),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u84 Z2688 84),(R (R (R Z6796 u34 34) u68 68) u88 88),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3335⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3614,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u92 92),Z4858,(R (R u84 (R Z1020 u68 68) 84) u92 92),(R (R u84 (R Z1020 u68 68) 84) u92 92)⟩,⟨Z2083,Z6032,Z2083,Z2083⟩,⟨Z2912,Z7125,Z2912,Z2912⟩⟩,⟨⟨Z383,Z3813,Z383,Z383⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R (R Z5084 u22 22) u86 86) u112 112),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2344,Z6282,Z2344,Z2344⟩,⟨(R Z3097 u44 44),(R Z7521 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4176 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u90 Z1545 90),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2534 113),(R Z6568 u34 34),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3239 63),Z7716,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4592 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1913,(R (R Z5792 u102 102) u112 112),Z1913,Z1913⟩,⟨(R u113 Z2744 113),(R (R Z6845 u34 34) u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R Z4672 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2001,(R Z5832 u112 112),Z2001,Z2001⟩,⟨(R (R Z2803 u86 86) u102 102),Z6964,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z247,Z3672,Z247,Z247⟩,⟨Z1136,Z4920,Z1136,Z1136⟩,⟨Z2142,Z6100,Z2142,Z2142⟩,⟨Z2979,Z7241,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z450 65),Z3863,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1392 u92 92),(R Z5189 u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2365,Z6436,Z2365,Z2365⟩,⟨(R u127 Z3163 127),(R Z7578 u34 34),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4284 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1655 u92 92),(R (R (R Z5408 u22 22) u86 86) u112 112),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2575 113),Z6660,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3264,(R Z7753 u34 34),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z35,Z3540,Z35,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4735 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z2031 36),(R Z5865 u112 112),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z2852 127),(R Z6997 u34 34),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,Z3713,Z300,Z300⟩,⟨Z1202,Z4997,Z1202,Z1202⟩,⟨(R u108 Z2224 108),Z6144,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3019 63),Z7379,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z496,Z3976,Z496,Z496⟩,⟨Z1479,(R (R Z5344 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6520,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3208,(R Z7641 u92 92),Z3208,Z3208⟩⟩,⟨⟨Z705,(R (R Z4309 u22 22) u86 86),Z705,Z705⟩,⟨(R u36 Z1770 36),(R Z5499 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2645,(R (R Z6721 u34 34) u68 68),Z2645,Z2645⟩,⟨(R u127 Z3299 127),Z7828,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3577,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z941 u20 20),(R (R Z4793 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u36 Z2047 36),(R (R Z5989 u34 34) u68 68),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2888,(R Z7043 u34 34),Z2888,Z2888⟩⟩,⟨⟨Z356,Z3760,Z356,Z356⟩,⟨(R u90 Z1319 90),(R Z5051 u112 112),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2318,Z6220,Z2318,Z2318⟩,⟨(R u127 Z3062 127),(R Z7499 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4064,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5362 u22 22) u86 86),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2515 49),(R Z6554 u34 34),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3224,(R Z7672 u92 92),Z3224,Z3224⟩⟩,⟨⟨Z722,Z4440,Z722,Z722⟩,⟨(R (R u36 (R Z1840 u34 34) 36) u44 44),(R Z5704 u112 112),(R (R u36 (R Z1840 u34 34) 36) u44 44),(R (R u36 (R Z1840 u34 34) 36) u44 44)⟩,⟨(R u49 Z2705 49),(R Z6817 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3618,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1038,(R (R Z4872 u102 102) u112 112),Z1038,Z1038⟩,⟨Z2095,(R Z6062 u34 34),Z2095,Z2095⟩,⟨(R u49 Z2932 49),(R Z7131 u34 34),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3826,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1341,(R Z5134 u112 112),Z1341,Z1341⟩,⟨Z2349,(R Z6311 u34 34),Z2349,Z2349⟩,⟨Z3108,(R (R Z7525 u34 34) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z4255 u22 22) u86 86),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),Z6599,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3247 63),(R Z7733 u34 34),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4606 u102 102) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1922 u102 102),(R (R Z5800 u102 102) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2755,(R Z6866 u68 68),Z2755,Z2755⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z767 15),Z4684,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2007,(R Z5840 u106 106),Z2007,Z2007⟩,⟨(R u63 Z2814 63),(R Z6974 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z270 u22 22),Z3683,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1155,(R (R Z4941 u22 22) u86 86),Z1155,Z1155⟩,⟨(R (R Z2158 u34 34) u44 44),Z6112,(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨(R Z2989 u26 26),(R Z7250 u34 34),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z463,Z3872,Z463,Z463⟩,⟨Z1413,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1413,Z1413⟩,⟨Z2369,(R (R Z6455 u34 34) u92 92),Z2369,Z2369⟩,⟨Z3177,(R Z7591 u34 34),Z3177,Z3177⟩⟩,⟨⟨Z688,(R (R Z4292 u22 22) u86 86),Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5412 u22 22) u86 86) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z6692,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3268 63),(R Z7758 u34 34),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3546,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4752 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z2035 36),(R Z5871 u112 112),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2866,Z7002,Z2866,Z2866⟩⟩,⟨⟨(R u15 Z314 15),Z3721,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z5024 u102 102),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2241,Z6159,Z2241,Z2241⟩,⟨(R u63 Z3030 63),(R Z7413 u34 34),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z3988 u22 22) u86 86),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1492,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6533 u34 34),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3212,(R (R Z7645 u34 34) u92 92),Z3212,Z3212⟩⟩,⟨⟨Z710,Z4320,Z710,Z710⟩,⟨Z1808,(R (R Z5634 u106 106) u112 112),Z1808,Z1808⟩,⟨(R u36 Z2661 36),(R Z6737 u68 68),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3320,Z7851,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z951 84),(R (R Z4797 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2054,(R Z6008 u68 68),Z2054,Z2054⟩,⟨Z2899,(R Z7093 u88 88),Z2899,Z2899⟩⟩,⟨⟨Z369,Z3764,Z369,Z369⟩,⟨(R u90 Z1323 90),(R (R Z5075 u22 22) u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2328,(R Z6246 u92 92),Z2328,Z2328⟩,⟨Z3075,(R (R Z7505 u88 88) u92 92),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4125 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1527 90),(R (R Z5367 u22 22) u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2526 113),(R Z6559 u34 34),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3228,(R Z7687 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z728 15),(R Z4456 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1873,(R (R Z5734 u106 106) u112 112),Z1873,Z1873⟩,⟨(R u49 Z2719 49),(R Z6831 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3644,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1063,(R (R Z4885 u106 106) u112 112),Z1063,Z1063⟩,⟨Z2107,Z6072,Z2107,Z2107⟩,⟨(R u113 Z2947 113),(R Z7136 u34 34),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,Z3831,Z406,Z406⟩,⟨Z1350,(R Z5160 u102 102),Z1350,Z1350⟩,⟨Z2353,(R Z6360 u88 88),Z2353,Z2353⟩,⟨(R Z3119 u92 92),(R (R Z7530 u34 34) u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4263 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z6620,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3251 127),(R Z7739 u34 34),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4617 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1928,(R (R Z5807 u102 102) u112 112),Z1928,Z1928⟩,⟨Z2767,Z6890,Z2767,Z2767⟩,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),(R Z4634 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1939,(R (R Z5813 u102 102) u112 112),Z1939,Z1939⟩,⟨(R Z2778 u22 22),Z6914,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3656,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1072 u86 86),(R Z4900 u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2125,Z6087,Z2125,Z2125⟩,⟨(R u113 Z2958 113),(R Z7208 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3848,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,(R Z5173 u106 106),Z1366,Z1366⟩,⟨Z2358,(R Z6380 u88 88),Z2358,Z2358⟩,⟨(R u63 Z3140 63),(R Z7551 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4270 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1624,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1624,Z1624⟩,⟨(R u113 Z2568 113),Z6638,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3256 127),(R Z7745 u34 34),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3517,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z789 79),Z4708,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2022,(R (R Z5849 u106 106) u112 112),Z2022,Z2022⟩,⟨(R u127 Z2837 127),Z6985,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z284,Z3697,Z284,Z284⟩,⟨(R Z1177 u88 88),(R (R Z4947 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2211 u44 44),(R Z6130 u34 34),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u90 Z2998 90),Z7274,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z482 u26 26),Z3879,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1455,(R (R (R Z5323 u22 22) u86 86) u112 112),Z1455,Z1455⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6480 u92 92),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3195,Z7611,Z3195,Z3195⟩⟩,⟨⟨Z694,(R (R Z4302 u22 22) u86 86),Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5417 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),Z6704,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3273 63),(R Z7767 u34 34),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3555,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4784 u22 22) u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2040,(R Z5915 u34 34),Z2040,Z2040⟩,⟨Z2878,Z7019,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z335 79),Z3742,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1264 90),(R Z5037 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),Z6172,(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,⟨(R u127 Z3045 127),(R Z7450 u34 34),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4028,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1497,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1497,Z1497⟩,⟨(R Z2477 u44 44),(R Z6539 u34 34),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3217,(R (R Z7651 u34 34) u92 92),Z3217,Z3217⟩⟩,⟨⟨Z715,Z4352,Z715,Z715⟩,⟨(R Z1815 u100 100),(R Z5659 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u84 Z2682 84),(R (R Z6783 u34 34) u68 68),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3326⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3602,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R (R u84 (R Z1017 u68 68) 84) u88 88) u92 92),Z4838,(R (R (R u84 (R Z1017 u68 68) 84) u88 88) u92 92),(R (R (R u84 (R Z1017 u68 68) 84) u88 88) u92 92)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6024 u68 68),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z2909 u88 88),Z7119,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z377,Z3774,Z377,Z377⟩,⟨(R u90 Z1334 90),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2340,Z6270,Z2340,Z2340⟩,⟨(R Z3094 u44 44),(R Z7518 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z576,Z4144,Z576,Z576⟩,⟨(R u90 Z1538 90),(R (R Z5372 u22 22) u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2531 113),(R Z6564 u34 34),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3235 63),(R Z7694 u34 34),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4500 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1897,(R Z5749 u112 112),Z1897,Z1897⟩,⟨(R u113 Z2738 113),(R (R Z6840 u34 34) u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),(R (R Z4658 u106 106) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1946 u34 34),(R Z5824 u112 112),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2800 u102 102),(R (R Z6949 u34 34) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3666,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1130,Z4913,Z1130,Z1130⟩,⟨(R Z2133 u106 106),Z6095,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2971,(R (R Z7228 u34 34) u92 92),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z446 65),Z3859,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1388 u92 92),(R Z5183 u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2362,(R Z6410 u34 34),Z2362,Z2362⟩,⟨(R u127 Z3153 127),(R Z7566 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4279 u22 22) u86 86) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1631,(R (R Z5405 u22 22) u86 86),Z1631,Z1631⟩,⟨(R u113 Z2572 113),Z6648,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3260 127),(R Z7750 u34 34),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3525,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4718 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2028,(R Z5859 u112 112),Z2028,Z2028⟩,⟨(R u127 Z2847 127),(R Z6993 u34 34),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3704,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1190,(R (R Z4951 u22 22) u86 86),Z1190,Z1190⟩,⟨(R u108 Z2218 108),Z6136,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u90 Z3009 90),(R Z7322 u34 34),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z486,Z3884,Z486,Z486⟩,⟨Z1471,(R (R Z5340 u22 22) u86 86),Z1471,Z1471⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6495 u34 34),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3199,Z7632,Z3199,Z3199⟩⟩,⟨⟨Z702,(R (R Z4306 u22 22) u86 86),Z702,Z702⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5477 u102 102) u112 112),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2634 113),Z6712,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3294 127),Z7792,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3561,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z917,(R (R (R Z4790 u22 22) u86 86) u102 102),Z917,Z917⟩,⟨Z2044,(R Z5960 u68 68),Z2044,Z2044⟩,⟨Z2884,Z7034,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z344 79),Z3756,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1274,(R Z5043 u112 112),Z1274,Z1274⟩,⟨Z2300,(R Z6196 u34 34),Z2300,Z2300⟩,⟨(R u127 Z3056 127),(R (R Z7489 u88 88) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4040,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1504,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1504,Z1504⟩,⟨(R u49 Z2510 49),(R Z6544 u34 34),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3221,(R Z7669 u92 92),Z3221,Z3221⟩⟩,⟨⟨Z719,Z4368,Z719,Z719⟩,⟨(R u36 Z1828 36),(R Z5698 u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u84 Z2691 84),(R (R Z6802 u68 68) u88 88),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3341⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3615,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u92 92),(R Z4868 u102 102),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u92 92),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u92 92)⟩,⟨Z2084,Z6035,Z2084,Z2084⟩,⟨(R u49 Z2920 49),Z7126,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z394,Z3816,Z394,Z394⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R Z5085 u22 22) u86 86),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2345,Z6283,Z2345,Z2345⟩,⟨Z3099,(R (R Z7522 u34 34) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R Z590 u44 44),Z4188,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1550 u86 86),(R (R (R Z5385 u22 22) u86 86) u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2535 113),Z6587,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3241 63),Z7717,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4596 u102 102) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1918 u102 102),(R (R Z5797 u102 102) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2745 113),(R (R Z6846 u34 34) u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z764 15),Z4676,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2002,(R Z5833 u112 112),Z2002,Z2002⟩,⟨(R (R Z2804 u86 86) u102 102),Z6970,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z249,Z3675,Z249,Z249⟩,⟨Z1150,(R (R Z4937 u22 22) u86 86),Z1150,Z1150⟩,⟨Z2143,Z6104,Z2143,Z2143⟩,⟨Z2982,Z7245,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z452 65),Z3864,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,(R (R Z5314 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2366,Z6439,Z2366,Z2366⟩,⟨(R u127 Z3164 127),(R Z7588 u34 34),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z669,(R (R (R Z4286 u22 22) u86 86) u106 106),Z669,Z669⟩,⟨(R Z1656 u88 88),(R (R Z5409 u22 22) u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2576 113),Z6663,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3265 63),(R Z7755 u34 34),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3542,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4740,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2032,Z5867,Z2032,Z2032⟩,⟨Z2855,(R Z6998 u34 34),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z305 15),Z3716,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5007,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u108 Z2225 108),Z6147,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3023 63),(R (R Z7399 u88 88) u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z3985 u22 22) u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1481,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6524,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3209,(R Z7642 u92 92),Z3209,Z3209⟩⟩,⟨⟨Z706,(R (R Z4310 u22 22) u86 86),Z706,Z706⟩,⟨(R u36 Z1771 36),(R Z5601 u106 106),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2647,(R Z6724 u68 68),Z2647,Z2647⟩,⟨(R Z3316 u112 112),Z7829,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z948 84),(R (R Z4794 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z2048 36),(R (R Z5990 u34 34) u68 68),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2891,(R Z7084 u88 88),Z2891,Z2891⟩⟩,⟨⟨Z359,Z3761,Z359,Z359⟩,⟨(R u90 Z1320 90),(R Z5053 u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2319,Z6228,Z2319,Z2319⟩,⟨(R u127 Z3063 127),(R Z7500 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4104,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R (R Z5364 u22 22) u86 86) u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2518 49),(R Z6555 u34 34),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3225,(R Z7683 u92 92),Z3225,Z3225⟩⟩,⟨⟨Z723,(R Z4444 u106 106),Z723,Z723⟩,⟨(R (R u36 Z1843 36) u44 44),Z5707,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u49 Z2706 49),(R (R (R Z6819 u34 34) u68 68) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3619,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1045 u22 22),(R Z4873 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2102,(R Z6063 u34 34),Z2102,Z2102⟩,⟨(R u113 Z2940 113),(R Z7133 u34 34),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3828,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1343,Z5137,Z1343,Z1343⟩,⟨Z2350,(R Z6312 u34 34),Z2350,Z2350⟩,⟨(R u108 Z3109 108),(R (R Z7527 u34 34) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z618,(R (R Z4256 u22 22) u86 86),Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),Z6604,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3248 127),(R Z7734 u34 34),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4608 u102 102) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R (R Z5801 u102 102) u106 106),Z1923,Z1923⟩,⟨Z2756,(R Z6867 u68 68),Z2756,Z2756⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z768 15),Z4692,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2009,(R (R Z5843 u106 106) u112 112),Z2009,Z2009⟩,⟨(R u63 Z2815 63),(R Z6975 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z271 u22 22),Z3684,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1167,(R (R (R Z4943 u22 22) u86 86) u102 102),Z1167,Z1167⟩,⟨(R Z2159 u44 44),(R Z6116 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2990 u26 26),(R Z7253 u34 34),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z470,Z3873,Z470,Z470⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5319 u22 22) u86 86),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2370,(R (R Z6456 u34 34) u92 92),Z2370,Z2370⟩,⟨Z3182,(R Z7593 u34 34),Z3182,Z3182⟩⟩,⟨⟨Z689,(R (R Z4296 u22 22) u86 86),Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5413 u22 22) u86 86) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),Z6695,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3269 63),(R Z7763 u34 34),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,Z4756,Z864,Z864⟩,⟨(R u36 Z2036 36),Z5872,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2871,Z7009,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z320 15),Z3722,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1235,(R (R Z5025 u102 102) u112 112),Z1235,Z1235⟩,⟨(R u108 Z2278 108),Z6160,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3031 63),(R (R Z7424 u34 34) u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z512,Z4000,Z512,Z512⟩,⟨Z1493,(R (R Z5349 u22 22) u86 86),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6534 u34 34),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3213,(R (R Z7646 u34 34) u92 92),Z3213,Z3213⟩⟩,⟨⟨Z711,Z4324,Z711,Z711⟩,⟨Z1809,(R Z5636 u106 106),Z1809,Z1809⟩,⟨(R u36 Z2664 36),(R (R Z6738 u34 34) u68 68),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z952 84),(R (R Z4798 u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2066,(R Z6015 u68 68),Z2066,Z2066⟩,⟨Z2902,(R Z7097 u34 34),Z2902,Z2902⟩⟩,⟨⟨Z370,Z3765,Z370,Z370⟩,⟨(R u90 Z1324 90),(R (R Z5076 u22 22) u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2329,(R Z6254 u34 34),Z2329,Z2329⟩,⟨Z3080,(R (R Z7509 u88 88) u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4126 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1529,(R (R Z5368 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u113 Z2527 113),(R Z6560 u34 34),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3229,(R Z7688 u34 34),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z730 15),Z4460,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1892,(R Z5736 u106 106),Z1892,Z1892⟩,⟨(R u113 Z2727 113),(R Z6832 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3649,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1064,(R Z4890 u112 112),Z1064,Z1064⟩,⟨Z2108,Z6075,Z2108,Z2108⟩,⟨(R u113 Z2952 113),Z7155,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3832,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,(R (R Z5161 u102 102) u112 112),Z1357,Z1357⟩,⟨Z2354,(R (R Z6362 u34 34) u88 88),Z2354,Z2354⟩,⟨Z3124,(R Z7539 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4264 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5394 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),Z6624,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3252 127),(R Z7740 u34 34),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4620 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1932,(R Z5808 u102 102),Z1932,Z1932⟩,⟨Z2774,(R Z6891 u34 34),Z2774,Z2774⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3462,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z757 79),(R Z4636 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1940,(R Z5815 u102 102),Z1940,Z1940⟩,⟨(R Z2779 u22 22),Z6925,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3661,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1074 u86 86),(R (R Z4905 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2128,Z6088,Z2128,Z2128⟩,⟨Z2961,(R Z7217 u34 34),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z437 65),Z3849,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1367,(R (R Z5174 u106 106) u112 112),Z1367,Z1367⟩,⟨Z2359,(R Z6388 u88 88),Z2359,Z2359⟩,⟨Z3149,(R Z7555 u88 88),Z3149,Z3149⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4271 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1627,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1627,Z1627⟩,⟨(R u113 Z2569 113),Z6640,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3257 127),(R Z7746 u34 34),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3519,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z790 79),(R Z4710 u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2024,(R Z5853 u112 112),Z2024,Z2024⟩,⟨(R u127 Z2840 127),Z6989,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3699,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1179 u88 88),(R (R (R Z4948 u22 22) u86 86) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2212 u44 44),(R Z6131 u34 34),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3002,Z7287,Z3002,Z3002⟩⟩,⟨⟨(R Z483 u26 26),Z3880,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1456,(R (R Z5324 u22 22) u86 86),Z1456,Z1456⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6483 u92 92),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3196,Z7614,Z3196,Z3196⟩⟩,⟨⟨Z695,(R (R Z4303 u22 22) u86 86),Z695,Z695⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z5440,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2624 113),Z6707,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3274 63),(R Z7768 u34 34),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3557,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4786 u22 22) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u36 Z2041 36),Z5939,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2880,Z7020,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z340 79),Z3746,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1265 90),(R (R Z5038 u106 106) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z6180 u88 88),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u127 Z3049 127),(R Z7451 u34 34),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4032,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1499,(R (R Z5355 u22 22) u86 86),Z1499,Z1499⟩,⟨Z2478,(R Z6540 u34 34),Z2478,Z2478⟩,⟨Z3218,(R Z7660 u92 92),Z3218,Z3218⟩⟩,⟨⟨Z716,(R Z4356 u112 112),Z716,Z716⟩,⟨Z1817,Z5660,Z1817,Z1817⟩,⟨Z2684,(R (R (R Z6794 u68 68) u88 88) u92 92),Z2684,Z2684⟩,Z3327⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3603,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),Z4848,(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6027 u68 68),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R Z2910 u88 88),Z7120,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z378,Z3794,Z378,Z378⟩,⟨(R (R u90 Z1335 90) u92 92),(R (R Z5082 u22 22) u86 86),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2342,Z6279,Z2342,Z2342⟩,⟨(R Z3095 u44 44),(R Z7519 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z579,Z4160,Z579,Z579⟩,⟨(R u90 Z1539 90),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2532 113),(R Z6566 u34 34),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3237 63),(R Z7695 u34 34),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4508,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1911,Z5751,Z1911,Z1911⟩,⟨(R u113 Z2739 113),(R (R Z6841 u34 34) u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3467,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),(R (R Z4660 u106 106) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1950 u34 34),Z5825,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2801 u86 86),(R Z6952 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3668,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1132,Z4916,Z1132,Z1132⟩,⟨(R Z2134 u106 106),Z6096,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2976,(R Z7235 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z447 65),Z3860,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1389 u92 92),Z5186,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2363,(R Z6411 u34 34),Z2363,Z2363⟩,⟨(R u127 Z3154 127),(R (R Z7568 u34 34) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z5406 u22 22) u86 86),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2573 113),Z6651,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3261 127),(R Z7751 u34 34),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4720 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2029,(R Z5863 u112 112),Z2029,Z2029⟩,⟨(R u127 Z2849 127),(R Z6994 u34 34),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3706,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1191,Z4963,Z1191,Z1191⟩,⟨(R u108 Z2219 108),Z6139,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3012 u106 106),(R (R Z7333 u34 34) u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u90 Z488 90),Z3885,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1473,(R (R Z5341 u22 22) u86 86),Z1473,Z1473⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z6496 u34 34),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3200,(R (R Z7633 u34 34) u92 92),Z3200,Z3200⟩⟩,⟨⟨Z703,(R (R Z4307 u22 22) u86 86),Z703,Z703⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5478 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2635 113),(R (R Z6719 u68 68) u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3295 127),Z7801,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z88,Z3572,Z88,Z88⟩,⟨(R Z939 u20 20),(R (R Z4791 u22 22) u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2045,(R Z5964 u68 68),Z2045,Z2045⟩,⟨Z2885,(R Z7041 u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u79 Z346 79),Z3758,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1280,(R Z5047 u112 112),Z1280,Z1280⟩,⟨Z2316,Z6200,Z2316,Z2316⟩,⟨(R u127 Z3057 127),(R (R Z7491 u34 34) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4058 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1510,(R (R Z5360 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2511 49),(R Z6547 u34 34),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3222,(R Z7670 u92 92),Z3222,Z3222⟩⟩,⟨⟨Z720,Z4424,Z720,Z720⟩,⟨(R u36 Z1837 36),Z5701,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2694 u100 100),(R (R Z6804 u68 68) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3351⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3616,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u92 92),(R (R Z4869 u102 102) u106 106),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u92 92),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u92 92)⟩,⟨Z2087,(R Z6056 u92 92),Z2087,Z2087⟩,⟨(R u49 Z2921 49),(R Z7129 u34 34),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3817,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1339 90),(R (R Z5086 u22 22) u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2347,Z6290,Z2347,Z2347⟩,⟨(R u108 Z3100 108),(R (R Z7523 u34 34) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4253 u22 22) u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),Z6588,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3242 63),Z7728,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4600 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1919 u102 102),(R (R (R Z5798 u102 102) u106 106) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2750,(R (R Z6847 u34 34) u68 68),Z2750,Z2750⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z765 15),(R Z4678 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2004,(R Z5834 u112 112),Z2004,Z2004⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6971 u92 92),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z262,Z3680,Z262,Z262⟩,⟨Z1153,(R (R Z4939 u22 22) u86 86),Z1153,Z1153⟩,⟨Z2146,Z6106,Z2146,Z2146⟩,⟨Z2986,Z7247,Z2986,Z2986⟩⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,⟨Z1401,(R (R Z5315 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2367,Z6446,Z2367,Z2367⟩,⟨(R u127 Z3165 127),(R Z7589 u34 34),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z671,(R (R (R Z4288 u22 22) u86 86) u106 106),Z671,Z671⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z5410 u22 22) u86 86),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2577 113),Z6664,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3266 63),(R Z7756 u34 34),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3543,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4747 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2033,Z5868,Z2033,Z2033⟩,⟨Z2859,(R Z6999 u34 34),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),Z3718,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z5008 u112 112),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2229,Z6148,Z2229,Z2229⟩,⟨(R u63 Z3024 63),(R (R Z7401 u34 34) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z3986 u22 22) u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1482,(R (R Z5346 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6528,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3210,(R (R Z7643 u34 34) u92 92),Z3210,Z3210⟩⟩,⟨⟨Z707,(R (R Z4311 u22 22) u86 86),Z707,Z707⟩,⟨(R u36 Z1772 36),(R (R Z5618 u102 102) u106 106),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u36 Z2653 36),(R Z6727 u68 68),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3317,Z7830,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3579,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z949 84),(R (R (R Z4795 u22 22) u86 86) u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u36 Z2049 36),(R (R Z5991 u34 34) u68 68),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2896,(R (R Z7085 u34 34) u88 88),Z2896,Z2896⟩⟩,⟨⟨Z365,Z3762,Z365,Z365⟩,⟨(R u90 Z1321 90),Z5055,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2326,Z6231,Z2326,Z2326⟩,⟨Z3068,(R (R Z7501 u88 88) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),(R Z4108 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5365 u22 22) u86 86),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2524 49),(R Z6556 u34 34),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3226,(R Z7684 u92 92),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z726 15),Z4448,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u36 (R Z1844 u34 34) 36) u44 44),(R (R Z5718 u102 102) u106 106),(R (R u36 (R Z1844 u34 34) 36) u44 44),(R (R u36 (R Z1844 u34 34) 36) u44 44)⟩,⟨(R u49 Z2707 49),(R (R Z6822 u68 68) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3620,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1046 u22 22),Z4877,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2104,(R Z6064 u34 34),Z2104,Z2104⟩,⟨(R u113 Z2943 113),(R Z7134 u34 34),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3829,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1345,(R Z5144 u112 112),Z1345,Z1345⟩,⟨Z2351,Z6339,Z2351,Z2351⟩,⟨(R u108 Z3111 108),(R (R Z7528 u34 34) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4261 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,Z6616,Z2541,Z2541⟩,⟨(R u127 Z3249 127),(R Z7737 u34 34),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4610 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1926,(R (R Z5803 u102 102) u112 112),Z1926,Z1926⟩,⟨Z2761,(R Z6879 u68 68),Z2761,Z2761⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z785 79),(R Z4694 u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2010,(R Z5846 u106 106),Z2010,Z2010⟩,⟨(R u63 Z2824 63),(R Z6980 u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z272 u22 22),Z3686,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1168,(R (R Z4944 u22 22) u86 86),Z1168,Z1168⟩,⟨(R (R Z2162 u34 34) u44 44),Z6120,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R Z2991 u26 26),(R Z7254 u34 34),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,⟨Z1447,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1447,Z1447⟩,⟨Z2371,(R Z6464 u92 92),Z2371,Z2371⟩,⟨Z3184,(R Z7594 u34 34),Z3184,Z3184⟩⟩,⟨⟨Z690,(R (R (R Z4298 u22 22) u86 86) u112 112),Z690,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5414 u22 22) u86 86) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6696,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3270 63),(R Z7764 u34 34),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4757,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u36 Z2037 36),Z5879,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2872,Z7013,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z328 79),Z3733,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),(R Z5028 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112),Z6164,(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112),(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112)⟩,⟨(R u63 Z3035 63),(R Z7444 u34 34),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4004,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1494,(R (R Z5350 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6535 u34 34),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3214,(R (R Z7648 u34 34) u92 92),Z3214,Z3214⟩⟩,⟨⟨Z712,(R Z4336 u102 102),Z712,Z712⟩,⟨(R Z1812 u100 100),(R Z5639 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2669 u20 20),(R Z6753 u68 68),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z953 84),(R Z4809 u112 112),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z6016 u68 68),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2906,Z7106,Z2906,Z2906⟩⟩,⟨⟨Z372,Z3767,Z372,Z372⟩,⟨(R u90 Z1331 90),(R (R Z5077 u22 22) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2330,(R Z6255 u34 34),Z2330,Z2330⟩,⟨Z3086,(R (R Z7510 u88 88) u92 92),Z3086,Z3086⟩⟩,⟨⟨Z562,(R (R Z4127 u22 22) u86 86),Z562,Z562⟩,⟨(R u90 Z1532 90),(R (R (R Z5369 u22 22) u86 86) u112 112),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2528 113),(R Z6561 u34 34),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3232 63),(R Z7689 u34 34),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4468,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1893,(R Z5739 u112 112),Z1893,Z1893⟩,⟨(R u113 Z2731 113),(R Z6835 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3651,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1069,(R Z4894 u112 112),Z1069,Z1069⟩,⟨Z2109,Z6076,Z2109,Z2109⟩,⟨(R u113 Z2953 113),Z7156,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3842,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1362,(R Z5163 u102 102),Z1362,Z1362⟩,⟨Z2355,(R (R Z6363 u34 34) u88 88),Z2355,Z2355⟩,⟨(R u63 Z3125 63),(R Z7542 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4266 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1606,(R (R Z5395 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u49 Z2546 49),Z6627,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3253 127),(R Z7741 u34 34),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4624 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1933,(R Z5810 u102 102),Z1933,Z1933⟩,⟨(R Z2775 u22 22),Z6894,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3463,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,Z4640,Z758,Z758⟩,⟨Z1944,(R Z5816 u102 102),Z1944,Z1944⟩,⟨Z2781,(R Z6946 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z233 65),Z3663,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1075,Z4910,Z1075,Z1075⟩,⟨(R Z2130 u106 106),Z6091,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2965,Z7226,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R Z5177 u106 106),Z1382,Z1382⟩,⟨Z2360,(R Z6395 u88 88),Z2360,Z2360⟩,⟨(R u127 Z3151 127),(R Z7562 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4272 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1629,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1629,Z1629⟩,⟨(R u113 Z2570 113),Z6641,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3258 127),(R Z7747 u34 34),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z792 79),(R Z4712 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2025,(R Z5857 u112 112),Z2025,Z2025⟩,⟨(R u127 Z2841 127),Z6991,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3701,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1180 u88 88),(R (R Z4949 u22 22) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2214 u44 44),(R Z6132 u34 34),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u90 Z3004 90),Z7290,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z484 u26 26),Z3881,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1469,(R (R Z5325 u22 22) u86 86),Z1469,Z1469⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6488 u92 92),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3197,Z7617,Z3197,Z3197⟩⟩,⟨⟨Z696,(R (R Z4304 u22 22) u86 86),Z696,Z696⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z5461,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2632 113),Z6708,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3291 127),Z7778,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R (R Z4787 u22 22) u86 86),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u36 Z2042 36),(R Z5955 u68 68),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2882,Z7021,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z341 79),Z3747,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1267 90),(R Z5040 u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R u108 (R (R Z2294 u100 100) u106 106) 108) u112 112),(R Z6194 u34 34),(R (R u108 (R (R Z2294 u100 100) u106 106) 108) u112 112),(R (R u108 (R (R Z2294 u100 100) u106 106) 108) u112 112)⟩,⟨(R u127 Z3050 127),Z7470,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4034 u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1500,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1500,Z1500⟩,⟨(R Z2479 u44 44),(R Z6542 u34 34),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3219,(R Z7665 u92 92),Z3219,Z3219⟩⟩,⟨⟨Z717,Z4360,Z717,Z717⟩,⟨(R u36 Z1824 36),(R Z5683 u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u84 Z2686 84),(R (R Z6795 u68 68) u88 88),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3328⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3613,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u88 88),(R Z4855 u112 112),(R (R u84 (R Z1019 u68 68) 84) u88 88),(R (R u84 (R Z1019 u68 68) 84) u88 88)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6031,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R Z2911 u88 88),Z7121,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z379,Z3810,Z379,Z379⟩,⟨(R (R u90 Z1336 90) u92 92),(R (R Z5083 u22 22) u86 86),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2343,Z6280,Z2343,Z2343⟩,⟨(R Z3096 u44 44),(R Z7520 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),Z4172,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1542,(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),Z1542,Z1542⟩,⟨(R u113 Z2533 113),(R Z6567 u34 34),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3238 63),Z7714,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4512,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1912,(R Z5790 u102 102),Z1912,Z1912⟩,⟨(R u113 Z2743 113),(R (R Z6844 u34 34) u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3488,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u15 Z762 15),(R Z4664 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,(R Z5828 u112 112),Z1977,Z1977⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6955 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z244,Z3670,Z244,Z244⟩,⟨Z1133,(R Z4917 u112 112),Z1133,Z1133⟩,⟨Z2135,Z6099,Z2135,Z2135⟩,⟨Z2977,(R Z7237 u92 92),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z449 65),Z3861,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1390 u92 92),(R Z5188 u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2364,(R Z6412 u34 34),Z2364,Z2364⟩,⟨(R u127 Z3162 127),(R Z7577 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4282 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5407 u22 22) u86 86),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2574 113),Z6659,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3263 127),(R Z7752 u34 34),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4724,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2030,(R Z5864 u112 112),Z2030,Z2030⟩,⟨(R u127 Z2850 127),(R Z6995 u34 34),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3710,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1192,Z4965,Z1192,Z1192⟩,⟨(R u108 Z2223 108),Z6140,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3018,(R Z7355 u34 34),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z491 90),(R Z3958 u112 112),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1478,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1478,Z1478⟩,⟨Z2401,Z6504,Z2401,Z2401⟩,⟨Z3201,(R Z7639 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z704,(R (R Z4308 u22 22) u86 86),Z704,Z704⟩,⟨Z1765,(R Z5492 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2636 113),(R Z6720 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3297 127),Z7827,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z940 u20 20),(R (R (R Z4792 u22 22) u86 86) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2046,(R Z5966 u68 68),Z2046,Z2046⟩,⟨Z2886,Z7042,Z2886,Z2886⟩⟩,⟨⟨Z353,Z3759,Z353,Z353⟩,⟨Z1287,Z5050,Z1287,Z1287⟩,⟨Z2317,Z6204,Z2317,Z2317⟩,⟨(R u127 Z3061 127),(R Z7497 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4060 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1516,(R (R Z5361 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2514 49),(R Z6548 u34 34),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3223,(R Z7671 u92 92),Z3223,Z3223⟩⟩,⟨⟨Z721,(R Z4436 u102 102),Z721,Z721⟩,⟨(R (R u36 (R Z1839 u34 34) 36) u44 44),(R Z5702 u112 112),(R (R u36 (R Z1839 u34 34) 36) u44 44),(R (R u36 (R Z1839 u34 34) 36) u44 44)⟩,⟨Z2700,(R (R Z6808 u34 34) u68 68),Z2700,Z2700⟩,Z3352⟩⟩,⟨⟨⟨Z194,Z3617,Z194,Z194⟩,⟨Z1023,(R Z4870 u102 102),Z1023,Z1023⟩,⟨Z2089,Z6060,Z2089,Z2089⟩,⟨(R u49 Z2929 49),(R Z7130 u34 34),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z401 u68 68),Z3823,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R (R u90 Z1340 90) u92 92),(R (R Z5087 u22 22) u86 86),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2348,(R Z6310 u34 34),Z2348,Z2348⟩,⟨(R u108 Z3105 108),(R (R Z7524 u34 34) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4254 u22 22) u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z6596,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3244 63),Z7730,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4604 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1920 u102 102),(R (R Z5799 u102 102) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2753,(R Z6865 u68 68),Z2753,Z2753⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R Z4680 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2006,(R (R Z5839 u106 106) u112 112),Z2006,Z2006⟩,⟨Z2806,(R (R Z6972 u34 34) u92 92),Z2806,Z2806⟩⟩,⟨⟨(R Z268 u22 22),Z3682,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1154,(R (R Z4940 u22 22) u86 86),Z1154,Z1154⟩,⟨Z2155,Z6108,Z2155,Z2155⟩,⟨(R Z2988 u26 26),(R Z7249 u34 34),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z460,Z3868,Z460,Z460⟩,⟨Z1404,(R (R Z5316 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2368,(R (R Z6454 u34 34) u92 92),Z2368,Z2368⟩,⟨(R u127 Z3166 127),(R Z7590 u34 34),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z676,(R (R Z4290 u22 22) u86 86),Z676,Z676⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5411 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z6691,Z2594,Z2594⟩,⟨(R u63 Z3267 63),(R Z7757 u34 34),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4750,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2034,(R Z5870 u112 112),Z2034,Z2034⟩,⟨Z2863,(R Z7000 u34 34),Z2863,Z2863⟩⟩,⟨⟨(R u15 Z309 15),Z3719,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5022 u102 102) u106 106),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2230,Z6156,Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R Z7407 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z3987 u22 22) u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1491,(R (R Z5347 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6532,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3211,(R (R Z7644 u34 34) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z708,(R (R Z4312 u22 22) u86 86),Z708,Z708⟩,⟨Z1791,(R Z5628 u112 112),Z1791,Z1791⟩,⟨(R u36 Z2659 36),(R (R Z6736 u68 68) u92 92),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3318,Z7832,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3585,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z950 84),(R (R Z4796 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2050,(R (R Z5992 u34 34) u68 68),Z2050,Z2050⟩,⟨Z2897,(R Z7088 u88 88),Z2897,Z2897⟩⟩,⟨⟨Z366,Z3763,Z366,Z366⟩,⟨(R u90 Z1322 90),(R (R Z5073 u22 22) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2327,Z6242,Z2327,Z2327⟩,⟨Z3071,(R (R (R Z7502 u34 34) u88 88) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),Z4112,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R (R Z5366 u22 22) u86 86) u106 106),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2525 113),(R Z6558 u34 34),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3227,(R Z7685 u92 92),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z727 15),Z4452,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,(R Z5728 u112 112),Z1871,Z1871⟩,⟨(R u49 Z2718 49),(R (R Z6829 u34 34) u68 68),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3642,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1048 u22 22),(R Z4879 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2105,Z6067,Z2105,Z2105⟩,⟨(R u113 Z2946 113),(R Z7135 u34 34),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3830,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1349,(R (R Z5158 u102 102) u106 106),Z1349,Z1349⟩,⟨Z2352,(R (R Z6356 u88 88) u92 92),Z2352,Z2352⟩,⟨(R u108 Z3114 108),(R (R Z7529 u34 34) u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4262 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5391 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),Z6619,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3250 127),(R Z7738 u34 34),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4612 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1927,(R Z5804 u102 102),Z1927,Z1927⟩,⟨Z2764,(R Z6881 u68 68),Z2764,Z2764⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R Z4696 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2015,(R (R Z5847 u106 106) u112 112),Z2015,Z2015⟩,⟨(R u63 Z2826 63),(R Z6982 u34 34),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z273 u22 22),Z3688,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1171,(R (R (R Z4945 u22 22) u86 86) u106 106),Z1171,Z1171⟩,⟨Z2189,(R Z6124 u92 92),Z2189,Z2189⟩,⟨Z2992,(R Z7255 u34 34),Z2992,Z2992⟩⟩,⟨⟨Z474,Z3875,Z474,Z474⟩,⟨Z1452,(R (R Z5321 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2372,(R Z6467 u92 92),Z2372,Z2372⟩,⟨Z3186,(R Z7596 u34 34),Z3186,Z3186⟩⟩,⟨⟨Z691,(R (R (R Z4300 u22 22) u86 86) u112 112),Z691,Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5415 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),Z6700,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3271 63),(R Z7765 u34 34),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3551,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4764 u112 112),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2038,Z5903,Z2038,Z2038⟩,⟨Z2874,Z7016,Z2874,Z2874⟩⟩,⟨⟨(R u79 Z331 79),Z3735,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1260 u26 26),(R Z5032 u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R u108 (R (R Z2290 u100 100) u106 106) 108) u112 112),Z6168,(R (R u108 (R (R Z2290 u100 100) u106 106) 108) u112 112),(R (R u108 (R (R Z2290 u100 100) u106 106) 108) u112 112)⟩,⟨(R u63 Z3036 63),(R Z7446 u34 34),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4016 u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1495,(R (R Z5351 u22 22) u86 86),Z1495,Z1495⟩,⟨(R Z2475 u44 44),(R Z6536 u34 34),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3215,(R (R Z7649 u34 34) u92 92),Z3215,Z3215⟩⟩,⟨⟨Z713,Z4340,Z713,Z713⟩,⟨(R Z1813 u100 100),(R Z5643 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2678,(R (R Z6754 u34 34) u68 68),Z2678,Z2678⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z969,Z4832,Z969,Z969⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z6020 u68 68),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R Z2907 u88 88),(R (R Z7108 u34 34) u92 92),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z375,Z3769,Z375,Z375⟩,⟨(R u90 Z1332 90),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2338,(R Z6256 u34 34),Z2338,Z2338⟩,⟨(R Z3092 u44 44),(R (R Z7512 u34 34) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z565,(R (R Z4128 u22 22) u86 86),Z565,Z565⟩,⟨(R u90 Z1533 90),(R (R Z5370 u22 22) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2529 113),(R Z6562 u34 34),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3233 63),(R Z7690 u34 34),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4492,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1894,(R Z5743 u112 112),Z1894,Z1894⟩,⟨(R u113 Z2732 113),(R Z6837 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3652,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1070 u86 86),(R Z4898 u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2121,Z6079,Z2121,Z2121⟩,⟨(R u113 Z2955 113),Z7170,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3845,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1363,(R Z5164 u102 102),Z1363,Z1363⟩,⟨Z2356,(R (R Z6364 u34 34) u88 88),Z2356,Z2356⟩,⟨(R u63 Z3127 63),(R Z7546 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z643,(R (R Z4268 u22 22) u86 86),Z643,Z643⟩,⟨Z1617,(R (R Z5396 u22 22) u86 86),Z1617,Z1617⟩,⟨(R u49 Z2548 49),Z6628,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3254 127),(R Z7742 u34 34),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4628,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1934,(R (R Z5811 u102 102) u112 112),Z1934,Z1934⟩,⟨(R Z2776 u22 22),(R Z6907 u34 34),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35202 ok35202)
