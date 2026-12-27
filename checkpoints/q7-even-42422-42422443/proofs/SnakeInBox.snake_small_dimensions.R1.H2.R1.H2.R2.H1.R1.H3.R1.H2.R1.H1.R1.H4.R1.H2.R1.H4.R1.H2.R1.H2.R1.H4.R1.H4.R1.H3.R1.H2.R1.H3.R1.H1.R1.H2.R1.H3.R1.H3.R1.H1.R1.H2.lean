import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s9517 : Store4 := (node (node (node (node (node (lf 155653) (lf 1892455) (lf 1098979471933243412) (lf 155653)) (node (lf 22542605918217) (lf 8658067521) (lf 882806689014251576) (lf 22542605918217)) (node (lf 1531963) (lf 136347495432220) (lf 1531963) (lf 1531963)) (node (lf 14832738445) (lf 738665108095533064) (lf 14832738445) (lf 14832738445))) (node (node (lf 11074084997) (lf 7852679219) (lf 134148204068884) (lf 11074084997)) (node (lf 1392806) (lf 3211625) (lf 7969885260326791331908) (lf 1392806)) (node (lf 68723570810909) (lf 12214255656) (lf 68723570810909) (lf 68723570810909)) (node (lf 64327403610181) (lf 9002812823478508863496) (lf 64327403610181) (lf 64327403610181))) (node (node (lf 9463480452) (lf 134706416615604) (lf 9002839860469435924516) (lf 9463480452)) (node (lf 33538930286629) (lf 5637373968) (lf 1098987168514834502) (lf 33538930286629)) (node (lf 1035945575865442498) (lf 5637668908) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8120901719) (lf 7969885227341442498568) (lf 8120901719) (lf 8120901719))) (node (node (lf 51129237020685) (lf 66527500640313) (lf 972868785957175334) (lf 51129237020685)) (node (lf 1098981675520925860) (lf 4295295004) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7047094341) (lf 1015872) (lf 7047094341) (lf 7047094341)) (node (lf 1990887) (lf 747674510937079820) (lf 1990887) (lf 1990887)))) (node (node (node (lf 1138823) (lf 15503777959) (lf 945863679390810132) (lf 1138823)) (node (lf 57727112241161) (lf 3522845) (lf 972878681561825336) (lf 57727112241161)) (node (lf 138001260109995) (lf 14362001436) (lf 138001260109995) (lf 138001260109995)) (node (lf 5436465169) (lf 6936714436824497684488) (lf 5436465169) (lf 5436465169))) (node (node (lf 13221798021) (lf 16443662547) (lf 7969741127546529169444) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 3187075) (lf 990899676335702084) (lf 8929043885775664726162)) (node (lf 12685099188) (lf 13825065000) (lf 12685099188) (lf 12685099188)) (node (lf 51132995510293) (lf 828737103596027912) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 3422724115) (lf 16712130775) (lf 882795692287361060) (lf 3422724115)) (node (lf 64325255864357) (lf 327696) (lf 120953259130960) (lf 64325255864357)) (node (lf 8486466157489704943750) (lf 112155823800364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 120960977617098) (lf 972852292208951304) (lf 120960977617098) (lf 120960977617098))) (node (node (lf 303139) (lf 136905708208312) (lf 882798990822244394) (lf 303139)) (node (lf 135801968418983) (lf 8321826844) (lf 135801968418983) (lf 135801968418983)) (node (lf 7046995977) (lf 16643981396) (lf 7046995977) (lf 7046995977)) (node (lf 1990851) (lf 846753701128798220) (lf 1990851) (lf 1990851)))) (node (node (node (lf 1409359877) (lf 1925323) (lf 120952453726228) (lf 1409359877)) (node (lf 57728185999369) (lf 3326245) (lf 891816087292264508) (lf 57728185999369)) (node (lf 35738221977645) (lf 100059182366760) (lf 35738221977645) (lf 35738221977645)) (node (lf 64327403610195) (lf 8117306057544056471560) (lf 64327403610195) (lf 64327403610195))) (node (node (lf 2751602697) (lf 16846315731) (lf 6789203550022498926628) (lf 2751602697)) (node (lf 31339638579237) (lf 1597480) (lf 8117513256112264724548) (lf 31339638579237)) (node (lf 1614019) (lf 8322187304) (lf 1614019) (lf 1614019)) (node (lf 135804250415303) (lf 846751502105542664) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 10182981059645553156100) (lf 16577781975) (lf 972867686445547556) (lf 10182981059645553156100)) (node (lf 64325524299797) (lf 360464) (lf 64325524299797) (lf 64325524299797)) (node (lf 4765294601) (lf 98964368523316) (lf 4765294601) (lf 4765294601)) (node (lf 68725718556701) (lf 972852293282758664) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 1400995) (lf 16846315707) (lf 882803388868755506) (lf 1400995)) (node (lf 35737953558569) (lf 360476) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047159817) (lf 136354072559706) (lf 7047159817) (lf 7047159817)) (node (lf 7852564517) (lf 990868890010124300) (lf 7852564517) (lf 7852564517)))) (node (node (node (lf 4630618117) (lf 1925325) (lf 990907372917112852) (lf 4630618117)) (node (lf 24741897609229) (lf 3506497) (lf 972880880585080892) (lf 24741897609229)) (node (lf 68723839311917) (lf 8321859624) (lf 68723839311917) (lf 68723839311917)) (node (lf 51132995624981) (lf 7969741112153366380552) (lf 51132995624981) (lf 51132995624981))) (node (node (lf 24740957921293) (lf 112434528969722038816768052) (lf 7305739405685070168100) (lf 24740957921293)) (node (lf 64325524299827) (lf 13826023502) (lf 9003002007648207601732) (lf 64325524299827)) (node (lf 1613893) (lf 98960341893164) (lf 1613893) (lf 1613893)) (node (lf 135254427492550) (lf 882780299124572168) (lf 135254427492550) (lf 135254427492550))) (node (node (lf 14564139145) (lf 2039929) (lf 828753597881057318) (lf 14564139145)) (node (lf 134702859460773) (lf 8322023440) (lf 134702859460773) (lf 134702859460773)) (node (lf 7047159879) (lf 136351656640566) (lf 7047159879) (lf 7047159879)) (node (lf 1925349) (lf 76971182817292) (lf 1925349) (lf 1925349))) (node (node (lf 125355399856260) (lf 14020102025499227422780) (lf 7969840217733447778360) (lf 125355399856260)) (node (lf 11511308765289750364200) (lf 100059853537308) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 13758980293) (lf 6124949611188743929864) (lf 13758980293) (lf 13758980293)) (node (lf 1876133) (lf 846766893925957652) (lf 1876133) (lf 1876133))))) (node (node (node (node (lf 1106053) (lf 7047274535) (lf 103359462211604) (lf 1106053)) (node (lf 57727112241189) (lf 3219847) (lf 891813886658396216) (lf 57727112241189)) (node (lf 103916399648939) (lf 8322023452) (lf 103916399648939) (lf 103916399648939)) (node (lf 13893189830) (lf 1098953083653881864) (lf 13893189830) (lf 13893189830))) (node (node (lf 13221568645) (lf 7718199347) (lf 6789149506826970382372) (lf 13221568645)) (node (lf 92487031319405306755432466) (lf 3342697) (lf 891820485338775620) (lf 92487031319405306755432466)) (node (lf 68723570745373) (lf 524328) (lf 68723570745373) (lf 68723570745373)) (node (lf 48933972254741) (lf 6936804508817045258248) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 13691363466) (lf 136355885383860) (lf 846766895268331556) (lf 13691363466)) (node (lf 33538930286613) (lf 8321728528) (lf 972886378143219782) (lf 33538930286613)) (node (lf 963883583311200390) (lf 524332) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8120901717) (lf 8117459179931387346952) (lf 8120901717) (lf 8120901717))) (node (node (lf 51131384569877) (lf 136905775554777) (lf 990883184466690086) (lf 51131384569877)) (node (lf 1499191) (lf 112155286634524) (lf 1499191) (lf 1499191)) (node (lf 5436383241) (lf 13690896460) (lf 5436383241) (lf 5436383241)) (node (lf 1892547) (lf 765688907835981836) (lf 1892547) (lf 1892547)))) (node (node (node (lf 1204359) (lf 135255433986214) (lf 972885277557686292) (lf 1204359)) (node (lf 31338833158153) (lf 3178789) (lf 882808886426894396) (lf 31338833158153)) (node (lf 137451571470506) (lf 16643981340) (lf 137451571470506) (lf 137451571470506)) (node (lf 5436448785) (lf 7305649318299359805448) (lf 5436448785) (lf 5436448785))) (node (node (lf 11208302727) (lf 16443662515) (lf 8117315080136474017828) (lf 11208302727)) (node (lf 8929061901273685835922) (lf 3539325) (lf 107759119499332) (lf 8929061901273685835922)) (node (lf 1548468) (lf 119852807913512) (lf 1548468) (lf 1548468)) (node (lf 64327672045589) (lf 828737105206640648) (lf 64327672045589) (lf 64327672045589))) (node (node (lf 5570453523) (lf 16712130743) (lf 891802891542118436) (lf 5570453523)) (node (lf 64325255864341) (lf 100059182366736) (lf 134148204068944) (lf 64325255864341)) (node (lf 5436399685) (lf 13825065004) (lf 5436399685) (lf 5436399685)) (node (lf 137453719216338) (lf 990866690986868744) (lf 137453719216338) (lf 137453719216338))) (node (node (lf 417827) (lf 136905573990584) (lf 6936804531906789441586) (lf 417827)) (node (lf 1107986675685277862) (lf 98959536521244) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 7047159889) (lf 119861129461846) (lf 7047159889) (lf 7047159889)) (node (lf 8929278100447367282850) (lf 8117414146134136815628) (lf 8929278100447367282850) (lf 8929278100447367282850)))) (node (node (node (lf 2483101701) (lf 1925291) (lf 6979977236) (lf 2483101701)) (node (lf 15772115115) (lf 3162419) (lf 972880879511273532) (lf 15772115115)) (node (lf 35738221977629) (lf 4295327784) (lf 35738221977629) (lf 35738221977629)) (node (lf 48933972369429) (lf 738665112659066888) (lf 48933972369429) (lf 48933972369429))) (node (node (lf 9195012228) (lf 16846315699) (lf 6936777502612443775012) (lf 9195012228)) (node (lf 31339638579221) (lf 1335340) (lf 9002956971651933814852) (lf 31339638579221)) (node (lf 1630403) (lf 14362001448) (lf 1630403) (lf 1630403)) (node (lf 135804116164807) (lf 7969840191345168711688) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 1515657) (lf 16577781943) (lf 990882084955062308) (lf 1515657)) (node (lf 64324987297813) (lf 136347495268368) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973352519) (lf 113261777895476) (lf 5973352519) (lf 5973352519)) (node (lf 1810650) (lf 990866691792273416) (lf 1810650) (lf 1810650))) (node (node (lf 1466531) (lf 16846119099) (lf 9002893911361545863218) (lf 1466531)) (node (lf 66524816023607) (lf 8321859612) (lf 66524816023607) (lf 66524816023607)) (node (lf 120410416455883) (lf 16644014200) (lf 120410416455883) (lf 120410416455883)) (node (lf 6778560549) (lf 76972793921548) (lf 6778560549) (lf 6778560549)))) (node (node (node (lf 2483200005) (lf 1876173) (lf 1098993765584617492) (lf 2483200005)) (node (lf 33538124898317) (lf 3522881) (lf 9002983988851651575868) (lf 33538124898317)) (node (lf 68723839311901) (lf 98960341893160) (lf 68723839311901) (lf 68723839311901)) (node (lf 64327135158341) (lf 8117315064743311228936) (lf 64327135158341) (lf 64327135158341))) (node (node (lf 42333143965709) (lf 136355885498596) (lf 828752496758816804) (lf 42333143965709)) (node (lf 29140480991253) (lf 1597564) (lf 972886377069412422) (lf 29140480991253)) (node (lf 125358017388738) (lf 98964368425004) (lf 125358017388738) (lf 125358017388738)) (node (lf 135254360342726) (lf 7969876220142187741192) (lf 135254360342726) (lf 135254360342726))) (node (node (lf 14497022088) (lf 66528306077785) (lf 846767996390572070) (lf 14497022088)) (node (lf 846777897163571364) (lf 112155823800336) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5973270537) (lf 13825065024) (lf 5973270537) (lf 5973270537)) (node (lf 1990885) (lf 6789140486433576091660) (lf 1990885) (lf 1990885))) (node (node (lf 15503646887) (lf 2056439) (lf 846777891995222072) (lf 15503646887)) (node (lf 12416639157) (lf 1116992771199516700) (lf 12416639157) (lf 12416639157)) (node (lf 13758980237) (lf 6789032397843495747592) (lf 13758980237) (lf 13758980237)) (node (lf 16443547845) (lf 1098968476816801812) (lf 16443547845) (lf 16443547845))))) (node (node (node (node (lf 1138821) (lf 16577781959) (lf 1098981670956531732) (lf 1138821)) (node (lf 31338833174537) (lf 3490065) (lf 891813888269008952) (lf 31338833174537)) (node (lf 138001394393267) (lf 112155823800348) (lf 138001394393267) (lf 138001394393267)) (node (lf 1695946) (lf 6125057697579801018376) (lf 1695946) (lf 1695946))) (node (node (lf 11074117765) (lf 16577896691) (lf 6936723459416915230756) (lf 11074117765)) (node (lf 102816619602099) (lf 3285391) (lf 945863679390908484) (lf 102816619602099)) (node (lf 12685099188) (lf 8322023464) (lf 12685099188) (lf 12685099188)) (node (lf 64327403610133) (lf 7231952413996934955016) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 13691363460) (lf 16712130803) (lf 846766896878944292) (lf 13691363460)) (node (lf 64325524332597) (lf 112155286634512) (lf 1098987168515031110) (lf 64325524332597)) (node (lf 1035941177349128326) (lf 136347495432236) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16711885015) (lf 891787499989942280) (lf 16711885015) (lf 16711885015))) (node (node (lf 51131384569869) (lf 136905708437720) (lf 828755796904312874) (lf 51131384569869)) (node (lf 31339772796967) (lf 5637472284) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047159877) (lf 13825441870) (lf 7047159877) (lf 7047159877)) (node (lf 1990891) (lf 828739304229896204) (lf 1990891) (lf 1990891)))) (node (node (node (lf 1204363) (lf 13282196222757368004648) (lf 990899676335603732) (lf 1204363)) (node (lf 57728185999397) (lf 3195173) (lf 882808888037507132) (lf 57728185999397)) (node (lf 137451504287914) (lf 1015836) (lf 137451504287914) (lf 137451504287914)) (node (lf 1089988771729391762) (lf 738665111048454152) (lf 1089988771729391762) (lf 1089988771729391762))) (node (node (lf 13355786375) (lf 16577880275) (lf 747687705076613156) (lf 13355786375)) (node (lf 1482805) (lf 1597456) (lf 1098986069003206724) (lf 1482805)) (node (lf 532543) (lf 688168) (lf 532543) (lf 532543)) (node (lf 64327135043605) (lf 7231970428395444469768) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 14161436819) (lf 16577880279) (lf 891802893152731172) (lf 14161436819)) (node (lf 33538661720085) (lf 4295327760) (lf 9002984000946279481426) (lf 33538661720085)) (node (lf 5973270597) (lf 8322187308) (lf 5973270597) (lf 5973270597)) (node (lf 137453719216330) (lf 74773770665992) (lf 137453719216330) (lf 137453719216330))) (node (node (lf 1351843) (lf 2056315) (lf 9002839868166017318962) (lf 1351843)) (node (lf 135252279746738) (lf 4295327772) (lf 135252279746738) (lf 135252279746738)) (node (lf 5973352457) (lf 136353804124246) (lf 5973352457) (lf 5973352457)) (node (lf 7047258181) (lf 882782498147827724) (lf 7047258181) (lf 7047258181)))) (node (node (node (lf 1409392645) (lf 16846250155) (lf 134148203872276) (lf 1409392645)) (node (lf 1053944578863022218) (lf 3277113) (lf 990895278289190972) (lf 1053944578863022218)) (node (lf 68723839311925) (lf 360488) (lf 68723839311925) (lf 68723839311925)) (node (lf 51132995625029) (lf 6789149491433807593480) (lf 51132995625029) (lf 51132995625029))) (node (node (lf 11476770955) (lf 16309182643) (lf 9002812838871671652388) (lf 11476770955)) (node (lf 64325255864371) (lf 1597484) (lf 972885278631592004) (lf 64325255864371)) (node (lf 1663171) (lf 16643981352) (lf 1663171) (lf 1663171)) (node (lf 118761685926086) (lf 846751503716155400) (lf 118761685926086) (lf 118761685926086))) (node (node (lf 1777801) (lf 16577650871) (lf 828753596270444582) (lf 1777801)) (node (lf 103915996995749) (lf 12080021520) (lf 103915996995749) (lf 103915996995749)) (node (lf 7047094343) (lf 136351522422836) (lf 7047094343) (lf 7047094343)) (node (lf 1810636) (lf 1098953083654569992) (lf 1810636) (lf 1810636))) (node (node (lf 88255274414891845003001860) (lf 1130536563082215610) (lf 1098976173398556722) (lf 88255274414891845003001860)) (node (lf 66524279136297) (lf 98960341893148) (lf 66524279136297) (lf 66524279136297)) (node (lf 8634058123378647646346) (lf 630578715964833800) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007269) (lf 801730896981164052) (lf 2007269) (lf 2007269)))) (node (node (node (lf 4630814725) (lf 15705342156) (lf 1098997064119549972) (lf 4630814725)) (node (lf 33538124849165) (lf 3547567) (lf 1098981670956892220) (lf 33538124849165)) (node (lf 33538661785629) (lf 12080021544) (lf 33538661785629) (lf 33538661785629)) (node (lf 46734814781461) (lf 747672311913824264) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 42334217707533) (lf 136355885498548) (lf 7969822192339821985828) (lf 42334217707533)) (node (lf 64324987412517) (lf 2684583952) (lf 990900775847329862) (lf 64324987412517)) (node (lf 125357547602052) (lf 100059853537324) (lf 125357547602052) (lf 125357547602052)) (node (lf 1777753) (lf 882780300735184904) (lf 1777753) (lf 1777753))) (node (node (lf 6107144219) (lf 66528306077753) (lf 882796791798988838) (lf 6107144219)) (node (lf 1098979476296319140) (lf 1015824) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 7047012361) (lf 8322187328) (lf 7047012361) (lf 7047012361)) (node (lf 1876163) (lf 738667310071709708) (lf 1876163) (lf 1876163))) (node (node (lf 1035927981061849222) (lf 2048246) (lf 9002857885863061717048) (lf 1035927981061849222)) (node (lf 16711622839) (lf 5637668892) (lf 16711622839) (lf 16711622839)) (node (lf 14832738501) (lf 630578719991365640) (lf 14832738501) (lf 14832738501)) (node (lf 16443547813) (lf 828760191729549332) (lf 16443547813) (lf 16443547813))))) (node (node (node (node (lf 1204357) (lf 16577781927) (lf 107757508788244) (lf 1204357)) (node (lf 57728185999399) (lf 3277077) (lf 101162049732664) (lf 57728185999399)) (node (lf 138001394393259) (lf 8322187292) (lf 138001394393259) (lf 138001394393259)) (node (lf 13893189830) (lf 6789140484234552836104) (lf 13893189830) (lf 13893189830))) (node (node (lf 13221601413) (lf 16846332147) (lf 747687703466000420) (lf 13221601413)) (node (lf 8929061901273753084066) (lf 3277173) (lf 972885277557784644) (lf 8929061901273753084066)) (node (lf 1548474) (lf 13690830888) (lf 1548474) (lf 1548474)) (node (lf 64327672045637) (lf 7305739390291907379208) (lf 64327672045637) (lf 64327672045637))) (node (node (lf 1225023080250834952) (lf 16712130791) (lf 9002857874867945439268) (lf 1225023080250834952)) (node (lf 31339638464533) (lf 5637472272) (lf 118754235842640) (lf 31339638464533)) (node (lf 1035945575395639430) (lf 8322023468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 138003542139083) (lf 9002902895471056437256) (lf 138003542139083) (lf 138003542139083))) (node (node (lf 10478164998020038606860) (lf 136905708437688) (lf 846770193803214890) (lf 10478164998020038606860)) (node (lf 101717107957927) (lf 327708) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973254153) (lf 14362001492) (lf 5973254153) (lf 5973254153)) (node (lf 1925315) (lf 7231970430594467725324) (lf 1925315) (lf 1925315)))) (node (node (node (lf 872488965) (lf 2056427) (lf 1098986069003108372) (lf 872488965)) (node (lf 57727112224777) (lf 3260709) (lf 891816085681651772) (lf 57727112224777)) (node (lf 1548349) (lf 98959536521256) (lf 1548349) (lf 1548349)) (node (lf 48933972369477) (lf 7969732104954111623176) (lf 48933972369477) (lf 48933972369477))) (node (node (lf 13356032135) (lf 16577880243) (lf 765702101975515172) (lf 13356032135)) (node (lf 33538930286643) (lf 1597468) (lf 7969939303522319876164) (lf 33538930286643)) (node (lf 1441222253865320508) (lf 136347495596072) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 119311441748167) (lf 7305757404690416893960) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 10182981059645553156114) (lf 16577880247) (lf 90166933454884) (lf 10182981059645553156114)) (node (lf 64325524299813) (lf 5637505040) (lf 9003002015344788996178) (lf 64325524299813)) (node (lf 7047012421) (lf 1015852) (lf 7047012421) (lf 7047012421)) (node (lf 68725718605853) (lf 1098953083654373384) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 1368227) (lf 8389615707) (lf 9002857882564526833714) (lf 1368227)) (node (lf 135252279746726) (lf 5637505052) (lf 135252279746726) (lf 135252279746726)) (node (lf 7047094281) (lf 14362312790) (lf 7047094281) (lf 7047094281)) (node (lf 7047258149) (lf 891789697402585100) (lf 7047258149) (lf 7047258149)))) (node (node (node (lf 2483134469) (lf 15772246187) (lf 972892974139195412) (lf 2483134469)) (node (lf 33538124898341) (lf 3350935) (lf 103361072988220) (lf 33538124898341)) (node (lf 35738221912093) (lf 136347495268392) (lf 35738221912093) (lf 35738221912093)) (node (lf 64327672045651) (lf 6936723444023752441864) (lf 64327672045651) (lf 64327672045651))) (node (node (lf 13624500363) (lf 2007157) (lf 6936804524210208047140) (lf 13624500363)) (node (lf 33538661834789) (lf 1597504) (lf 9002983993249698086980) (lf 33538661834789)) (node (lf 1728707) (lf 1015848) (lf 1728707) (lf 1728707)) (node (lf 135254427492562) (lf 7305793433487435923464) (lf 135254427492562) (lf 135254427492562))) (node (node (lf 1777849) (lf 9150697582724241866934) (lf 7969822193439333613606) (lf 1777849)) (node (lf 134702859460787) (lf 524304) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436399625) (lf 12214337590) (lf 5436399625) (lf 5436399625)) (node (lf 1892581) (lf 738667307118788620) (lf 1892581) (lf 1892581))) (node (node (lf 125356406513826) (lf 14020102025499227619388) (lf 1098976173398753330) (lf 125356406513826)) (node (lf 66524816023593) (lf 98964368424988) (lf 66524816023593) (lf 66524816023593)) (node (lf 51132727140421) (lf 6051162634893771505672) (lf 51132727140421) (lf 51132727140421)) (node (lf 1876165) (lf 828752495148040212) (lf 1876165) (lf 1876165)))) (node (node (node (lf 9463472261) (lf 7852679251) (lf 1098999263142838292) (lf 9463472261)) (node (lf 1400999) (lf 3514795) (lf 891820483728162884) (lf 1400999)) (node (lf 68723570810925) (lf 98964368425000) (lf 68723570810925) (lf 68723570810925)) (node (lf 64327135158293) (lf 6789167505832317108232) (lf 64327135158293) (lf 64327135158293))) (node (node (lf 42334217805837) (lf 1117027414004498612) (lf 828752498369429540) (lf 42334217805837)) (node (lf 64324987412501) (lf 4295196688) (lf 108858631127110) (lf 64324987412501)) (node (lf 1026932878448541828) (lf 1116992771199516716) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 5973401685) (lf 891787498379329544) (lf 5973401685) (lf 5973401685))) (node (node (lf 33537050976269) (lf 66528305946681) (lf 91266445082662) (lf 33537050976269)) (node (lf 1098981675319574692) (lf 2953117724) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5973352517) (lf 16643981376) (lf 5973352517) (lf 5973352517)) (node (lf 1925351) (lf 738667311682322444) (lf 1925351) (lf 1925351))) (node (node (lf 31338833174565) (lf 8658067577) (lf 882806687403638840) (lf 31338833174565)) (node (lf 16711622837) (lf 524316) (lf 16711622837) (lf 16711622837)) (node (lf 13758931085) (lf 630578721601978376) (lf 13758931085) (lf 13758931085)) (node (lf 15369543845) (lf 846777889042399252) (lf 15369543845) (lf 15369543845))))))
set_option maxRecDepth 524288 in
private def p9517 : Prog := (q (q (ReplayFast.packedGroup 6 0xab41d8429f853e12440ab8496853f0a7c156c15502de0eba155c03104cd0a7e0ae848e84b711f423d825b08f107960f2829e81d307fc074822903cd0aa61548119022e0c1a0f2c11903c90aa61ae812305f90a7e15f812305b1069e16f811702320ba2069c47d01a60ffa0cdc0cb088d065e134826b03ea00c2079c2cd059603cc169404180820b4200dc1f100360a7a0a7c2c903120ca20a6c14d029d06560cd81950836069c2044195832a065c207419b8336107a14cc38505350256113827c801b003404a428583820d9a13bc36503120b7211cc2190436079a0f5c0d307f9013e0e7804e83d30614118403180620e020f3c03103d5078e154839283bb07bc14c41bd83de08e2041c375010506761ac83e8832306bc13740898112023c214418784c609f20adc24b01dd04d6123820a80eb064403a8135030d04ce099815b02da12f2099c3cb02a60f0a023c3e9092a01842014031837a0adc158819d02660ae415680310312011a0dec1e903ba079c0f182b2833b0a0415d418f82d6128a023c2af008e0ab20a5c14f029605842614187883a06742664135837a063a099c133026a061a12ac2e101c1092e1028255052508a6107827c83cb045c1614149840a09240a440d981b2036a07ec24b01f9011e08b8039008d07660ec81e5048102ae0ff80aa80a301c4028401584ee0aac142801483f708a41c7413b83f604ea1c7c13503ea0e3a1c8c27b04cd0e3e10881ea8533023414c424d801604da11cc08d047105d6125827c806f00dc0ba4231805e08240a241b984a206e2053c1ff014d08b6118822d04f906ee126827d046206ea1c2c227044a09f21c0c247048a07aa01ac213006903f607e80ee840f050402ec20504f9014603780a0808f081c023404f824600e402e400180a20004027437984aa03ba041c489087a020c22b437586ea0234043842886eb114403f846082b3121c22a8083087505360a6849f02b212aa0a6c165029a12fa0d1c14d02ca057c25f418f80ea06440d1818f08350d7e0fb813086b302642334323864603c407b8358867b0dd419e808f0102118a18bc37f010e0de2188c313062e03cc188435787a20e64041838e86470d7c07a835686430c8c19080f306690dd61cd839101060f4a19ec453011210aa073c0f701ea0cf206fc0e101ce037a1adc37506b60e4c1c28087070d0d6e1ad808d00fe0e721adc35b07550dd61ba8091010a022c216437586ea108c044843e86eb023c040845886b7020c1ca434b86960ed41c48083072d0d2e1a58445011210921a5c081011e116a199c33503820cca0b4c47f075205a424342d785ae0ed41d6816107610b5e16b816f02d2122a16bc48d02c6125a0cdc419033610320fec1fd05ad0c26184834b02de05541e0434b87a2055c2614309879212ec0ae84c6856b0f242538169098d0ace15982b503d5053e26384a7029e12ea0c9c11b05e1019e1be83f302d20fb202ec05d00ce064a170c10301b900260018008844300b40a240498442012403542df864a048c17042a786320b7c08d83128473006c11c41fd83120d6a0a8c30903fa05440ae82a683fb0c240fe83b902aa0ef2184c34b02a20c24153434b83fa0eda184c15102de127a154c44f02ae1132153c2a7095505460b1816902a212fa153c16f02ae128a0fec1fd079a053c1df41fd82c2052c1e240d9845608ea01ac035012901b60fe80d900d908e60638068833f073c184402183fa008203cc003048500860108078825f067c11c401f803e00ca020c1890695009e01381f7025d00260048040854b08ac12042a18042090a14fc0d300d10a76016814284df00bc1374217842608720bac21702e90a6e0fa824083b7076c0f2821c85330324034429783ae077c10e429583ea08ea144c28904190a4e0168146825f05fc0974273845208ea119c1f702fa04ea117c1fb026107fe119822e839709cc0e5406783fe019a0c0c18100090a46126827c845f08bc13e4289825a0a3205cc1fb017107fe0ff82aa84f307dc09d4207840e0052137c209028d073613981cc840f081c14c419384de09e2051c1f900d901d60c8819280d301a403a406b80d6028a142c29d0535081e14f8284834b0a5c14841a1854a0a9a09ec2a5052904c6098813c80ef01bc103406d80da01da09dc131027501f6037807c812b01c404a41478266051a055c0730155029e03980a6829304cc0a44145826605120a0c1330281050e099814282eb04d40ba402583f2009205bc071016d02a603980a883230a240c881a503421022144c289033e066c2054289882e06b42574287833e12c20ffc29d051104f6011813c805307fc0144193881e12dc0c984b28507107c25c819d099d081e015807c831b081c13e4137826e0632121c1f900f102de10b8037012900a60148078808b082405b404385520a4a002c043000a011205bc06f016d00960128078815308d402680a8847b0954076413f851e0a94143412f826204fa096c283054102e6098813c80f301b403c40b7805e01f2057c17303090056096812e8027090c0ed823c8023004c0088015088e02c423740138026031405780c10869005605a80c9086500460088013802602e406784308027110405b846c802310dc23580bd08f9003e0088015001e004c1eb401580220e0400b83748023004400a801b06ed) (ReplayFast.packedGroup 6 0xbc200bc019003a005c1f6401980321122009c0cd00250386079801a81af035c15240658796019426440d1816e03840748354817b069c15340af820a063a04ac1c5026d01f6056829880b3075405781d2806308ac06b823e803f0e4403e400980b201440048269032e091c1088027030a03c2004c0310012007a018c03103ea098c114821d012a0164067802701ce004204ac03104c6025202cc0d1006100d608c81fc8063009c02880050432086c018827d00b202f41078035014102f602c8051000a086410d803104ca05ec10581850012054a02cc005017e0864028821b04ca01640bd81e902a102ee12e828903b9021e0c68087006602ec0774087817a07aa03fc159010e01fc046845e810f021c213403d8206094a01dc03d00760bc2079c28f034203ca086c0450141042e1f6805f0915026e04d82f081cf08240a8407b843601ea06cc0e701b104260f18109055a0aba084c1b90895040e081848502ae0eaa081c15502de0e9a075c0eb087d03f60db81b5040a051207bc0f7089e07b422440f783de07cc255403381ee00cc20740f781ee0d7c1c140f7884205bc20a403381ee1052015c02b006503de0b0842081ab0df406a83f281eb0b540c4835280e708f40398378805f07d40178209028e06c4037822903ce089c14840f3843e04ba078c14b04420212077c47508ee03bc0b783a081df11dc23a816106be11ca076c0290021000609f8000807700ec1a440eb81321192074c0d304b502fe1338245048e033a01fc03f0659024e0498250809302fc024400b80520a8402b8084800f001c005803281cf039c0b782aa81cf13140ab83d481b30f3c265815d098103560ae83ee81a7044c06981208147028c0e0836f033e0daa069c239034503460fa80ff0482076411380fa809f0b1c172832f0662013c195403f807e0cda066c0d901c1021e043844e818b066406283cd011a0e32062c0910116113a061c07104bd01ce03980e881830c8c19040a381460c2a023c047023900ee01d82ce801b003413e409d8182067404e809707c503061ee842f0136110a05bc0c1016e030c0cd83f88187031406183fa8183034c066844101a20fda05bc0c70182032420240a784fe12aa032c15d0979011e023806300ca0f62051c0e706e502160b18085014605940b883b88147021425581670799024e0e181bf06d902160b6815f02d60ef203cc1b704f6064a00cc01907b900e61bb809107bd004603c8085024a00e407e808500f20a6405380a306b6004418e407980f2021409540798072021404981db05360e440858213043a07e41ad8078812700e4042805101d9021604981270109024e04280390126099c1c88245048e033c05581f9042e0352055c2550141024e02d8187020e0282042c08905ad003610a8109001a02aa03cc0eb05ad019e1f383e902ee0faa01fc1d105cd00e601c809300ce0d6c01f406783f2087410980a0807f0c540c58067023e0c9a01bc037039602da01cc21b0432054401c812b024e014407780a1020e040c13e8193035a0174112814700f2037201cc10d00a2086c10c80ef05ae03cc042803f022a00e407a80f701e20bea042c10d00a2086c10c80ef05ae024c0428114811304440444115834e00fa088c11106c2048c17f41118232045c1864093800a086c08880510142024c190810c81e7079407940ef849e03ba075c0eb061e04541894015850200520c5c23b05c600e41624093812600d208fc18b05910446012835a81d703ac1928111063d03ae08f81190635024e0498271049e042407540e7839e0dc201fc0e7062100f6141803f007a0b02141c30500720b6a124c2310491095e1bd83e5011e0f6a124c37902820814077423b807e00f415e4163856a058c1e881610775058e0b781630969021618b8091010a0f820d6c27d00ba095a0ccc4870752023c21d4195849209a2069c0d3086d01ee0288219019e093c03d820a82370aa41a6834102360bba0bac1ad032a06ac0cc407d82ea01f211cc123022e0d4208ec49507e2017c2084113823a044a0d4c2110475033e0288238819b03340678400833306640d484b284a30a141b440f5860203d417c41ad850606b41438194822b045418c419384a209f2090c33b03260ce2089c11302410226044834282430bb409083468327046c175408983260d3a040c357011211840408450855705541e3423b83ee05e410e4113822a044c17941c7876612640b78492837706ec0e3844501160ed20e3c08d01220e220ddc47b086e023c1d140ed8432086c07640e781ce0d14078833e837305741c641a3823a0bd408c82f6829b07d40a6418f838e09d20a9c1c5028503b614c82aa814b04ac09380a501d905361c2823a829705340a9814b0942055425a41538346054c0c74169837606e40f3410d82d204340b78163090104361d281610755035606a810c855f05bc1c542ad82aa055c1c9411d8222047408f830284ff11fc12e84ac84cb00c4132422d845a04da086c10d024d09c6127827c831b110421880bf07ed03ee028803104f903b607d80ec80fb063403e41a9835206520d6c195035a0a0a107c20f04e2079a128c29104a2079a027c27f009d098602e814484a70ea4243815d0905093e129824f03cd097e10981e684b7096c130849d04be1262130c25d04c2126a14fc29f076a)) (q (ReplayFast.packedGroup 5 0xb4028814d04d2065c0a482110309009602d8209014a01da011c00b00b606cc01181e1001609a41508295001602d413e40238016014402d82a104420614093812b03f602aa00fc029013e0062004c009007203ac047815d087100261bd839f01320e1a001c00b0006037400f8139004203d4004831c804309e40bc81848007008c010814d046608bc05c8003070a09e40678025005e061c13681a9021e08dc09c8015830600ac0fe801504ed00ae004803f00c900960d481850139008e1c28051001604ec10c81970529008600580db0531007e0568299001600ca004c0090052002400b800b004600ac03f401780160312004c0090956007c224800b08fe0234012814d001312ac00f8449001611fc046802108d203dc12c80310722089c0fa80090186005c100820d0546069403e806880630084234800b00e200c4256818700ad00c6005847f003e1124255802108d2027c22e8203011a03dc004801701750086005847f003e1124255808d0062096402584ad0192101c0de828f027a017c026800b08fe12ac00f8449080e06f41458043011a00c412c80f7009612b406480e1094a008424580a908e20124080812880bf038c07c404d8096002c00f80dd08fe1124255808d0062096407b84ad0192101c07084a5009a09ac11a80948097008424581f50096035c238404b801611fc255801f0892101c0de828f027a031c0188259011a03e4203800b08fe12ac00f8449037a0a34096803104b2023407b80e508ba01bc1068385011608041c781e88063002c23f801f08920084245805f03ea00c423880b1095609cc25282230096101c0de828b008601ac080812680bf002c23f801f089212ac0468025814e0cd2010c021003e112404b8407021e042c1784021803e112404b840705e2060403184a8803f002c01283ed003e008403680110916101c04f805f013611a200fc47f04860a8425580a700060ee40088091003e0cd201cc03904ad015e109819680a706bc043400b80a6015c00582790109002e0598057010a06a410d82190016020405081e901120a7a050c08906950206042817d0352002c028812b024e03fc0e680bd03d20284040833d020e064c05140bd80a205a418480a3026502ce10d821900a202f402b8085035206140a780b303d202840658127020e064c10340cb8762125c0b881c68167014414f8169061204ac07f83328117052c02a8150810f05040a181e1049900e601c808d01160dfa019c0870066032405940b58256049c08280dc816702d406583f4806700cc07780b3010d03360fa8012813b054c09a4047870a0e3a00ec29304de004200cc047013a) (q (ReplayFast.packedGroup 4 0x6a40c1817d06be04e410c8009046e0a5407d826d003a0052004c029000607fc00080050352060c013800b017e0034020814f06b6027c004400d800a01ec0604007800a09e4045400180020154002814b03ee04c4000c0050016001c013802904f208cc0018017001e07fc067820100ca00f406a8109001a03640f880bb0826031c03081ab0002006a006c1f7000a053406b801f0269001e0458005800e002c00282310026004413c821902fe05f40bc8053049203b41ad800303fe033c102805d001a072413a8105029e006200ec02304ed00160038055004209bc104800b008a01cc0fc821b047a07fc00381b104fa01440f480470352084400280af01be02dc012801c800b06440ba8363000a02d408d803b00cd00860058021002100960058211043a07e406981ba803b084410e81f9008a037c18e401380aa001e003800b00b60a840098195019a0342009c0070016016c150801d0526002c02881df032e004c068401d8016075c0fb801c804700d402040078016016c150835f005609ac012802f000e008c14e8293012608b414b808300ea05cc02783148047002c017805b004a056c108802d00a2008c03c80fd00b2086c01b810c805f0094005805b005a0614130829d04f6008c0db40258016016c104807704960092015c00b00b6) (ReplayFast.packedGroup 0 0xa022c003821b0052000c0ff8001000a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9517 : (runProg 5 (evenMask 217) (s9517,get4 s9517 0) p9517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h36 h48 h74 h76 h80 h84 h86 h88 h104 h106 h116 h118 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u77 := (R u80 (R u79 Z742 79) 80)
  have u75 := (R u80 (R u79 Z743 79) 80)
  have u71 := (R u80 (R u79 Z744 79) 80)
  have u95 := (R u80 (R u79 Z745 79) 80)
  have u111 := (R u80 (R u79 Z746 79) 80)
  have u16 := (R u80 Z758 80)
  have u78 := (R u80 (R u79 (R u76 Z785 76) 79) 80)
  have u72 := (R u80 (R u79 (R u76 Z789 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z790 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z791 76) 79) 80)
  have u24 := (R u88 Z1182 88)
  have u87 := (R (R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88) u96 96)
  have u120 := (R (R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88) u96 96)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u118 (R u88 Z2889 88) 118) 120)
  have u128 := (R u120 (R u118 (R u88 Z2900 88) 118) 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s9517 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z2594,(R Z7117 u74 74),(R u1 Z5 1)⟩,⟨Z973,(R u63 Z3268 63),(R Z7649 u116 116),Z973⟩,⟨Z1447,(R (R Z5146 u78 78) u96 96),Z1447,Z1447⟩,⟨(R u118 Z1970 118),(R Z6731 u74 74),(R u118 Z1970 118),(R u118 Z1970 118)⟩⟩,⟨⟨(R u65 Z64 65),(R u49 Z2921 49),(R (R Z7171 u74 74) u116 116),(R u65 Z64 65)⟩,⟨(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),Z3794,Z7736,(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119)⟩,⟨Z1519,(R (R (R Z5243 u48 48) u84 84) u112 112),Z1519,Z1519⟩,⟨Z2150,Z6817,Z2150,Z2150⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R Z3016 u106 106) u126 126),Z7237,(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1299,(R (R (R Z4761 u72 72) u78 78) u106 106),(R Z7781 u104 104),Z1299⟩,⟨(R Z1812 u100 100),(R (R (R Z5366 u86 86) u96 96) u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2250 36),Z6851,(R u36 Z2250 36),(R u36 Z2250 36)⟩⟩,⟨⟨Z689,Z3091,(R Z7389 u116 116),Z689⟩,⟨(R Z1340 u74 74),(R (R (R Z5062 u78 78) u84 84) u96 96),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u36 Z1830 36),(R (R (R (R Z5749 u48 48) u96 96) u112 112) u126 126),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2531 113),(R Z6929 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u113 Z2636 113),(R Z7131 u74 74),(R u65 Z24 65)⟩,⟨Z980,Z3458,(R Z7679 u116 116),Z980⟩,⟨Z1491,(R (R (R Z5179 u48 48) u78 78) u112 112),Z1491,Z1491⟩,⟨(R u36 Z2037 36),Z6753,(R u36 Z2037 36),(R u36 Z2037 36)⟩⟩,⟨⟨(R u65 Z71 65),(R u113 Z2946 113),Z7183,(R u65 Z71 65)⟩,⟨Z1285,Z3866,(R Z7750 u104 104),Z1285⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z5288 u48 48) u84 84) u112 112),(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,⟨Z2154,(R Z6822 u104 104),Z2154,Z2154⟩⟩,⟨⟨(R u1 Z414 1),(R u127 Z3050 127),(R Z7250 u104 104),(R u1 Z414 1)⟩,⟨Z1303,(R (R (R (R Z4780 u48 48) u72 72) u84 84) u112 112),(R (R Z7827 u104 104) u116 116),Z1303⟩,⟨Z1817,(R (R Z5383 u86 86) u106 106),Z1817,Z1817⟩,⟨(R (R Z2343 u77 77) u111 111),(R Z6864 u104 104),(R (R Z2343 u77 77) u111 111),(R (R Z2343 u77 77) u111 111)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z3122 u116 116) u128 128),(R Z7446 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1382,(R (R (R Z5072 u78 78) u84 84) u126 126),Z1382,Z1382⟩,⟨(R u36 Z1834 36),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2537 113),(R Z6985 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u118 (R u113 Z2732 113) 118),(R (R Z7154 u74 74) u104 104),(R u1 Z37 1)⟩,⟨Z990,Z3496,(R Z7702 u116 116),Z990⟩,⟨Z1511,(R (R Z5195 u84 84) u86 86),Z1511,Z1511⟩,⟨Z2139,Z6760,Z2139,Z2139⟩⟩,⟨⟨(R u36 Z160 36),(R u113 Z2955 113),Z7215,(R u36 Z160 36)⟩,⟨Z1290,(R (R (R Z4240 u48 48) u84 84) u112 112),Z7755,Z1290⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5297 u84 84) u106 106) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2223,(R Z6832 u104 104),Z2223,Z2223⟩⟩,⟨⟨(R Z485 u12 12),(R u127 Z3061 127),(R Z7284 u116 116),(R Z485 u12 12)⟩,⟨Z1307,(R (R (R (R Z4795 u48 48) u72 72) u86 86) u112 112),Z1307,Z1307⟩,⟨(R u36 Z1822 36),(R (R Z5541 u96 96) u126 126),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2367,(R Z6875 u116 116),Z2367,Z2367⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R u127 Z3163 127),(R Z7590 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1399,(R (R (R (R Z5084 u48 48) u78 78) u86 86) u112 112),Z1399,Z1399⟩,⟨(R u36 Z1838 36),(R (R Z5864 u48 48) u112 112),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2550 49),(R Z7018 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u120 (R u118 Z2782 118) 120),(R Z7159 u74 74),(R u1 Z42 1)⟩,⟨Z1082,Z3618,(R Z7724 u116 116),Z1082⟩,⟨Z1515,(R (R (R Z5207 u84 84) u86 86) u126 126),Z1515,Z1515⟩,⟨Z2143,Z6774,Z2143,Z2143⟩⟩,⟨⟨Z261,Z2989,Z7229,Z261⟩,⟨Z1295,(R (R Z4636 u48 48) u112 112),Z7765,Z1295⟩,⟨Z1712,(R (R Z5329 u86 86) u96 96),Z1712,Z1712⟩,⟨(R (R Z2240 u75 75) u111 111),(R Z6841 u104 104),(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩⟩,⟨⟨(R u76 Z611 76),Z3071,(R Z7340 u116 116),(R u76 Z611 76)⟩,⟨Z1332,(R (R (R Z4858 u72 72) u96 96) u126 126),Z1332,Z1332⟩,⟨(R u36 Z1826 36),(R (R Z5648 u48 48) u112 112),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2526 113),(R (R Z6894 u74 74) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z3201 u54 54),Z7638,(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1418 u12 12),(R (R Z5116 u78 78) u96 96),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u118 Z1956 118),Z6715,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z7042 u74 74),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u49 Z2598 49),(R (R Z7121 u74 74) u104 104),(R u65 Z19 65)⟩,⟨Z974,Z3320,(R Z7653 u104 104),Z974⟩,⟨Z1478,(R (R (R Z5147 u78 78) u96 96) u126 126),Z1478,Z1478⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),(R Z6747 u74 74),(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩⟩,⟨⟨(R u65 Z65 65),(R u49 Z2932 49),Z7176,(R u65 Z65 65)⟩,⟨Z1260,Z3800,(R Z7738 u116 116),Z1260⟩,⟨Z1520,(R (R (R (R Z5264 u48 48) u84 84) u96 96) u112 112),Z1520,Z1520⟩,⟨Z2151,Z6818,Z2151,Z2151⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (R Z3017 u106 106) u126 126),(R Z7241 u104 104),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1300,(R (R (R Z4767 u72 72) u78 78) u126 126),(R Z7788 u116 116),Z1300⟩,⟨(R Z1813 u100 100),(R (R (R (R Z5369 u48 48) u86 86) u96 96) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2256 36),Z6852,(R u36 Z2256 36),(R u36 Z2256 36)⟩⟩,⟨⟨Z690,Z3100,(R Z7392 u116 116),Z690⟩,⟨Z1341,(R (R Z5064 u78 78) u84 84),Z1341,Z1341⟩,⟨(R u36 Z1831 36),(R (R (R Z5798 u48 48) u106 106) u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2532 113),(R Z6939 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z2645 u116 116) u119 119),(R Z7132 u74 74),(R u65 Z25 65)⟩,⟨Z984,Z3488,(R Z7690 u104 104),Z984⟩,⟨(R (R Z1497 u77 77) u95 95),(R (R (R Z5188 u48 48) u78 78) u112 112),(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,⟨(R u36 Z2043 36),Z6755,(R u36 Z2043 36),(R u36 Z2043 36)⟩⟩,⟨⟨(R u65 Z117 65),(R u113 Z2947 113),Z7184,(R u65 Z117 65)⟩,⟨Z1287,Z3879,(R (R Z7751 u104 104) u116 116),Z1287⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126),(R (R Z5293 u84 84) u106 106),(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126)⟩,⟨Z2155,(R Z6826 u116 116),Z2155,Z2155⟩⟩,⟨⟨(R u1 Z426 1),(R u127 Z3051 127),(R Z7258 u104 104),(R u1 Z426 1)⟩,⟨Z1304,(R (R Z4786 u72 72) u86 86),(R (R Z7831 u104 104) u116 116),Z1304⟩,⟨(R u36 Z1819 36),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z6865 u104 104),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z3123 u116 116) u128 128),Z7567,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1389 u95 95),(R (R Z5074 u78 78) u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u36 Z1835 36),(R (R Z5853 u48 48) u112 112),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2540 113),Z6988,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u118 (R u113 Z2733 113) 118),(R (R (R Z7155 u74 74) u104 104) u116 116),(R u1 Z38 1)⟩,⟨(R u87 Z1064 87),Z3553,(R Z7713 u104 104),(R u87 Z1064 87)⟩,⟨Z1512,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1512,Z1512⟩,⟨Z2140,(R Z6761 u116 116),Z2140,Z2140⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R u113 Z2956 113),Z7216,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1291,(R (R (R Z4298 u48 48) u86 86) u112 112),Z7758,Z1291⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5299 u48 48) u84 84) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2229,Z6834,Z2229,Z2229⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R u127 Z3062 127),(R Z7287 u116 116),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1308,(R (R Z4797 u72 72) u86 86),Z1308,Z1308⟩,⟨(R u36 Z1823 36),(R (R Z5562 u48 48) u112 112),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R Z6878 u116 116),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R u127 Z3166 127),Z7596,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1401,(R (R (R Z5087 u78 78) u86 86) u126 126),Z1401,Z1401⟩,⟨Z1899,(R (R (R Z5871 u48 48) u112 112) u126 126),Z1899,Z1899⟩,⟨(R u49 Z2551 49),(R (R Z7019 u104 104) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 (R u118 Z2791 118) 120),(R Z7162 u74 74),(R u1 Z43 1)⟩,⟨Z1084,Z3619,Z7726,Z1084⟩,⟨Z1516,(R (R Z5224 u84 84) u96 96),Z1516,Z1516⟩,⟨Z2144,Z6775,Z2144,Z2144⟩⟩,⟨⟨Z262,(R (R Z3012 u106 106) u126 126),(R Z7231 u104 104),Z262⟩,⟨Z1296,(R (R (R Z4720 u48 48) u112 112) u126 126),(R Z7777 u104 104),Z1296⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5339 u86 86) u126 126),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R (R Z2241 u75 75) u111 111),Z6843,(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩⟩,⟨⟨(R u76 (R (R Z615 u74 74) u75 75) 76),Z3085,(R Z7350 u116 116),(R u76 (R (R Z615 u74 74) u75 75) 76)⟩,⟨(R Z1335 u74 74),(R (R Z4869 u72 72) u106 106),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u36 Z1827 36),(R (R (R Z5728 u48 48) u96 96) u112 112),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2527 113),Z6905,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u87 Z961 87),(R u127 Z3253 127),(R Z7640 u116 116),(R u87 Z961 87)⟩,⟨(R u76 Z1423 76),(R Z5125 u78 78),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u118 Z1960 118),Z6719,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2575 113),(R Z7052 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2634 113),(R Z7127 u74 74),(R u65 Z20 65)⟩,⟨Z978,Z3397,(R Z7657 u116 116),Z978⟩,⟨Z1480,(R (R Z5158 u78 78) u106 106),Z1480,Z1480⟩,⟨(R (R (R (R Z2027 u71 71) u104 104) u111 111) u119 119),Z6748,(R (R (R (R Z2027 u71 71) u104 104) u111 111) u119 119),(R (R (R (R Z2027 u71 71) u104 104) u111 111) u119 119)⟩⟩,⟨⟨(R u65 Z67 65),(R u113 Z2940 113),Z7177,(R u65 Z67 65)⟩,⟨Z1262,Z3823,(R Z7748 u104 104),Z1262⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z5267 u84 84) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨Z2152,Z6819,Z2152,Z2152⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R u127 Z3045 127),(R Z7245 u116 116),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1301,(R (R Z4775 u72 72) u84 84),(R Z7795 u116 116),Z1301⟩,⟨(R Z1814 u100 100),(R (R Z5371 u86 86) u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u76 Z2278 76),(R Z6853 u116 116),(R u76 Z2278 76),(R u76 Z2278 76)⟩⟩,⟨⟨Z691,(R (R Z3118 u116 116) u128 128),(R Z7431 u116 116),Z691⟩,⟨Z1343,(R (R (R Z5066 u78 78) u84 84) u106 106),Z1343,Z1343⟩,⟨(R u36 Z1832 36),(R (R (R Z5834 u48 48) u112 112) u126 126),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2534 113),(R Z6979 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2669 u56 56),(R Z7133 u74 74),(R u65 Z28 65)⟩,⟨Z985,Z3489,(R Z7694 u116 116),Z985⟩,⟨(R (R Z1499 u77 77) u95 95),(R (R (R (R Z5189 u48 48) u78 78) u112 112) u126 126),(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨(R Z2133 u106 106),(R Z6757 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩⟩,⟨⟨(R u65 Z118 65),(R u113 Z2952 113),(R Z7185 u116 116),(R u65 Z118 65)⟩,⟨Z1288,(R (R (R Z4036 u48 48) u72 72) u112 112),(R Z7753 u104 104),Z1288⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2156,Z6829,Z2156,Z2156⟩⟩,⟨⟨(R u65 Z452 65),(R u127 Z3056 127),(R Z7262 u116 116),(R u65 Z452 65)⟩,⟨Z1305,(R (R (R Z4788 u72 72) u86 86) u96 96),Z7836,Z1305⟩,⟨(R u36 Z1820 36),(R (R (R Z5402 u86 86) u106 106) u126 126),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2345 u77 77) u111 111),(R (R Z6866 u104 104) u116 116),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z3124,Z7577,(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1390 u75 75) u95 95),(R (R (R Z5077 u78 78) u86 86) u96 96),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨(R u36 Z1836 36),(R (R Z5858 u48 48) u112 112),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2544 49),(R Z6994 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u113 Z2744 113),(R (R Z7157 u74 74) u104 104),(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),Z3585,(R Z7714 u104 104),(R Z1074 u86 86)⟩,⟨Z1513,(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),Z1513,Z1513⟩,⟨Z2141,Z6767,Z2141,Z2141⟩⟩,⟨⟨(R u65 Z226 65),(R u113 Z2958 113),Z7226,(R u65 Z226 65)⟩,⟨Z1292,(R (R (R Z4300 u48 48) u86 86) u112 112),(R Z7760 u116 116),Z1292⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5308 u48 48) u84 84) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2237 u75 75) u111 111),(R Z6836 u116 116),(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R u127 Z3063 127),(R Z7336 u104 104),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1319,(R (R (R Z4822 u48 48) u72 72) u112 112),Z1319,Z1319⟩,⟨(R u36 Z1824 36),(R (R Z5582 u48 48) u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R Z6882 u116 116),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126)⟩⟩,⟨⟨Z888,(R Z3175 u126 126),(R Z7617 u104 104),Z888⟩,⟨Z1403,(R (R Z5104 u78 78) u96 96),Z1403,Z1403⟩,⟨Z1922,(R Z6713 u74 74),Z1922,Z1922⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z7040 u74 74),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u118 (R Z2804 u86 86) 118) u126 126),(R Z7166 u74 74),(R u1 Z45 1)⟩,⟨Z1093,Z3620,(R Z7731 u116 116),Z1093⟩,⟨Z1517,(R (R (R Z5231 u48 48) u84 84) u112 112),Z1517,Z1517⟩,⟨Z2145,(R Z6776 u116 116),Z2145,Z2145⟩⟩,⟨⟨Z263,(R (R Z3014 u106 106) u126 126),Z7233,Z263⟩,⟨Z1297,(R (R (R Z4751 u72 72) u78 78) u84 84),(R Z7778 u104 104),Z1297⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5341 u86 86) u96 96),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2242,(R Z6845 u116 116),Z2242,Z2242⟩⟩,⟨⟨(R u15 Z622 15),Z3086,(R Z7355 u104 104),(R u15 Z622 15)⟩,⟨(R Z1338 u74 74),(R (R (R (R Z4900 u48 48) u72 72) u112 112) u126 126),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u36 Z1828 36),(R (R (R Z5737 u96 96) u106 106) u126 126),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2528 113),(R Z6910 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z967 u84 84),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),Z7642,(R Z967 u84 84)⟩,⟨(R u76 Z1430 76),(R (R (R Z5141 u78 78) u96 96) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u118 Z1967 118),(R Z6724 u104 104),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2576 113),(R Z7095 u74 74),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u113 Z2635 113),(R (R Z7130 u74 74) u104 104),(R u65 Z21 65)⟩,⟨Z979,Z3417,(R (R Z7670 u104 104) u116 116),Z979⟩,⟨Z1482,(R (R (R Z5177 u78 78) u106 106) u126 126),Z1482,Z1482⟩,⟨(R (R (R Z2029 u71 71) u111 111) u119 119),Z6752,(R (R (R Z2029 u71 71) u111 111) u119 119),(R (R (R Z2029 u71 71) u111 111) u119 119)⟩⟩,⟨⟨(R u65 Z68 65),(R u113 Z2943 113),(R Z7181 u104 104),(R u65 Z68 65)⟩,⟨Z1283,Z3847,(R Z7749 u104 104),Z1283⟩,⟨(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126),(R (R (R Z5281 u48 48) u84 84) u112 112),(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126)⟩,⟨Z2153,Z6820,Z2153,Z2153⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R u127 Z3049 127),Z7247,(R (R Z379 u16 16) u24 24)⟩,⟨Z1302,(R (R (R Z4777 u72 72) u84 84) u106 106),(R (R Z7824 u104 104) u116 116),Z1302⟩,⟨(R Z1815 u100 100),(R (R (R Z5372 u86 86) u96 96) u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2329,Z6855,Z2329,Z2329⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z3119 u116 116) u128 128),(R Z7437 u104 104),(R Z695 u16 16)⟩,⟨Z1369,(R (R (R (R Z5069 u48 48) u78 78) u84 84) u112 112),Z1369,Z1369⟩,⟨(R u36 Z1833 36),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2535 113),Z6982,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u118 (R u113 Z2731 113) 118),(R Z7136 u74 74),(R u1 Z36 1)⟩,⟨Z986,Z3493,(R Z7698 u104 104),Z986⟩,⟨Z1500,(R (R Z5194 u84 84) u86 86),Z1500,Z1500⟩,⟨Z2138,Z6759,Z2138,Z2138⟩⟩,⟨⟨(R u65 Z130 65),(R u113 Z2953 113),(R Z7195 u104 104),(R u65 Z130 65)⟩,⟨Z1289,(R (R (R Z4176 u48 48) u78 78) u112 112),Z7754,Z1289⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z5296 u84 84) u106 106),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2217,Z6830,Z2217,Z2217⟩⟩,⟨⟨(R Z482 u12 12),(R u127 Z3057 127),(R (R Z7275 u104 104) u116 116),(R Z482 u12 12)⟩,⟨Z1306,(R (R (R Z4792 u72 72) u86 86) u106 106),Z7839,Z1306⟩,⟨(R u36 Z1821 36),(R (R (R (R Z5414 u48 48) u86 86) u112 112) u126 126),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2358,(R Z6868 u104 104),Z2358,Z2358⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R u63 Z3127 63),Z7587,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1392 u75 75) u95 95),(R (R (R Z5081 u78 78) u86 86) u106 106),(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨(R u36 Z1837 36),(R (R (R Z5859 u48 48) u112 112) u126 126),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2545 49),(R Z7002 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u113 Z2745 113),(R Z7158 u74 74),(R u1 Z41 1)⟩,⟨Z1081,Z3613,(R (R Z7715 u104 104) u116 116),Z1081⟩,⟨Z1514,(R (R Z5206 u84 84) u86 86),Z1514,Z1514⟩,⟨Z2142,Z6768,Z2142,Z2142⟩⟩,⟨⟨(R u65 Z239 65),Z2965,Z7227,(R u65 Z239 65)⟩,⟨Z1293,(R (R (R Z4540 u48 48) u96 96) u112 112),Z7762,Z1293⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z5309 u48 48) u84 84) u112 112) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2238 u75 75) u111 111),Z6839,(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z3068,Z7338,(R u80 (R u76 Z610 76) 80)⟩,⟨Z1321,(R (R (R (R Z4855 u48 48) u72 72) u96 96) u112 112),Z1321,Z1321⟩,⟨(R u36 Z1825 36),(R (R (R Z5604 u48 48) u96 96) u112 112),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2525 113),(R Z6884 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z3199 u54 54),(R Z7631 u116 116),(R (R Z912 u84 84) u86 86)⟩,⟨Z1412,(R (R Z5114 u78 78) u126 126),Z1412,Z1412⟩,⟨Z1935,Z6714,Z1935,Z1935⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z7041 u74 74),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u49 Z2920 49),(R Z7169 u74 74),(R u65 Z62 65)⟩,⟨(R u88 (R u87 Z1156 87) 88),Z3763,(R Z7734 u104 104),(R u88 (R u87 Z1156 87) 88)⟩,⟨Z1518,(R (R Z5234 u84 84) u126 126),Z1518,Z1518⟩,⟨Z2146,Z6781,Z2146,Z2146⟩⟩,⟨⟨Z267,(R Z3015 u106 106),(R Z7235 u116 116),Z267⟩,⟨Z1298,(R (R (R Z4757 u72 72) u78 78) u96 96),(R (R Z7779 u104 104) u116 116),Z1298⟩,⟨(R Z1763 u106 106),(R Z5350 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u36 Z2244 36),(R Z6849 u104 104),(R u36 Z2244 36),(R u36 Z2244 36)⟩⟩,⟨⟨Z688,Z3087,(R (R Z7380 u104 104) u116 116),Z688⟩,⟨(R Z1339 u74 74),(R (R (R Z5057 u78 78) u84 84) u86 86),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u36 Z1829 36),(R (R (R Z5748 u48 48) u96 96) u112 112),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2530 113),(R Z6914 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z972,(R u63 Z3265 63),(R Z7645 u104 104),Z972⟩,⟨(R u76 Z1436 76),(R (R (R (R Z5144 u48 48) u78 78) u96 96) u112 112),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u118 Z1969 118),(R Z6728 u116 116),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2577 113),(R Z7107 u74 74),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9517 ok9517)
